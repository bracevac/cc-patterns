import Patterns.Syntax.Ty

/-!
# Typing Contexts, Root Authorities, and Peak Demotion

Typing contexts `Ctx s` bind term variables (`x : T`), shape variables (`X <: S`),
and capture variables (`c[auth] <: B`) where `auth : Authority` tracks whether a
capability root is `.shared`, `.exclusive` (borrowed disjoint), `.consumable`
(owned linear/fresh), or `.consumed` (demoted after `.drop`).

Peak resolution (`peaksOf`, `droppedPeaks`) computes transitive root `.cvar`s
by structural recursion on `Ctx s`, implementing Dotty's `peaks(C)` and
`MutConsumedSet` directly on intrinsically-scoped contexts.
-/

namespace Patterns

/-- Authority status of a capture variable in `Ctx`. -/
inductive Authority : Type where
  | shared     : Authority
  | exclusive  : Authority
  | consumable : Authority
  | consumed   : Authority
  deriving DecidableEq, Repr

namespace Authority

/-- Embed a parameter authority (`∀[c]` / `∀![c]`) into context `Authority`. -/
def ofParam : ParamAuth → Authority
  | .shared => .shared
  | .exclusive => .exclusive

/-- True if this root is currently usable (not yet `.consumed`). -/
def isUsable : Authority → Bool
  | .consumed => false
  | _ => true

/-- True if distinct roots of this authority are guaranteed disjoint (`exclusive` or `consumable`). -/
def isSeparateRoot : Authority → Bool
  | .exclusive | .consumable => true
  | _ => false

/-- Demote `.consumable` or `.exclusive` to `.consumed`. -/
def demote : Authority → Authority
  | .consumable | .exclusive => .consumed
  | a => a

end Authority

/-- Typing context indexed by scope signature `s`. -/
inductive Ctx : Sig → Type where
  | empty    : Ctx []
  | pushVar  : Ctx s → Ty .capt s → Ctx (s,x)
  | pushTVar : Ctx s → Ty .shape s → Ctx (s,X)
  | pushCVar : Ctx s → Authority → CaptureBound s → Ctx (s,C)

namespace Ctx

/-- Relational lookup of a term variable, returning its type weakened to `s`. -/
inductive LookupVar : Ctx s → BVar s .var → Ty .capt s → Prop where
  | here       : LookupVar (.pushVar Γ T) .here (T.rename Rename.succ)
  | there_var  : LookupVar Γ x T → LookupVar (.pushVar Γ T₀) (.there x) (T.rename Rename.succ)
  | there_tvar : LookupVar Γ x T → LookupVar (.pushTVar Γ S₀) (.there x) (T.rename Rename.succ)
  | there_cvar : LookupVar Γ x T → LookupVar (.pushCVar Γ a B₀) (.there x) (T.rename Rename.succ)

/-- Relational lookup of a shape variable, returning its bound weakened to `s`. -/
inductive LookupTVar : Ctx s → BVar s .tvar → Ty .shape s → Prop where
  | here       : LookupTVar (.pushTVar Γ S) .here (S.rename Rename.succ)
  | there_var  : LookupTVar Γ X S → LookupTVar (.pushVar Γ T₀) (.there X) (S.rename Rename.succ)
  | there_tvar : LookupTVar Γ X S → LookupTVar (.pushTVar Γ S₀) (.there X) (S.rename Rename.succ)
  | there_cvar : LookupTVar Γ X S → LookupTVar (.pushCVar Γ a B₀) (.there X) (S.rename Rename.succ)

/-- Relational lookup of a capture variable, returning its authority and bound weakened to `s`. -/
inductive LookupCVar : Ctx s → BVar s .cvar → Authority → CaptureBound s → Prop where
  | here       : LookupCVar (.pushCVar Γ a B) .here a (B.rename Rename.succ)
  | there_var  : LookupCVar Γ c a B → LookupCVar (.pushVar Γ T₀) (.there c) a (B.rename Rename.succ)
  | there_tvar : LookupCVar Γ c a B → LookupCVar (.pushTVar Γ S₀) (.there c) a (B.rename Rename.succ)
  | there_cvar : LookupCVar Γ c a B → LookupCVar (.pushCVar Γ a₀ B₀) (.there c) a (B.rename Rename.succ)

/-- Total lookup of a capture variable's `Authority` in `Γ`. -/
def lookupAuth : Ctx s → BVar s .cvar → Authority
  | .pushCVar _ a _, .here => a
  | .pushVar Γ _, .there c => Γ.lookupAuth c
  | .pushTVar Γ _, .there c => Γ.lookupAuth c
  | .pushCVar Γ _ _, .there c => Γ.lookupAuth c

theorem LookupCVar.auth_eq {Γ : Ctx s} {c : BVar s .cvar} {a : Authority} {B : CaptureBound s}
    (h : Γ.LookupCVar c a B) : Γ.lookupAuth c = a := by
  induction h <;> simp_all [lookupAuth]

/-! ### Structural Peak Resolution and Demotion -/

/-- Expand `.here` (a term binder of capture set `C₀`) out of `C : CaptureSet (s,x)` into `CaptureSet s`. -/
def peelVar (C₀ : CaptureSet s) : CaptureSet (s,x) → CaptureSet s
  | .empty => .empty
  | .union C₁ C₂ => .union (peelVar C₀ C₁) (peelVar C₀ C₂)
  | .var a .here => C₀.applyAccess a
  | .var a (.there x) => .var a x
  | .cvar a (.there c) => .cvar a c

/-- Project `C : CaptureSet (s,X)` across a type binder into `CaptureSet s`. -/
def peelTVar : CaptureSet (s,X) → CaptureSet s
  | .empty => .empty
  | .union C₁ C₂ => .union (peelTVar C₁) (peelTVar C₂)
  | .var a (.there x) => .var a x
  | .cvar a (.there c) => .cvar a c

/-- Check if `.here` occurs in `C : CaptureSet (s,C)` under predicate `p : Access → Bool`. -/
def mentionsHere (p : Access → Bool) : CaptureSet (s,C) → Bool
  | .empty => false
  | .union C₁ C₂ => mentionsHere p C₁ || mentionsHere p C₂
  | .var _ _ => false
  | .cvar a .here => p a
  | .cvar _ (.there _) => false

/-- Expand `.here` (with bound `B₀`) out of `C : CaptureSet (s,C)` into `CaptureSet s`. -/
def peelCVar (B₀ : CaptureBound s) : CaptureSet (s,C) → CaptureSet s
  | .empty => .empty
  | .union C₁ C₂ => .union (peelCVar B₀ C₁) (peelCVar B₀ C₂)
  | .var a (.there x) => .var a x
  | .cvar a .here =>
      match B₀ with
      | .unbound => .empty
      | .bound D₀ => D₀.applyAccess a
  | .cvar a (.there c) => .cvar a c

/-- Transitive root `.cvar` membership under mode filter `p : Access → Bool`.
    Terminates by structural recursion on `Γ : Ctx s`. -/
def rootPeaks (p : Access → Bool) : (Γ : Ctx s) → CaptureSet s → BVar s .cvar → Bool
  | .empty, _, c => nomatch c
  | .pushVar Γ₀ T₀, C, .there c => rootPeaks p Γ₀ (peelVar T₀.captureSet C) c
  | .pushTVar Γ₀ _, C, .there c => rootPeaks p Γ₀ (peelTVar C) c
  | .pushCVar _ _ .unbound, C, .here => mentionsHere p C
  | .pushCVar _ _ (.bound _), _, .here => false
  | .pushCVar Γ₀ _ B₀, C, .there c => rootPeaks p Γ₀ (peelCVar B₀ C) c

/-- All transitive unbound root `.cvar`s touched (at any mode) by `C`. -/
abbrev allPeaks (Γ : Ctx s) (C : CaptureSet s) : BVar s .cvar → Bool :=
  rootPeaks (fun _ => true) Γ C

/-- Transitive unbound root `.cvar`s consumed (`.drop`) by `C`. -/
abbrev droppedPeaks (Γ : Ctx s) (C : CaptureSet s) : BVar s .cvar → Bool :=
  rootPeaks (fun | .drop => true | .M _ => false) Γ C

/-- Demote a context using an explicit predicate `mask : BVar s .cvar → Bool` on capture roots. -/
def demoteMask : (Γ : Ctx s) → (BVar s .cvar → Bool) → Ctx s
  | .empty, _ => .empty
  | .pushVar Γ₀ T₀, mask => .pushVar (Γ₀.demoteMask (fun c => mask (.there c))) T₀
  | .pushTVar Γ₀ S₀, mask => .pushTVar (Γ₀.demoteMask (fun c => mask (.there c))) S₀
  | .pushCVar Γ₀ a B₀, mask =>
      let a' := if mask .here then a.demote else a
      .pushCVar (Γ₀.demoteMask (fun c => mask (.there c))) a' B₀

/-- Demote all consumable capture roots dropped in `U`. -/
def demote (Γ : Ctx s) (U : CaptureSet s) : Ctx s :=
  Γ.demoteMask (droppedPeaks Γ U)

theorem LookupVar.demoteMask {Γ : Ctx s} {x : BVar s .var} {T : Ty .capt s}
    (h : Γ.LookupVar x T) (mask : BVar s .cvar → Bool) :
    (Γ.demoteMask mask).LookupVar x T := by
  induction h with
  | here => exact .here
  | there_var _ ih => exact .there_var (ih _)
  | there_tvar _ ih => exact .there_tvar (ih _)
  | there_cvar _ ih => exact .there_cvar (ih _)

theorem LookupTVar.demoteMask {Γ : Ctx s} {X : BVar s .tvar} {S : Ty .shape s}
    (h : Γ.LookupTVar X S) (mask : BVar s .cvar → Bool) :
    (Γ.demoteMask mask).LookupTVar X S := by
  induction h with
  | here => exact .here
  | there_var _ ih => exact .there_var (ih _)
  | there_tvar _ ih => exact .there_tvar (ih _)
  | there_cvar _ ih => exact .there_cvar (ih _)

theorem LookupCVar.demoteMask_unmasked {Γ : Ctx s} {c : BVar s .cvar} {a : Authority} {B : CaptureBound s}
    (h : Γ.LookupCVar c a B) (mask : BVar s .cvar → Bool) (hnot : mask c = false) :
    (Γ.demoteMask mask).LookupCVar c a B := by
  induction h with
  | here =>
    simp only [Ctx.demoteMask, hnot]
    exact .here
  | there_var _ ih => exact .there_var (ih _ hnot)
  | there_tvar _ ih => exact .there_tvar (ih _ hnot)
  | there_cvar _ ih => exact .there_cvar (ih _ hnot)

theorem rootPeaks_demoteMask (p : Access → Bool) (Γ : Ctx s) (mask : BVar s .cvar → Bool)
    (C : CaptureSet s) (c : BVar s .cvar) :
    rootPeaks p (Γ.demoteMask mask) C c = rootPeaks p Γ C c := by
  induction Γ with
  | empty => nomatch c
  | pushVar Γ₀ T₀ ih =>
    cases c with
    | there c₀ => simp only [demoteMask, rootPeaks]; exact ih _ _ c₀
  | pushTVar Γ₀ S₀ ih =>
    cases c with
    | there c₀ => simp only [demoteMask, rootPeaks]; exact ih _ _ c₀
  | pushCVar Γ₀ a B₀ ih =>
    cases c with
    | here => cases B₀ <;> rfl
    | there c₀ => simp only [demoteMask, rootPeaks]; exact ih _ _ c₀

end Ctx

end Patterns
