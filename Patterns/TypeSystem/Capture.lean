import Patterns.Syntax.Context
import Patterns.Substitution

/-!
# Capture, Separation, and Sequential Composition Judgments

Static capability judgments of `Capybara^pat`:
- `Subcapt`: subcapturing across subsets, access-mode ordering (`.ro ≤ .epsilon ≤ .drop`),
  variable capture lookup, and bounded capture parameters.
- `HasKind`: mutability classification (`.ro` vs `.epsilon`).
- `Usable` & `Consumable`: excludes `.consumed` roots and restricts `.drop` (and linear
  transfer) to `.consumable` unbound capability roots.
- `DisjointCap` & `SepCheck`: strict location disjointness (`DisjointCap`) vs
  non-interference (`SepCheck`, adding shared `.ro`/`.ro` borrows).
- `DropCover` & `SeqComp`: sequential composition `SeqComp Γ U₁ mask U₂` ensuring that
  every root dropped in `U₁` is covered by `mask`, demoted after `U₁`, and disjoint from `U₂`.
-/

namespace Patterns

/-- Subcapturing judgment `Γ ⊢ C₁ <:c C₂`. -/
inductive Subcapt : Ctx s → CaptureSet s → CaptureSet s → Prop where
  | refl        : Subcapt Γ C C
  | trans       : Subcapt Γ C₁ C₂ → Subcapt Γ C₂ C₃ → Subcapt Γ C₁ C₃
  | empty       : Subcapt Γ {} C
  | union_l     : Subcapt Γ C₁ (C₁ ∪ C₂)
  | union_r     : Subcapt Γ C₂ (C₁ ∪ C₂)
  | union       : Subcapt Γ C₁ C₃ → Subcapt Γ C₂ C₃ → Subcapt Γ (C₁ ∪ C₂) C₃
  | access {C : CaptureSet s} :
      a₁ ≤ a₂ → Subcapt Γ (C.applyAccess a₁) (C.applyAccess a₂)
  | access_mono : Subcapt Γ C₁ C₂ → Subcapt Γ (C₁.applyAccess a) (C₂.applyAccess a)
  | var         : Γ.LookupVar x T → Subcapt Γ (.var (.M .epsilon) x) T.captureSet
  | cvar        : Γ.LookupCVar c auth (.bound B) → Subcapt Γ (.cvar (.M .epsilon) c) B

/-- Subtyping on capture bounds `Γ ⊢ B₁ <:b B₂`. -/
inductive Subbound : Ctx s → CaptureBound s → CaptureBound s → Prop where
  | top   : Subbound Γ B .unbound
  | bound : Subcapt Γ C₁ C₂ → Subbound Γ (.bound C₁) (.bound C₂)

/-- Mutability kinding `Γ ⊢ C : m`. -/
inductive HasKind : Ctx s → CaptureSet s → Mutability → Prop where
  | empty : HasKind Γ {} m
  | union : HasKind Γ C₁ m → HasKind Γ C₂ m → HasKind Γ (C₁ ∪ C₂) m
  | eps {C : CaptureSet s} : C.isAccessOnly = true → HasKind Γ C .epsilon
  | ro  {C : CaptureSet s} : C.isAccessOnly = true → HasKind Γ C.applyRO .ro
  | sub   : Subcapt Γ C₁ C₂ → HasKind Γ C₂ m → HasKind Γ C₁ m

/-- `ExclusiveCap Γ C`: `C` is drop-free and backed solely by live separate roots
    (`.exclusive` or `.consumable`), suitable for instantiating `∀![c]`. -/
inductive ExclusiveCap : Ctx s → CaptureSet s → Prop where
  | empty : ExclusiveCap Γ {}
  | union : ExclusiveCap Γ C₁ → ExclusiveCap Γ C₂ → ExclusiveCap Γ (C₁ ∪ C₂)
  | var   : Γ.LookupVar x T → ExclusiveCap Γ T.captureSet → ExclusiveCap Γ (.var (.M m) x)
  | cvar  : Γ.LookupCVar c auth .unbound → auth.isSeparateRoot = true →
            ExclusiveCap Γ (.cvar (.M m) c)

/-- `ConsumableCap Γ C`: `C` is drop-free and backed solely by live `.consumable`
    unbound roots, suitable for `drop`, `pack`, and linear product transfer. -/
inductive ConsumableCap : Ctx s → CaptureSet s → Prop where
  | empty : ConsumableCap Γ {}
  | union : ConsumableCap Γ C₁ → ConsumableCap Γ C₂ → ConsumableCap Γ (C₁ ∪ C₂)
  | cvar  : Γ.LookupCVar c .consumable .unbound → ConsumableCap Γ (.cvar (.M .epsilon) c)

/-- `Usable Γ U`: every root referenced by `U` is live (`≠ .consumed`), and every
    `.drop` entry in `U` targets a `.consumable` capability. -/
inductive Usable : Ctx s → CaptureSet s → Prop where
  | empty        : Usable Γ {}
  | union        : Usable Γ U₁ → Usable Γ U₂ → Usable Γ (U₁ ∪ U₂)
  | var_access   : Γ.LookupVar x T → Usable Γ (T.captureSet.applyAccess (.M m)) →
                   Usable Γ (.var (.M m) x)
  | var_drop     : Γ.LookupVar x T → ConsumableCap Γ T.captureSet →
                   Usable Γ (.var .drop x)
  | cvar_unbound : Γ.LookupCVar c auth .unbound → auth ≠ .consumed →
                   (a = .drop → auth = .consumable) →
                   Usable Γ (.cvar a c)
  | cvar_bound   : Γ.LookupCVar c auth (.bound B) → auth ≠ .consumed →
                   Usable Γ (B.applyAccess (.M m)) →
                   Usable Γ (.cvar (.M m) c)

/-- Strict location disjointness `Γ ⊢ C₁ ⊥! C₂` (omits shared `.ro`/`.ro` overlap). -/
inductive DisjointCap : Ctx s → CaptureSet s → CaptureSet s → Prop where
  | symm  : DisjointCap Γ C₁ C₂ → DisjointCap Γ C₂ C₁
  | empty : DisjointCap Γ {} C
  | union : DisjointCap Γ C₁ C₃ → DisjointCap Γ C₂ C₃ → DisjointCap Γ (C₁ ∪ C₂) C₃
  | sub   : Subcapt Γ C₁' C₁ → DisjointCap Γ C₁ C₂ → DisjointCap Γ C₁' C₂
  | roots : Γ.LookupCVar c₁ auth₁ .unbound →
            Γ.LookupCVar c₂ auth₂ .unbound →
            auth₁.isSeparateRoot = true →
            auth₂.isSeparateRoot = true →
            c₁ ≠ c₂ →
            DisjointCap Γ (.cvar a₁ c₁) (.cvar a₂ c₂)

/-- Non-interference / separation judgment `Γ ⊢ C₁ ⊥ C₂` (adds shared `.ro` borrows). -/
inductive SepCheck : Ctx s → CaptureSet s → CaptureSet s → Prop where
  | disj  : DisjointCap Γ C₁ C₂ → SepCheck Γ C₁ C₂
  | symm  : SepCheck Γ C₁ C₂ → SepCheck Γ C₂ C₁
  | empty : SepCheck Γ {} C
  | union : SepCheck Γ C₁ C₃ → SepCheck Γ C₂ C₃ → SepCheck Γ (C₁ ∪ C₂) C₃
  | ro    : HasKind Γ C₁ .ro → HasKind Γ C₂ .ro → SepCheck Γ C₁ C₂
  | sub   : Subcapt Γ C₁' C₁ → SepCheck Γ C₁ C₂ → SepCheck Γ C₁' C₂

/-- `DropCover Γ U mask`: `mask` marks every `.consumable` root dropped in `U`. -/
inductive DropCover : Ctx s → CaptureSet s → (BVar s .cvar → Bool) → Prop where
  | empty       : DropCover Γ {} mask
  | union       : DropCover Γ U₁ mask → DropCover Γ U₂ mask → DropCover Γ (U₁ ∪ U₂) mask
  | var_access  : DropCover Γ (.var (.M m) x) mask
  | cvar_access : DropCover Γ (.cvar (.M m) c) mask
  | var_drop    : Γ.LookupVar x T → DropCover Γ T.captureSet.applyDrop mask →
                  DropCover Γ (.var .drop x) mask
  | cvar_drop   : Γ.LookupCVar c .consumable .unbound → mask c = true →
                  DropCover Γ (.cvar .drop c) mask

theorem DropCover.of_accessOnly {Γ : Ctx s} {U : CaptureSet s}
    (h : U.isAccessOnly = true) (mask : BVar s .cvar → Bool) :
    DropCover Γ U mask := by
  induction U with
  | empty => exact .empty
  | union U₁ U₂ ih₁ ih₂ =>
    simp only [CaptureSet.isAccessOnly, Bool.and_eq_true] at h
    exact .union (ih₁ h.1) (ih₂ h.2)
  | var a x =>
    cases a with
    | M m => exact .var_access
    | drop => simp [CaptureSet.isAccessOnly] at h
  | cvar a c =>
    cases a with
    | M m => exact .cvar_access
    | drop => simp [CaptureSet.isAccessOnly] at h

/-- Sequential composition `SeqComp Γ U₁ mask U₂`:
    all roots dropped in `U₁` are marked by `mask` and disjoint from `U₂`. -/
structure SeqComp (Γ : Ctx s) (U₁ : CaptureSet s) (mask : BVar s .cvar → Bool) (U₂ : CaptureSet s) : Prop where
  cover    : DropCover Γ U₁ mask
  disjoint : ∀ c, mask c = true → DisjointCap Γ (.cvar (.M .epsilon) c) U₂

/-- Trivial sequential composition when `U₁` performs no `.drop`s (`mask = fun _ => false`). -/
theorem SeqComp.of_accessOnly {Γ : Ctx s} {U₁ U₂ : CaptureSet s}
    (h : U₁.isAccessOnly = true) :
    SeqComp Γ U₁ (fun _ => false) U₂ :=
  ⟨DropCover.of_accessOnly h _, fun _ hc => nomatch hc⟩

@[simp] theorem Ctx.demoteMask_false (Γ : Ctx s) :
    Γ.demoteMask (fun _ => false) = Γ := by
  induction Γ with
  | empty => rfl
  | pushVar _ _ ih => simp [Ctx.demoteMask, ih]
  | pushTVar _ _ ih => simp [Ctx.demoteMask, ih]
  | pushCVar _ _ _ ih => simp [Ctx.demoteMask, ih]

theorem ConsumableCap.toExclusive {Γ : Ctx s} {C : CaptureSet s}
    (h : ConsumableCap Γ C) : ExclusiveCap Γ C := by
  induction h with
  | empty => exact .empty
  | union _ _ ih₁ ih₂ => exact .union ih₁ ih₂
  | cvar hc => exact .cvar hc rfl

theorem ConsumableCap.isAccessOnly {Γ : Ctx s} {C : CaptureSet s}
    (h : ConsumableCap Γ C) : C.isAccessOnly = true := by
  induction h with
  | empty => rfl
  | union _ _ ih₁ ih₂ =>
    change (_ && _) = true
    simp [ih₁, ih₂]
  | cvar _ => rfl

theorem ExclusiveCap.isAccessOnly {Γ : Ctx s} {C : CaptureSet s}
    (h : ExclusiveCap Γ C) : C.isAccessOnly = true := by
  induction h with
  | empty => rfl
  | union _ _ ih₁ ih₂ =>
    change (_ && _) = true
    simp [ih₁, ih₂]
  | var _ _ _ => rfl
  | cvar _ _ => rfl

end Patterns
