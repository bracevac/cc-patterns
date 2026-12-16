import Patterns.TypeSystem.Typing
import Patterns.Semantics.Eval

/-!
# Kripke-Style Semantic Logical Relation for Capybara-pat

Interprets shapes, capturing types, existential packages, contexts, and open
expressions over concrete mutable stores `Store` and semantic environments `SemEnv`:
- `CapAuth` separates `readLocs` from `writeLocs` (`writeLocs ⊆ readLocs`), so
  `.ro` capabilities (`writeLocs = ∅`) enforce true heap immutability.
- `UseAuth` adds `dropLocs ⊆ writeLocs` and forms an exact homomorphism of the
  3-element access-composition monoid (`Access.compose`).
- `StepEffect` bounds external reads, writes, and drops, while guaranteeing value
  preservation on unmutated live cells and liveness preservation on undropped cells.
-/

namespace Patterns

/-! ### Semantic Authorities (`CapAuth` and `UseAuth`) -/

/-- Value-level capability authority: readable and writable heap locations (`W ⊆ R`). -/
structure CapAuth where
  readLocs  : Loc → Prop
  writeLocs : Loc → Prop
  sub       : ∀ l, writeLocs l → readLocs l

namespace CapAuth

def empty : CapAuth where
  readLocs  := fun _ => False
  writeLocs := fun _ => False
  sub       := fun _ h => h

def singleton (l₀ : Loc) : CapAuth where
  readLocs  := fun l => l = l₀
  writeLocs := fun l => l = l₀
  sub       := fun _ h => h

def union (A₁ A₂ : CapAuth) : CapAuth where
  readLocs  := fun l => A₁.readLocs l ∨ A₂.readLocs l
  writeLocs := fun l => A₁.writeLocs l ∨ A₂.writeLocs l
  sub       := fun l h => match h with
    | .inl h₁ => .inl (A₁.sub l h₁)
    | .inr h₂ => .inr (A₂.sub l h₂)

def applyRO (A : CapAuth) : CapAuth where
  readLocs  := A.readLocs
  writeLocs := fun _ => False
  sub       := fun _ h => False.elim h

def Le (A₁ A₂ : CapAuth) : Prop :=
  (∀ l, A₁.readLocs l → A₂.readLocs l) ∧
  (∀ l, A₁.writeLocs l → A₂.writeLocs l)

instance : LE CapAuth := ⟨CapAuth.Le⟩
instance : EmptyCollection CapAuth := ⟨CapAuth.empty⟩
instance : Union CapAuth := ⟨CapAuth.union⟩

theorem Le.refl (A : CapAuth) : A ≤ A := ⟨fun _ h => h, fun _ h => h⟩

theorem Le.trans {A₁ A₂ A₃ : CapAuth} (h₁ : A₁ ≤ A₂) (h₂ : A₂ ≤ A₃) : A₁ ≤ A₃ :=
  ⟨fun l h => h₂.1 l (h₁.1 l h), fun l h => h₂.2 l (h₁.2 l h)⟩

/-- Strict location disjointness between two capability authorities. -/
def Disjoint (A₁ A₂ : CapAuth) : Prop :=
  ∀ l, A₁.readLocs l → A₂.readLocs l → False

theorem Disjoint.symm {A₁ A₂ : CapAuth} (h : Disjoint A₁ A₂) : Disjoint A₂ A₁ :=
  fun l h₂ h₁ => h l h₁ h₂

/-- A full-ownership authority holds write permission on every location it can read. -/
def IsFull (A : CapAuth) : Prop :=
  ∀ l, A.readLocs l → A.writeLocs l

theorem IsFull.empty : CapAuth.empty.IsFull := fun _ h => h
theorem IsFull.singleton (l : Loc) : (CapAuth.singleton l).IsFull := fun _ h => h
theorem IsFull.union {A₁ A₂ : CapAuth} (h₁ : A₁.IsFull) (h₂ : A₂.IsFull) : (A₁ ∪ A₂).IsFull :=
  fun l h => match h with | .inl ha => .inl (h₁ l ha) | .inr hb => .inr (h₂ l hb)

/-- Every location in `A` is currently allocated and `.live` in `σ`. -/
def LiveIn (A : CapAuth) (σ : Store) : Prop :=
  ∀ l, A.readLocs l → ∃ n, σ.lookup l = some (.live n)

end CapAuth

/-- Computation-level use authority (`D ⊆ W ⊆ R`). -/
structure UseAuth where
  readLocs  : Loc → Prop
  writeLocs : Loc → Prop
  dropLocs  : Loc → Prop
  w_sub_r   : ∀ l, writeLocs l → readLocs l
  d_sub_w   : ∀ l, dropLocs l → writeLocs l

namespace UseAuth

def empty : UseAuth where
  readLocs  := fun _ => False
  writeLocs := fun _ => False
  dropLocs  := fun _ => False
  w_sub_r   := fun _ h => h
  d_sub_w   := fun _ h => h

def union (U₁ U₂ : UseAuth) : UseAuth where
  readLocs  := fun l => U₁.readLocs l ∨ U₂.readLocs l
  writeLocs := fun l => U₁.writeLocs l ∨ U₂.writeLocs l
  dropLocs  := fun l => U₁.dropLocs l ∨ U₂.dropLocs l
  w_sub_r   := fun l h => match h with
    | .inl h₁ => .inl (U₁.w_sub_r l h₁)
    | .inr h₂ => .inr (U₂.w_sub_r l h₂)
  d_sub_w   := fun l h => match h with
    | .inl h₁ => .inl (U₁.d_sub_w l h₁)
    | .inr h₂ => .inr (U₂.d_sub_w l h₂)

instance : EmptyCollection UseAuth := ⟨UseAuth.empty⟩
instance : Union UseAuth := ⟨UseAuth.union⟩

def toCapAuth (U : UseAuth) : CapAuth where
  readLocs  := U.readLocs
  writeLocs := U.writeLocs
  sub       := U.w_sub_r

def ofAccess (a : Access) (A : CapAuth) : UseAuth :=
  match a with
  | .M .ro => {
      readLocs  := A.readLocs
      writeLocs := fun _ => False
      dropLocs  := fun _ => False
      w_sub_r   := fun _ h => False.elim h
      d_sub_w   := fun _ h => h
    }
  | .M .epsilon => {
      readLocs  := A.readLocs
      writeLocs := A.writeLocs
      dropLocs  := fun _ => False
      w_sub_r   := A.sub
      d_sub_w   := fun _ h => False.elim h
    }
  | .drop => {
      readLocs  := A.readLocs
      writeLocs := A.writeLocs
      dropLocs  := A.writeLocs
      w_sub_r   := A.sub
      d_sub_w   := fun _ h => h
    }

def applyAccess (a : Access) (U : UseAuth) : UseAuth :=
  match a with
  | .M .epsilon => U
  | .M .ro => {
      readLocs  := U.readLocs
      writeLocs := U.dropLocs
      dropLocs  := U.dropLocs
      w_sub_r   := fun l h => U.w_sub_r l (U.d_sub_w l h)
      d_sub_w   := fun _ h => h
    }
  | .drop => {
      readLocs  := U.readLocs
      writeLocs := U.writeLocs
      dropLocs  := U.writeLocs
      w_sub_r   := U.w_sub_r
      d_sub_w   := fun _ h => h
    }

def Le (U₁ U₂ : UseAuth) : Prop :=
  (∀ l, U₁.readLocs l → U₂.readLocs l) ∧
  (∀ l, U₁.writeLocs l → U₂.writeLocs l) ∧
  (∀ l, U₁.dropLocs l → U₂.dropLocs l)

instance : LE UseAuth := ⟨UseAuth.Le⟩

theorem Le.refl (U : UseAuth) : U ≤ U := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem Le.trans {U₁ U₂ U₃ : UseAuth} (h₁ : U₁ ≤ U₂) (h₂ : U₂ ≤ U₃) : U₁ ≤ U₃ :=
  ⟨fun l h => h₂.1 l (h₁.1 l h),
   fun l h => h₂.2.1 l (h₁.2.1 l h),
   fun l h => h₂.2.2 l (h₁.2.2 l h)⟩

theorem Le.toCapAuth {U₁ U₂ : UseAuth} (h : U₁ ≤ U₂) : U₁.toCapAuth ≤ U₂.toCapAuth :=
  ⟨h.1, h.2.1⟩

theorem Le.empty (U : UseAuth) : ({} : UseAuth) ≤ U :=
  ⟨fun _ h => False.elim h, fun _ h => False.elim h, fun _ h => False.elim h⟩

theorem Le.union_l (U₁ U₂ : UseAuth) : U₁ ≤ (U₁ ∪ U₂) :=
  ⟨fun _ h => .inl h, fun _ h => .inl h, fun _ h => .inl h⟩

theorem Le.union_r (U₁ U₂ : UseAuth) : U₂ ≤ (U₁ ∪ U₂) :=
  ⟨fun _ h => .inr h, fun _ h => .inr h, fun _ h => .inr h⟩

theorem Le.union {U₁ U₂ U₃ : UseAuth} (h₁ : U₁ ≤ U₃) (h₂ : U₂ ≤ U₃) : (U₁ ∪ U₂) ≤ U₃ :=
  ⟨fun l h => h.elim (h₁.1 l) (h₂.1 l),
   fun l h => h.elim (h₁.2.1 l) (h₂.2.1 l),
   fun l h => h.elim (h₁.2.2 l) (h₂.2.2 l)⟩

theorem applyAccess_ofAccess (a b : Access) (A : CapAuth) :
    (UseAuth.ofAccess b A).applyAccess a = UseAuth.ofAccess (Access.compose a b) A := by
  cases a with
  | drop =>
    cases b with
    | drop => rfl
    | M mb => cases mb <;> rfl
  | M ma =>
    cases ma <;> (cases b with
      | drop => rfl
      | M mb => cases mb <;> rfl)

theorem applyAccess_union (a : Access) (U₁ U₂ : UseAuth) :
    (U₁ ∪ U₂).applyAccess a = (U₁.applyAccess a) ∪ (U₂.applyAccess a) := by
  cases a with
  | drop => rfl
  | M m => cases m <;> rfl

theorem applyAccess_empty (a : Access) :
    ({} : UseAuth).applyAccess a = {} := by
  cases a with
  | drop => rfl
  | M m => cases m <;> rfl

theorem ofAccess_mono {a₁ a₂ : Access} (h : a₁ ≤ a₂) (A : CapAuth) :
    UseAuth.ofAccess a₁ A ≤ UseAuth.ofAccess a₂ A := by
  cases h with
  | M hm =>
    cases hm with
    | refl => exact Le.refl _
    | ro_eps => exact ⟨fun _ h => h, fun _ h => False.elim h, fun _ h => h⟩
  | drop =>
    cases a₁ with
    | drop => exact Le.refl _
    | M m =>
      cases m with
      | ro => exact ⟨fun _ h => h, fun _ h => False.elim h, fun _ h => False.elim h⟩
      | epsilon => exact ⟨fun _ h => h, fun _ h => h, fun _ h => False.elim h⟩

theorem applyAccess_mono_mode {a₁ a₂ : Access} (h : a₁ ≤ a₂) (U : UseAuth) :
    U.applyAccess a₁ ≤ U.applyAccess a₂ := by
  cases h with
  | M hm =>
    cases hm with
    | refl => exact Le.refl _
    | ro_eps => exact ⟨fun _ h => h, fun l h => U.d_sub_w l h, fun _ h => h⟩
  | drop =>
    cases a₁ with
    | drop => exact Le.refl _
    | M m =>
      cases m with
      | ro => exact ⟨fun _ h => h, fun l h => U.d_sub_w l h, fun l h => U.d_sub_w l h⟩
      | epsilon => exact ⟨fun _ h => h, fun _ h => h, fun l h => U.d_sub_w l h⟩

theorem applyAccess_mono_set (a : Access) {U₁ U₂ : UseAuth} (h : U₁ ≤ U₂) :
    U₁.applyAccess a ≤ U₂.applyAccess a := by
  cases a with
  | drop => exact ⟨h.1, h.2.1, h.2.1⟩
  | M m =>
    cases m with
    | epsilon => exact h
    | ro => exact ⟨h.1, h.2.2, h.2.2⟩

/-- Every readable (hence every writable and droppable) location in `U` is `.live` in `σ`. -/
def LiveIn (U : UseAuth) (σ : Store) : Prop :=
  ∀ l, U.readLocs l → ∃ n, σ.lookup l = some (.live n)

theorem LiveIn.anti {U₁ U₂ : UseAuth} {σ : Store} (hle : U₁ ≤ U₂) (hlive : U₂.LiveIn σ) :
    U₁.LiveIn σ :=
  fun l h => hlive l (hle.1 l h)

theorem LiveIn.union {U₁ U₂ : UseAuth} {σ : Store} (h₁ : U₁.LiveIn σ) (h₂ : U₂.LiveIn σ) :
    (U₁ ∪ U₂).LiveIn σ :=
  fun l h => h.elim (h₁ l) (h₂ l)

end UseAuth

/-! ### Store Step Effect Contract (`StepEffect`) -/

/-- Operational effect contract of evaluating an expression from `σ` to `σ'` with trace `τ`
    under computation budget `U : UseAuth`. -/
structure StepEffect (U : UseAuth) (σ : Store) (τ : Trace) (σ' : Store) : Prop where
  size_le    : σ.size ≤ σ'.size
  reads_ok   : ∀ l, l < σ.size → (.read l ∈ τ ∨ .write l ∈ τ ∨ .drop l ∈ τ) → U.readLocs l
  writes_ok  : ∀ l, l < σ.size → .write l ∈ τ → U.writeLocs l
  drops_ok   : ∀ l, l < σ.size → .drop l ∈ τ → U.dropLocs l
  frame_val  : ∀ l n, σ.lookup l = some (.live n) → ¬ U.writeLocs l → ¬ U.dropLocs l →
                 σ'.lookup l = some (.live n)
  frame_live : ∀ l n, σ.lookup l = some (.live n) → ¬ U.dropLocs l →
                 ∃ n', σ'.lookup l = some (.live n')

namespace StepEffect

theorem refl (U : UseAuth) (σ : Store) : StepEffect U σ [] σ where
  size_le    := Nat.le_refl _
  reads_ok   := fun _ _ h => by simp at h
  writes_ok  := fun _ _ h => by simp at h
  drops_ok   := fun _ _ h => by simp at h
  frame_val  := fun _ _ h _ _ => h
  frame_live := fun _ n h _ => ⟨n, h⟩

theorem mono {U₁ U₂ : UseAuth} {σ σ' : Store} {τ : Trace}
    (hle : U₁ ≤ U₂) (heff : StepEffect U₁ σ τ σ') : StepEffect U₂ σ τ σ' where
  size_le    := heff.size_le
  reads_ok   := fun l hl h => hle.1 l (heff.reads_ok l hl h)
  writes_ok  := fun l hl h => hle.2.1 l (heff.writes_ok l hl h)
  drops_ok   := fun l hl h => hle.2.2 l (heff.drops_ok l hl h)
  frame_val  := fun l n hl hnw hnd =>
    heff.frame_val l n hl (fun hw => hnw (hle.2.1 l hw)) (fun hd => hnd (hle.2.2 l hd))
  frame_live := fun l n hl hnd =>
    heff.frame_live l n hl (fun hd => hnd (hle.2.2 l hd))

/-- Sequential composition of two `StepEffect`s where `U₂`'s pre-existing (`< σ₀.size`)
    locations are bounded by `U` (allowing `U₂` to freely use/drop cells allocated in step 1!). -/
theorem seq {U₁ U₂ U : UseAuth} {σ₀ σ₁ σ₂ : Store} {τ₁ τ₂ : Trace}
    (heff₁ : StepEffect U₁ σ₀ τ₁ σ₁)
    (heff₂ : StepEffect U₂ σ₁ τ₂ σ₂)
    (h₁ : U₁ ≤ U)
    (h₂_r : ∀ l, l < σ₀.size → U₂.readLocs l → U.readLocs l)
    (h₂_w : ∀ l, l < σ₀.size → U₂.writeLocs l → U.writeLocs l)
    (h₂_d : ∀ l, l < σ₀.size → U₂.dropLocs l → U.dropLocs l) :
    StepEffect U σ₀ (τ₁ ++ τ₂) σ₂ where
  size_le := Nat.le_trans heff₁.size_le heff₂.size_le
  reads_ok := by
    intro l hl hmem
    simp only [List.mem_append] at hmem
    rcases hmem with (hr | hr) | (hw | hw) | (hd | hd)
    · exact h₁.1 l (heff₁.reads_ok l hl (.inl hr))
    · exact h₂_r l hl (heff₂.reads_ok l (Nat.lt_of_lt_of_le hl heff₁.size_le) (.inl hr))
    · exact h₁.1 l (heff₁.reads_ok l hl (.inr (.inl hw)))
    · exact h₂_r l hl (heff₂.reads_ok l (Nat.lt_of_lt_of_le hl heff₁.size_le) (.inr (.inl hw)))
    · exact h₁.1 l (heff₁.reads_ok l hl (.inr (.inr hd)))
    · exact h₂_r l hl (heff₂.reads_ok l (Nat.lt_of_lt_of_le hl heff₁.size_le) (.inr (.inr hd)))
  writes_ok := by
    intro l hl hmem
    rw [List.mem_append] at hmem
    rcases hmem with hw | hw
    · exact h₁.2.1 l (heff₁.writes_ok l hl hw)
    · exact h₂_w l hl (heff₂.writes_ok l (Nat.lt_of_lt_of_le hl heff₁.size_le) hw)
  drops_ok := by
    intro l hl hmem
    rw [List.mem_append] at hmem
    rcases hmem with hd | hd
    · exact h₁.2.2 l (heff₁.drops_ok l hl hd)
    · exact h₂_d l hl (heff₂.drops_ok l (Nat.lt_of_lt_of_le hl heff₁.size_le) hd)
  frame_val := by
    intro l n hl hnw hnd
    have hlt : l < σ₀.size := Store.lookup_lt_size hl
    have hl₁ := heff₁.frame_val l n hl
      (fun hw => hnw (h₁.2.1 l hw)) (fun hd => hnd (h₁.2.2 l hd))
    exact heff₂.frame_val l n hl₁
      (fun hw => hnw (h₂_w l hlt hw)) (fun hd => hnd (h₂_d l hlt hd))
  frame_live := by
    intro l n hl hnd
    have hlt : l < σ₀.size := Store.lookup_lt_size hl
    obtain ⟨n₁, hl₁⟩ := heff₁.frame_live l n hl (fun hd => hnd (h₁.2.2 l hd))
    exact heff₂.frame_live l n₁ hl₁ (fun hd => hnd (h₂_d l hlt hd))

end StepEffect

/-! ### Semantic Environments and Capture Evaluation -/

/-- Semantic interpretation of a shape variable `X`: an authority-monotonic value predicate. -/
structure PreDenot where
  pred : CapAuth → Val → Prop
  mono : ∀ {A₁ A₂ : CapAuth} {v : Val}, A₁ ≤ A₂ → pred A₁ v → pred A₂ v

/-- Semantic environment assigning values + capability witnesses to term binders,
    `PreDenot` relations to shape binders, and capability witnesses to capture binders. -/
inductive SemEnv : Sig → Type where
  | empty    : SemEnv []
  | pushVar  : SemEnv s → Val → CapAuth → SemEnv (s,x)
  | pushTVar : SemEnv s → PreDenot → SemEnv (s,X)
  | pushCVar : SemEnv s → CapAuth → SemEnv (s,C)

namespace SemEnv

/-- Project `SemEnv s` to its underlying runtime `ValEnv s`. -/
def toValEnv : SemEnv s → ValEnv s
  | .empty => .empty
  | .pushVar γ v _ => γ.toValEnv.pushVar v
  | .pushTVar γ _ => γ.toValEnv.pushTVar
  | .pushCVar γ _ => γ.toValEnv.pushCVar

def lookupVar : SemEnv s → BVar s .var → Val × CapAuth
  | .pushVar _ v A, .here => (v, A)
  | .pushVar γ _ _, .there x => γ.lookupVar x
  | .pushTVar γ _, .there x => γ.lookupVar x
  | .pushCVar γ _, .there x => γ.lookupVar x

def lookupTVar : SemEnv s → BVar s .tvar → PreDenot
  | .pushTVar _ P, .here => P
  | .pushVar γ _ _, .there X => γ.lookupTVar X
  | .pushTVar γ _, .there X => γ.lookupTVar X
  | .pushCVar γ _, .there X => γ.lookupTVar X

def lookupCVar : SemEnv s → BVar s .cvar → CapAuth
  | .pushCVar _ A, .here => A
  | .pushVar γ _ _, .there c => γ.lookupCVar c
  | .pushTVar γ _, .there c => γ.lookupCVar c
  | .pushCVar γ _, .there c => γ.lookupCVar c

@[simp] theorem lookupVar_fst (γ : SemEnv s) (x : BVar s .var) :
    (γ.lookupVar x).1 = γ.toValEnv.lookupVar x := by
  induction γ with
  | empty => nomatch x
  | pushVar _ _ _ ih => cases x with | here => rfl | there x₀ => exact ih x₀
  | pushTVar _ _ ih => cases x with | there x₀ => exact ih x₀
  | pushCVar _ _ ih => cases x with | there x₀ => exact ih x₀

/-- Pull back a `SemEnv s₂` along a renaming `f : Rename s₁ s₂`? No—renamings map
    `BVar s₁ k → BVar s₂ k`, so `γ : SemEnv s₂` pulls back to `γ.pullback f`
    for capture/type evaluation! Wait: since `SemEnv` is an inductive spine,
    we evaluate `(C.rename f)` directly via `CaptureSet.denot_rename` using
    a semantic environment homomorphism `EnvMap f γ₁ γ₂`! -/
structure SubEnv (f : Rename s₁ s₂) (γ₁ : SemEnv s₁) (γ₂ : SemEnv s₂) : Prop where
  var_eq  : ∀ x, γ₂.lookupVar (f.var x) = γ₁.lookupVar x
  tvar_eq : ∀ X, γ₂.lookupTVar (f.var X) = γ₁.lookupTVar X
  cvar_eq : ∀ c, γ₂.lookupCVar (f.var c) = γ₁.lookupCVar c

theorem SubEnv.id (γ : SemEnv s) : SubEnv Rename.id γ γ where
  var_eq  := fun _ => rfl
  tvar_eq := fun _ => rfl
  cvar_eq := fun _ => rfl

theorem SubEnv.comp {f₁ : Rename s₁ s₂} {f₂ : Rename s₂ s₃}
    {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂} {γ₃ : SemEnv s₃}
    (h₁ : SubEnv f₁ γ₁ γ₂) (h₂ : SubEnv f₂ γ₂ γ₃) :
    SubEnv (f₁.comp f₂) γ₁ γ₃ where
  var_eq  := fun x => by simp only [Rename.comp]; rw [h₂.var_eq, h₁.var_eq]
  tvar_eq := fun X => by simp only [Rename.comp]; rw [h₂.tvar_eq, h₁.tvar_eq]
  cvar_eq := fun c => by simp only [Rename.comp]; rw [h₂.cvar_eq, h₁.cvar_eq]

theorem SubEnv.succ_var (γ : SemEnv s) (v : Val) (A : CapAuth) :
    SubEnv Rename.succ γ (γ.pushVar v A) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem SubEnv.succ_tvar (γ : SemEnv s) (P : PreDenot) :
    SubEnv Rename.succ γ (γ.pushTVar P) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem SubEnv.succ_cvar (γ : SemEnv s) (A : CapAuth) :
    SubEnv Rename.succ γ (γ.pushCVar A) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem SubEnv.lift_var {f : Rename s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (h : SubEnv f γ₁ γ₂) (v : Val) (A : CapAuth) :
    SubEnv (f.lift (k := .var)) (γ₁.pushVar v A) (γ₂.pushVar v A) where
  var_eq  := fun | .here => rfl | .there x => h.var_eq x
  tvar_eq := fun | .there X => h.tvar_eq X
  cvar_eq := fun | .there c => h.cvar_eq c

theorem SubEnv.lift_cvar {f : Rename s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (h : SubEnv f γ₁ γ₂) (A : CapAuth) :
    SubEnv (f.lift (k := .cvar)) (γ₁.pushCVar A) (γ₂.pushCVar A) where
  var_eq  := fun | .there x => h.var_eq x
  tvar_eq := fun | .there X => h.tvar_eq X
  cvar_eq := fun | .here => rfl | .there c => h.cvar_eq c

end SemEnv

/-- Evaluate a syntactic `CaptureSet s` in `γ : SemEnv s` to its `UseAuth`. -/
def CaptureSet.denot (γ : SemEnv s) : CaptureSet s → UseAuth
  | .empty => {}
  | .union C₁ C₂ => (C₁.denot γ) ∪ (C₂.denot γ)
  | .var a x => UseAuth.ofAccess a (γ.lookupVar x).2
  | .cvar a c => UseAuth.ofAccess a (γ.lookupCVar c)

@[simp] theorem CaptureSet.denot_empty (γ : SemEnv s) :
    CaptureSet.denot γ {} = {} := rfl

@[simp] theorem CaptureSet.denot_union (γ : SemEnv s) (C₁ C₂ : CaptureSet s) :
    (C₁ ∪ C₂).denot γ = (C₁.denot γ) ∪ (C₂.denot γ) := rfl

@[simp] theorem CaptureSet.denot_applyAccess (γ : SemEnv s) (a : Access) (C : CaptureSet s) :
    (C.applyAccess a).denot γ = (C.denot γ).applyAccess a := by
  induction C with
  | empty => exact (UseAuth.applyAccess_empty a).symm
  | union C₁ C₂ ih₁ ih₂ =>
    change (C₁.applyAccess a).denot γ ∪ (C₂.applyAccess a).denot γ =
      (C₁.denot γ ∪ C₂.denot γ).applyAccess a
    rw [ih₁, ih₂]
    exact (UseAuth.applyAccess_union a _ _).symm
  | var b x => exact (UseAuth.applyAccess_ofAccess a b _).symm
  | cvar b c => exact (UseAuth.applyAccess_ofAccess a b _).symm

theorem CaptureSet.denot_rename {f : Rename s₁ s₂} {γ₁ : SemEnv s₁} {γ₂ : SemEnv s₂}
    (hsub : SemEnv.SubEnv f γ₁ γ₂) (C : CaptureSet s₁) :
    (C.rename f).denot γ₂ = C.denot γ₁ := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [CaptureSet.rename, CaptureSet.denot, ih₁, ih₂]
  | var a x => simp [CaptureSet.rename, CaptureSet.denot, hsub.var_eq x]
  | cvar a c => simp [CaptureSet.rename, CaptureSet.denot, hsub.cvar_eq c]

theorem CaptureSet.denot_isAccessOnly_no_drop (γ : SemEnv s) {C : CaptureSet s}
    (h : C.isAccessOnly = true) : ∀ l, ¬ (C.denot γ).dropLocs l := by
  induction C with
  | empty => intro _ hd; exact hd
  | union C₁ C₂ ih₁ ih₂ =>
    simp only [CaptureSet.isAccessOnly, Bool.and_eq_true] at h
    intro l hd
    exact hd.elim (ih₁ h.1 l) (ih₂ h.2 l)
  | var a x =>
    cases a with
    | M m => cases m <;> (intro _ hd; exact hd)
    | drop => simp [CaptureSet.isAccessOnly] at h
  | cvar a c =>
    cases a with
    | M m => cases m <;> (intro _ hd; exact hd)
    | drop => simp [CaptureSet.isAccessOnly] at h

/-- Upper-bound check on a `CapAuth` against a `CaptureBound s`. -/
def CaptureBound.Allows (γ : SemEnv s) : CaptureBound s → CapAuth → Prop
  | .unbound, _ => True
  | .bound C, A => A ≤ (C.denot γ).toCapAuth

/-! ### Value, Existential, Expression, and Context Logical Relations -/

/-- Semantic carrier type indexed by `TySort`, enabling pure structural recursion on `Ty`. -/
@[reducible] def DenotSort : TySort → Type
  | .shape => CapAuth → Val → Prop
  | .capt  => CapAuth → Val → Prop
  | .exi   => Store → UseAuth → Store → Val → Prop

/-- Purely structural logical-relation denotation over `T : Ty sort s`. -/
def Ty.denot : {sort : TySort} → {s : Sig} → Ty sort s → SemEnv s → DenotSort sort
  | .shape, _, .top, _ => fun _ _ => True
  | .shape, _, .tvar X, γ => fun A v => (γ.lookupTVar X).pred A v
  | .shape, _, .unit, _ => fun _ v => v = .unit
  | .shape, _, .bool, _ => fun _ v => ∃ b, v = .bool b
  | .shape, _, .nat, _ => fun _ v => ∃ n, v = .nat n
  | .shape, _, .cell, _ => fun A v => ∃ l, v = .loc l ∧ A.writeLocs l
  | .shape, _, .reader, _ => fun A v => ∃ l, v = .loc l ∧ A.readLocs l
  | .shape, _, .box T, γ => fun _ v => ∃ u A_u, v = .box u ∧ T.denot γ A_u u
  | .shape, _, .prod T₁ T₂, γ => fun A v =>
      ∃ v₁ v₂ A₁ A₂,
        v = .pair v₁ v₂ ∧
        A₁ ≤ A ∧ A₂ ≤ A ∧
        T₁.denot γ A₁ v₁ ∧ T₂.denot γ A₂ v₂
  | .shape, _, .linProd T₁ T₂, γ => fun A v =>
      ∃ v₁ v₂ A₁ A₂ B₁ B₂,
        v = .linPair v₁ v₂ ∧
        CapAuth.Disjoint A₁ A₂ ∧
        A₁.IsFull ∧ A₂.IsFull ∧
        (A₁ ∪ A₂) ≤ A ∧
        T₁.denot (γ.pushCVar A₁) B₁ v₁ ∧
        T₂.denot (γ.pushCVar A₂) B₂ v₂
  | .shape, _, .sum T₁ T₂, γ => fun A v =>
      (∃ v₁ A₁, v = .inl v₁ ∧ A₁ ≤ A ∧ T₁.denot γ A₁ v₁) ∨
      (∃ v₂ A₂, v = .inr v₂ ∧ A₂ ≤ A ∧ T₂.denot γ A₂ v₂)
  | .shape, _, .tagged κ S, γ => fun A v =>
      v.hasTag κ = true ∧ S.denot γ A v
  | .shape, _, .arrow T₁ E₂, γ => fun A v =>
      ∃ (s_f : Sig) (ρ_f : ValEnv s_f) (body : Exp (s_f,x)) (A₀ : CapAuth),
        v = .clos ρ_f body ∧
        A₀ ≤ A ∧
        ∀ (σ : Store) (v_arg : Val) (A_arg : CapAuth),
          T₁.denot γ A_arg v_arg →
          let U_call := UseAuth.ofAccess (.M .epsilon) (A₀ ∪ A_arg)
          U_call.LiveIn σ →
          ∃ fuel v_res σ' τ,
            eval fuel σ (ρ_f.pushVar v_arg) body = .ok v_res σ' τ ∧
            StepEffect U_call σ τ σ' ∧
            E₂.denot (γ.pushVar v_arg A_arg) σ U_call σ' v_res
  | .shape, _, .consumer T₁ E₂, γ => fun A v =>
      ∃ (s_f : Sig) (ρ_f : ValEnv s_f) (body : Exp ((s_f,C),x)) (A₀ : CapAuth),
        v = .consumer ρ_f body ∧
        A₀ ≤ A ∧
        ∀ (σ : Store) (v_arg : Val) (A_c B_arg : CapAuth),
          A_c.IsFull →
          CapAuth.Disjoint A_c A₀ →
          T₁.denot (γ.pushCVar A_c) B_arg v_arg →
          let U_call := (UseAuth.ofAccess (.M .epsilon) (A₀ ∪ B_arg)) ∪ (UseAuth.ofAccess .drop A_c)
          U_call.LiveIn σ →
          ∃ fuel v_res σ' τ,
            eval fuel σ ((ρ_f.pushCVar).pushVar v_arg) body = .ok v_res σ' τ ∧
            StepEffect U_call σ τ σ' ∧
            E₂.denot γ σ U_call σ' v_res
  | .shape, _, .poly S₁ E₂, γ => fun A v =>
      ∃ (s_f : Sig) (ρ_f : ValEnv s_f) (body : Exp (s_f,X)) (A₀ : CapAuth),
        v = .tclos ρ_f body ∧
        A₀ ≤ A ∧
        ∀ (σ : Store) (P : PreDenot),
          (∀ A_p v_p, P.pred A_p v_p → S₁.denot γ A_p v_p) →
          let U_call := UseAuth.ofAccess (.M .epsilon) A₀
          U_call.LiveIn σ →
          ∃ fuel v_res σ' τ,
            eval fuel σ ρ_f.pushTVar body = .ok v_res σ' τ ∧
            StepEffect U_call σ τ σ' ∧
            E₂.denot (γ.pushTVar P) σ U_call σ' v_res
  | .shape, _, .cpoly auth B E₂, γ => fun A v =>
      ∃ (s_f : Sig) (ρ_f : ValEnv s_f) (body : Exp (s_f,C)) (A₀ : CapAuth),
        v = .cclos ρ_f body ∧
        A₀ ≤ A ∧
        ∀ (σ : Store) (A_c : CapAuth),
          B.Allows γ A_c →
          (auth = .exclusive → CapAuth.Disjoint A_c A₀) →
          let U_call := UseAuth.ofAccess (.M .epsilon) (A₀ ∪ A_c)
          U_call.LiveIn σ →
          ∃ fuel v_res σ' τ,
            eval fuel σ ρ_f.pushCVar body = .ok v_res σ' τ ∧
            StepEffect U_call σ τ σ' ∧
            E₂.denot (γ.pushCVar A_c) σ U_call σ' v_res
  | .capt, _, .capt C S, γ => fun A v =>
      A ≤ (C.denot γ).toCapAuth ∧ S.denot γ A v
  | .exi, _, .typ T, γ => fun _ _ _ v =>
      ∃ A, T.denot γ A v
  | .exi, _, .exi T, γ => fun σ₀ U σ₁ v =>
      ∃ A_c A_v : CapAuth,
        A_c.IsFull ∧
        A_c.LiveIn σ₁ ∧
        (∀ l, l < σ₀.size → A_c.readLocs l → U.dropLocs l) ∧
        T.denot (γ.pushCVar A_c) A_v v

/-- Shape denotation `ShapeDenot γ S A v`. -/
abbrev ShapeDenot (γ : SemEnv s) (S : Ty .shape s) (A : CapAuth) (v : Val) : Prop :=
  S.denot γ A v

/-- Capturing type denotation `CaptDenot γ T v` (`∃ A, T.denot γ A v`). -/
def CaptDenot (γ : SemEnv s) (T : Ty .capt s) (v : Val) : Prop :=
  ∃ A : CapAuth, T.denot γ A v

/-- Existential result denotation `ExiDenot γ E σ₀ U σ₁ v`. -/
abbrev ExiDenot (γ : SemEnv s) (E : Ty .exi s) (σ₀ : Store) (U : UseAuth) (σ₁ : Store) (v : Val) : Prop :=
  E.denot γ σ₀ U σ₁ v

/-- Every active separate root in `Γ` has all its locations allocated (`< σ.size`) in `σ`. -/
def SepRootsInDom (Γ : Ctx s) (γ : SemEnv s) (σ : Store) : Prop :=
  ∀ {c : BVar s .cvar} {auth : Authority} {B : CaptureBound s},
    Γ.LookupCVar c auth B →
    auth.isSeparateRoot = true →
    ∀ l, (γ.lookupCVar c).readLocs l → l < σ.size

/-- Expression semantic typing `ExpDenot Γ γ U e E`: for any initial store `σ` in which
    every location authorized by `U` is `.live` and active separate roots lie in `σ`'s domain,
    `e` terminates without error within authority `U` and yields a result in `ExiDenot`. -/
def ExpDenot (Γ : Ctx s) (γ : SemEnv s) (U : CaptureSet s) (e : Exp s) (E : Ty .exi s) : Prop :=
  ∀ σ : Store,
    SepRootsInDom Γ γ σ →
    (U.denot γ).LiveIn σ →
    ∃ fuel v σ' τ,
      eval fuel σ γ.toValEnv e = .ok v σ' τ ∧
      StepEffect (U.denot γ) σ τ σ' ∧
      ExiDenot γ E σ (U.denot γ) σ' v

/-- Context realization `EnvDenot Γ γ`. -/
structure EnvDenot (Γ : Ctx s) (γ : SemEnv s) : Prop where
  vars_ok :
    ∀ {x : BVar s .var} {T : Ty .capt s},
      Γ.LookupVar x T →
      T.denot γ (γ.lookupVar x).2 (γ.lookupVar x).1
  tvars_ok :
    ∀ {X : BVar s .tvar} {S : Ty .shape s},
      Γ.LookupTVar X S →
      ∀ A v, (γ.lookupTVar X).pred A v → S.denot γ A v
  cvars_bound :
    ∀ {c : BVar s .cvar} {auth : Authority} {B : CaptureBound s},
      Γ.LookupCVar c auth B →
      B.Allows γ (γ.lookupCVar c) ∧
      (auth = .consumable → (γ.lookupCVar c).IsFull)
  roots_sep :
    ∀ {c₁ c₂ : BVar s .cvar} {auth₁ auth₂ : Authority},
      Γ.LookupCVar c₁ auth₁ .unbound →
      Γ.LookupCVar c₂ auth₂ .unbound →
      auth₁.isSeparateRoot = true →
      auth₂.isSeparateRoot = true →
      c₁ ≠ c₂ →
      CapAuth.Disjoint (γ.lookupCVar c₁) (γ.lookupCVar c₂)

/-- Semantic typing of open expressions `U # Γ ⊨ e : E`. -/
def SemTyped (U : CaptureSet s) (Γ : Ctx s) (e : Exp s) (E : Ty .exi s) : Prop :=
  ∀ γ : SemEnv s, EnvDenot Γ γ → ExpDenot Γ γ U e E

end Patterns
