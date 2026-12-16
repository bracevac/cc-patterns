/-!
# Intrinsically-Scoped De Bruijn Infrastructure

Scopes (`Sig`), typed de Bruijn indices (`BVar`), and variable renamings (`Rename`)
for terms (`.var`), shapes (`.tvar`), and capabilities (`.cvar`), including
multi-binder extensions (`++ₛ`) for nested pattern scopes.
-/

namespace Patterns

/-- Kind of a bound variable in scope. -/
inductive Kind : Type where
  | var  : Kind
  | tvar : Kind
  | cvar : Kind
  deriving DecidableEq, Repr

/-- A scope signature lists the kinds of variables in scope (most recent first). -/
abbrev Sig : Type := List Kind

/-- Extend a signature with one binder of kind `k`. -/
@[reducible] def Sig.extend (s : Sig) (k : Kind) : Sig := k :: s

/-- Extend a signature with a term variable. -/
@[reducible] def Sig.extendVar (s : Sig) : Sig := .var :: s

/-- Extend a signature with a shape variable. -/
@[reducible] def Sig.extendTVar (s : Sig) : Sig := .tvar :: s

/-- Extend a signature with a capture variable. -/
@[reducible] def Sig.extendCVar (s : Sig) : Sig := .cvar :: s

/-- Extend a signature left-to-right by a list of binder kinds `δ`. -/
@[reducible] def Sig.extendMany : Sig → List Kind → Sig
  | s, [] => s
  | s, k :: ks => (s.extend k).extendMany ks

postfix:80 ",x" => Sig.extendVar
postfix:80 ",X" => Sig.extendTVar
postfix:80 ",C" => Sig.extendCVar
infixl:65 ",," => Sig.extend
infixl:65 " ++ₛ " => Sig.extendMany

@[simp] theorem Sig.extendMany_nil (s : Sig) : (s ++ₛ []) = s := rfl

@[simp] theorem Sig.extendMany_cons (s : Sig) (k : Kind) (ks : List Kind) :
    (s ++ₛ (k :: ks)) = ((s,,k) ++ₛ ks) := rfl

theorem Sig.extendMany_append (s : Sig) (δ₁ δ₂ : List Kind) :
    (s ++ₛ (δ₁ ++ δ₂)) = ((s ++ₛ δ₁) ++ₛ δ₂) := by
  induction δ₁ generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih (s,,k)

/-- Intrinsically-scoped de Bruijn variable of kind `k` in scope `s`. -/
inductive BVar : Sig → Kind → Type where
  | here  : BVar (s,,k) k
  | there : BVar s k → BVar (s,,k₀) k
  deriving DecidableEq, Repr

/-- Cast a `BVar` along an equality of signatures. -/
def BVar.castSig {s₁ s₂ : Sig} (h : s₁ = s₂) (x : BVar s₁ k) : BVar s₂ k :=
  h ▸ x

@[simp] theorem BVar.castSig_rfl (x : BVar s k) : x.castSig rfl = x := rfl

/-- A renaming maps every bound variable in `s₁` to a variable of the same kind in `s₂`. -/
structure Rename (s₁ s₂ : Sig) where
  var : {k : Kind} → BVar s₁ k → BVar s₂ k

/-- Identity renaming. -/
def Rename.id {s : Sig} : Rename s s where
  var := fun x => x

/-- Sequential composition of renamings (`f₁` followed by `f₂`). -/
def Rename.comp {s₁ s₂ s₃ : Sig} (f₁ : Rename s₁ s₂) (f₂ : Rename s₂ s₃) : Rename s₁ s₃ where
  var := fun x => f₂.var (f₁.var x)

/-- Lift a renaming under one binder of kind `k`. -/
def Rename.lift (f : Rename s₁ s₂) {k : Kind} : Rename (s₁,,k) (s₂,,k) where
  var := fun
    | .here => .here
    | .there x => .there (f.var x)

/-- Single-binder weakening. -/
def Rename.succ {s : Sig} {k : Kind} : Rename s (s,,k) where
  var := fun x => .there x

/-- Lift a renaming across a multi-binder pattern extension `δ`. -/
def Rename.liftMany {s₁ s₂ : Sig} (f : Rename s₁ s₂) : (δ : List Kind) → Rename (s₁ ++ₛ δ) (s₂ ++ₛ δ)
  | [] => f
  | k :: ks => Rename.liftMany (f.lift (k := k)) ks

/-- Weaken variables across a multi-binder pattern extension `δ`. -/
def Rename.weakenMany : {s : Sig} → (δ : List Kind) → Rename s (s ++ₛ δ)
  | _, [] => Rename.id
  | s, k :: ks => (@Rename.succ s k).comp (Rename.weakenMany ks)

/-- Cast a renaming's codomain along a signature equality. -/
def Rename.castCod {s₁ s₂ s₂' : Sig} (h : s₂ = s₂') (f : Rename s₁ s₂) : Rename s₁ s₂' :=
  h ▸ f

theorem Rename.funext {f₁ f₂ : Rename s₁ s₂}
    (h : ∀ {k : Kind} (x : BVar s₁ k), f₁.var x = f₂.var x) : f₁ = f₂ := by
  cases f₁; cases f₂
  congr
  funext k x
  exact h x

@[simp] theorem Rename.id_comp (f : Rename s₁ s₂) : Rename.id.comp f = f := by
  apply Rename.funext; intro _ _; rfl

@[simp] theorem Rename.comp_id (f : Rename s₁ s₂) : f.comp Rename.id = f := by
  apply Rename.funext; intro _ _; rfl

theorem Rename.comp_assoc (f : Rename s₁ s₂) (g : Rename s₂ s₃) (h : Rename s₃ s₄) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  apply Rename.funext; intro _ _; rfl

@[simp] theorem Rename.lift_id {s : Sig} {k : Kind} :
    (Rename.id (s := s)).lift (k := k) = Rename.id := by
  apply Rename.funext
  intro _ x
  cases x <;> rfl

theorem Rename.lift_comp {f₁ : Rename s₁ s₂} {f₂ : Rename s₂ s₃} {k : Kind} :
    (f₁.comp f₂).lift (k := k) = (f₁.lift (k := k)).comp (f₂.lift (k := k)) := by
  apply Rename.funext
  intro _ x
  cases x <;> rfl

theorem Rename.succ_lift_comm {f : Rename s₁ s₂} {k : Kind} :
    (@Rename.succ s₁ k).comp (f.lift (k := k)) = f.comp (@Rename.succ s₂ k) := by
  apply Rename.funext
  intro _ x
  cases x <;> rfl

@[simp] theorem Rename.liftMany_id {s : Sig} (δ : List Kind) :
    (Rename.id (s := s)).liftMany δ = Rename.id := by
  induction δ generalizing s with
  | nil => rfl
  | cons k ks ih =>
    simp only [Rename.liftMany, Rename.lift_id]
    exact ih

theorem Rename.liftMany_comp {f₁ : Rename s₁ s₂} {f₂ : Rename s₂ s₃} (δ : List Kind) :
    (f₁.comp f₂).liftMany δ = (f₁.liftMany δ).comp (f₂.liftMany δ) := by
  induction δ generalizing s₁ s₂ s₃ with
  | nil => rfl
  | cons k ks ih =>
    simp only [Rename.liftMany, Rename.lift_comp]
    exact ih

theorem Rename.weakenMany_liftMany_comm {f : Rename s₁ s₂} (δ : List Kind) :
    (Rename.weakenMany δ).comp (f.liftMany δ) = f.comp (Rename.weakenMany δ) := by
  induction δ generalizing s₁ s₂ with
  | nil => rfl
  | cons k ks ih =>
    simp only [Rename.weakenMany, Rename.liftMany]
    rw [Rename.comp_assoc, ih, ← Rename.comp_assoc, Rename.succ_lift_comm, Rename.comp_assoc]

end Patterns
