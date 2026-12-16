import Patterns.Syntax.Ty

/-!
# Type and Capture Substitutions

Simultaneous substitutions `Subst s₁ s₂` mapping term variables to term variables,
shape variables to shapes, and capture variables to capture sets, used for
dependent application `[x := y]E`, type instantiation `[X := S]E`, capture
instantiation `[c := D]E`, and linear product construction `[c₁ := C₁, c₂ := C₂]`.
-/

namespace Patterns

/-- Simultaneous substitution from scope `s₁` into scope `s₂`. -/
structure Subst (s₁ s₂ : Sig) where
  var  : BVar s₁ .var  → BVar s₂ .var
  tvar : BVar s₁ .tvar → Ty .shape s₂
  cvar : BVar s₁ .cvar → CaptureSet s₂

namespace Subst

/-- Convert a `Rename` into a `Subst`. -/
def ofRename (f : Rename s₁ s₂) : Subst s₁ s₂ where
  var  := fun x => f.var x
  tvar := fun X => .tvar (f.var X)
  cvar := fun c => .cvar (.M .epsilon) (f.var c)

/-- Identity substitution. -/
def id {s : Sig} : Subst s s := ofRename Rename.id

/-- Post-compose a substitution with a renaming. -/
def compRename (σ : Subst s₁ s₂) (f : Rename s₂ s₃) : Subst s₁ s₃ where
  var  := fun x => f.var (σ.var x)
  tvar := fun X => (σ.tvar X).rename f
  cvar := fun c => (σ.cvar c).rename f

/-- Pre-compose a renaming with a substitution. -/
def renameComp (f : Rename s₁ s₂) (σ : Subst s₂ s₃) : Subst s₁ s₃ where
  var  := fun x => σ.var (f.var x)
  tvar := fun X => σ.tvar (f.var X)
  cvar := fun c => σ.cvar (f.var c)

/-- Lift a substitution under one binder of kind `k`. -/
def lift (σ : Subst s₁ s₂) {k : Kind} : Subst (s₁,,k) (s₂,,k) :=
  match k with
  | .var => {
      var  := fun | .here => .here | .there x => .there (σ.var x)
      tvar := fun | .there X => (σ.tvar X).rename Rename.succ
      cvar := fun | .there c => (σ.cvar c).rename Rename.succ
    }
  | .tvar => {
      var  := fun | .there x => .there (σ.var x)
      tvar := fun | .here => .tvar .here | .there X => (σ.tvar X).rename Rename.succ
      cvar := fun | .there c => (σ.cvar c).rename Rename.succ
    }
  | .cvar => {
      var  := fun | .there x => .there (σ.var x)
      tvar := fun | .there X => (σ.tvar X).rename Rename.succ
      cvar := fun | .here => .cvar (.M .epsilon) .here | .there c => (σ.cvar c).rename Rename.succ
    }

/-- Substitute the top term binder `.here` with `y : BVar s .var`. -/
def openVar (y : BVar s .var) : Subst (s,x) s where
  var := fun
    | .here => y
    | .there x => x
  tvar := fun
    | .there X => .tvar X
  cvar := fun
    | .there c => .cvar (.M .epsilon) c

/-- Substitute the top shape binder `.here` with `S : Ty .shape s`. -/
def openTVar (S : Ty .shape s) : Subst (s,X) s where
  var := fun
    | .there x => x
  tvar := fun
    | .here => S
    | .there X => .tvar X
  cvar := fun
    | .there c => .cvar (.M .epsilon) c

/-- Substitute the top capture binder `.here` with `D : CaptureSet s`. -/
def openCVar (D : CaptureSet s) : Subst (s,C) s where
  var := fun
    | .there x => x
  tvar := fun
    | .there X => .tvar X
  cvar := fun
    | .here => D
    | .there c => .cvar (.M .epsilon) c

theorem funext {σ₁ σ₂ : Subst s₁ s₂}
    (hvar  : ∀ x, σ₁.var x = σ₂.var x)
    (htvar : ∀ X, σ₁.tvar X = σ₂.tvar X)
    (hcvar : ∀ c, σ₁.cvar c = σ₂.cvar c) : σ₁ = σ₂ := by
  cases σ₁; cases σ₂
  congr
  · funext x; exact hvar x
  · funext X; exact htvar X
  · funext c; exact hcvar c

theorem lift_ofRename (f : Rename s₁ s₂) {k : Kind} :
    (Subst.ofRename f).lift (k := k) = Subst.ofRename (f.lift (k := k)) := by
  cases k <;> {
    apply funext
    · intro x; cases x <;> rfl
    · intro X; cases X <;> rfl
    · intro c; cases c <;> rfl
  }

@[simp] theorem lift_id {s : Sig} {k : Kind} :
    (Subst.id (s := s)).lift (k := k) = Subst.id := by
  rw [Subst.id, lift_ofRename, Rename.lift_id]; rfl

theorem lift_compRename (σ : Subst s₁ s₂) (f : Rename s₂ s₃) {k : Kind} :
    (σ.compRename f).lift (k := k) = (σ.lift (k := k)).compRename (f.lift (k := k)) := by
  cases k <;> {
    apply funext
    · intro x; cases x <;> rfl
    · intro X
      cases X <;> first
        | rfl
        | (rename_i X₀; simp only [lift, compRename]; exact (Ty.weaken_rename_comm (σ.tvar X₀) f).symm)
    · intro c
      cases c <;> first
        | rfl
        | (rename_i c₀; simp only [lift, compRename, CaptureSet.rename_comp, Rename.succ_lift_comm])
  }

theorem lift_renameComp (f : Rename s₁ s₂) (σ : Subst s₂ s₃) {k : Kind} :
    (Subst.renameComp f σ).lift (k := k) = Subst.renameComp (f.lift (k := k)) (σ.lift (k := k)) := by
  cases k <;> {
    apply funext
    · intro x; cases x <;> rfl
    · intro X; cases X <;> rfl
    · intro c; cases c <;> rfl
  }

theorem succ_openVar (y : BVar s .var) :
    Subst.renameComp (@Rename.succ s .var) (Subst.openVar y) = Subst.id := by
  apply funext <;> (intro _; rfl)

theorem succ_openTVar (S : Ty .shape s) :
    Subst.renameComp (@Rename.succ s .tvar) (Subst.openTVar S) = Subst.id := by
  apply funext <;> (intro _; rfl)

theorem succ_openCVar (D : CaptureSet s) :
    Subst.renameComp (@Rename.succ s .cvar) (Subst.openCVar D) = Subst.id := by
  apply funext <;> (intro _; rfl)

end Subst

/-- Apply a substitution to a capture set. -/
def CaptureSet.subst : CaptureSet s₁ → Subst s₁ s₂ → CaptureSet s₂
  | .empty, _ => .empty
  | .union C₁ C₂, σ => .union (C₁.subst σ) (C₂.subst σ)
  | .var a x, σ => .var a (σ.var x)
  | .cvar a c, σ => (σ.cvar c).applyAccess a

/-- Apply a substitution to a capture bound. -/
def CaptureBound.subst : CaptureBound s₁ → Subst s₁ s₂ → CaptureBound s₂
  | .unbound, _ => .unbound
  | .bound C, σ => .bound (C.subst σ)

/-- Apply a substitution to a type. -/
def Ty.subst : Ty sort s₁ → Subst s₁ s₂ → Ty sort s₂
  | .top, _ => .top
  | .tvar X, σ => σ.tvar X
  | .unit, _ => .unit
  | .bool, _ => .bool
  | .nat, _ => .nat
  | .cell, _ => .cell
  | .reader, _ => .reader
  | .box T, σ => .box (T.subst σ)
  | .prod T₁ T₂, σ => .prod (T₁.subst σ) (T₂.subst σ)
  | .linProd T₁ T₂, σ => .linProd (T₁.subst σ.lift) (T₂.subst σ.lift)
  | .sum T₁ T₂, σ => .sum (T₁.subst σ) (T₂.subst σ)
  | .tagged κ S, σ => .tagged κ (S.subst σ)
  | .arrow T₁ E₂, σ => .arrow (T₁.subst σ) (E₂.subst σ.lift)
  | .consumer T₁ E₂, σ => .consumer (T₁.subst σ.lift) (E₂.subst σ)
  | .poly S₁ E₂, σ => .poly (S₁.subst σ) (E₂.subst σ.lift)
  | .cpoly a B E₂, σ => .cpoly a (B.subst σ) (E₂.subst σ.lift)
  | .capt C S, σ => .capt (C.subst σ) (S.subst σ)
  | .typ T, σ => .typ (T.subst σ)
  | .exi T, σ => .exi (T.subst σ.lift)

@[simp] theorem CaptureSet.applyAccess_subst (a : Access) (C : CaptureSet s₁) (σ : Subst s₁ s₂) :
    (C.applyAccess a).subst σ = (C.subst σ).applyAccess a := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [CaptureSet.applyAccess, CaptureSet.subst, ih₁, ih₂]
  | var b x => rfl
  | cvar b c => simp [CaptureSet.applyAccess, CaptureSet.subst]

@[simp] theorem CaptureSet.subst_ofRename (C : CaptureSet s₁) (f : Rename s₁ s₂) :
    C.subst (Subst.ofRename f) = C.rename f := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [CaptureSet.subst, CaptureSet.rename, ih₁, ih₂]
  | var a x => rfl
  | cvar a c => simp [CaptureSet.subst, Subst.ofRename, CaptureSet.applyAccess, CaptureSet.rename]

@[simp] theorem CaptureSet.subst_id (C : CaptureSet s) : C.subst Subst.id = C := by
  rw [Subst.id, CaptureSet.subst_ofRename, CaptureSet.rename_id]

theorem CaptureSet.rename_subst (C : CaptureSet s₁) (f : Rename s₁ s₂) (σ : Subst s₂ s₃) :
    (C.rename f).subst σ = C.subst (Subst.renameComp f σ) := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [CaptureSet.rename, CaptureSet.subst, ih₁, ih₂]
  | var _ _ => rfl
  | cvar _ _ => rfl

theorem CaptureSet.subst_rename (C : CaptureSet s₁) (σ : Subst s₁ s₂) (f : Rename s₂ s₃) :
    (C.subst σ).rename f = C.subst (σ.compRename f) := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [CaptureSet.subst, CaptureSet.rename, ih₁, ih₂]
  | var _ _ => rfl
  | cvar _ _ => simp [CaptureSet.subst, Subst.compRename]

@[simp] theorem CaptureBound.subst_ofRename (B : CaptureBound s₁) (f : Rename s₁ s₂) :
    B.subst (Subst.ofRename f) = B.rename f := by
  cases B <;> simp [CaptureBound.subst, CaptureBound.rename]

@[simp] theorem CaptureBound.subst_id (B : CaptureBound s) : B.subst Subst.id = B := by
  rw [Subst.id, CaptureBound.subst_ofRename, CaptureBound.rename_id]

theorem CaptureBound.rename_subst (B : CaptureBound s₁) (f : Rename s₁ s₂) (σ : Subst s₂ s₃) :
    (B.rename f).subst σ = B.subst (Subst.renameComp f σ) := by
  cases B <;> simp [CaptureBound.rename, CaptureBound.subst, CaptureSet.rename_subst]

theorem CaptureBound.subst_rename (B : CaptureBound s₁) (σ : Subst s₁ s₂) (f : Rename s₂ s₃) :
    (B.subst σ).rename f = B.subst (σ.compRename f) := by
  cases B <;> simp [CaptureBound.subst, CaptureBound.rename, CaptureSet.subst_rename]

@[simp] theorem Ty.subst_ofRename (T : Ty sort s₁) (f : Rename s₁ s₂) :
    T.subst (Subst.ofRename f) = T.rename f := by
  induction T generalizing s₂ with
  | top | tvar _ | unit | bool | nat | cell | reader => rfl
  | box _ ih => simp [Ty.subst, Ty.rename, ih]
  | prod _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, ih₁, ih₂]
  | linProd _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, Subst.lift_ofRename, ih₁, ih₂]
  | sum _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, ih₁, ih₂]
  | tagged _ _ ih => simp [Ty.subst, Ty.rename, ih]
  | arrow _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, Subst.lift_ofRename, ih₁, ih₂]
  | consumer _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, Subst.lift_ofRename, ih₁, ih₂]
  | poly _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, Subst.lift_ofRename, ih₁, ih₂]
  | cpoly _ _ _ ih => simp [Ty.subst, Ty.rename, Subst.lift_ofRename, ih]
  | capt _ _ ih => simp [Ty.subst, Ty.rename, ih]
  | typ _ ih => simp [Ty.subst, Ty.rename, ih]
  | exi _ ih => simp [Ty.subst, Ty.rename, Subst.lift_ofRename, ih]

@[simp] theorem Ty.subst_id (T : Ty sort s) : T.subst Subst.id = T := by
  rw [Subst.id, Ty.subst_ofRename, Ty.rename_id]

theorem Ty.rename_subst (T : Ty sort s₁) (f : Rename s₁ s₂) (σ : Subst s₂ s₃) :
    (T.rename f).subst σ = T.subst (Subst.renameComp f σ) := by
  induction T generalizing s₂ s₃ with
  | top | tvar _ | unit | bool | nat | cell | reader => rfl
  | box _ ih => simp [Ty.rename, Ty.subst, ih]
  | prod _ _ ih₁ ih₂ => simp [Ty.rename, Ty.subst, ih₁, ih₂]
  | linProd _ _ ih₁ ih₂ => simp [Ty.rename, Ty.subst, Subst.lift_renameComp, ih₁, ih₂]
  | sum _ _ ih₁ ih₂ => simp [Ty.rename, Ty.subst, ih₁, ih₂]
  | tagged _ _ ih => simp [Ty.rename, Ty.subst, ih]
  | arrow _ _ ih₁ ih₂ => simp [Ty.rename, Ty.subst, Subst.lift_renameComp, ih₁, ih₂]
  | consumer _ _ ih₁ ih₂ => simp [Ty.rename, Ty.subst, Subst.lift_renameComp, ih₁, ih₂]
  | poly _ _ ih₁ ih₂ => simp [Ty.rename, Ty.subst, Subst.lift_renameComp, ih₁, ih₂]
  | cpoly _ _ _ ih => simp [Ty.rename, Ty.subst, CaptureBound.rename_subst, Subst.lift_renameComp, ih]
  | capt _ _ ih => simp [Ty.rename, Ty.subst, CaptureSet.rename_subst, ih]
  | typ _ ih => simp [Ty.rename, Ty.subst, ih]
  | exi _ ih => simp [Ty.rename, Ty.subst, Subst.lift_renameComp, ih]

theorem Ty.subst_rename (T : Ty sort s₁) (σ : Subst s₁ s₂) (f : Rename s₂ s₃) :
    (T.subst σ).rename f = T.subst (σ.compRename f) := by
  induction T generalizing s₂ s₃ with
  | top | tvar _ | unit | bool | nat | cell | reader => rfl
  | box _ ih => simp [Ty.subst, Ty.rename, ih]
  | prod _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, ih₁, ih₂]
  | linProd _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, Subst.lift_compRename, ih₁, ih₂]
  | sum _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, ih₁, ih₂]
  | tagged _ _ ih => simp [Ty.subst, Ty.rename, ih]
  | arrow _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, Subst.lift_compRename, ih₁, ih₂]
  | consumer _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, Subst.lift_compRename, ih₁, ih₂]
  | poly _ _ ih₁ ih₂ => simp [Ty.subst, Ty.rename, Subst.lift_compRename, ih₁, ih₂]
  | cpoly _ _ _ ih => simp [Ty.subst, Ty.rename, CaptureBound.subst_rename, Subst.lift_compRename, ih]
  | capt _ _ ih => simp [Ty.subst, Ty.rename, CaptureSet.subst_rename, ih]
  | typ _ ih => simp [Ty.subst, Ty.rename, ih]
  | exi _ ih => simp [Ty.subst, Ty.rename, Subst.lift_compRename, ih]

end Patterns
