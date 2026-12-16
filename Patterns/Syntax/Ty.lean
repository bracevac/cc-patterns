import Patterns.Syntax.CaptureSet

/-!
# Types of Capybara-pat

Intrinsically-scoped types indexed by `TySort` (`.shape`, `.capt`, `.exi`):
- Shape variables `X` range over `.shape`.
- Boxes `□T` (`.box T`) are pure shapes wrapping a capturing type `T`.
- Products `T₁ × T₂` (`.prod T₁ T₂`) and sums `T₁ + T₂` (`.sum T₁ T₂`) take
  *capturing* component types directly, unifying unboxed case classes and
  boxed generic tuples/options `((□A)^∅ × (□B)^∅)^∅`.
- Linear products `T₁ ⊗ T₂` (`.linProd T₁ T₂`) bind two disjoint consumable
  component capability roots.
-/

namespace Patterns

/-- Sort of a type expression. -/
inductive TySort : Type where
  | shape : TySort
  | capt  : TySort
  | exi   : TySort
  deriving DecidableEq, Repr

/-- Authority discipline on a quantified capture parameter (`∀[c]` vs `∀![c]`). -/
inductive ParamAuth : Type where
  | shared    : ParamAuth
  | exclusive : ParamAuth
  deriving DecidableEq, Repr

/-- Runtime constructor tags used by typed/narrowing patterns (`p : K`). -/
inductive DataTag : Type where
  | unitTag    : DataTag
  | boolTag    : DataTag
  | natTag     : DataTag
  | pairTag    : DataTag
  | linPairTag : DataTag
  | inlTag     : DataTag
  | inrTag     : DataTag
  | boxTag     : DataTag
  deriving DecidableEq, Repr

/-- Intrinsically-scoped types of `Capybara^pat`. -/
inductive Ty : TySort → Sig → Type where
  -- Shape types
  | top      : Ty .shape s
  | tvar     : BVar s .tvar → Ty .shape s
  | unit     : Ty .shape s
  | bool     : Ty .shape s
  | nat      : Ty .shape s
  | cell     : Ty .shape s
  | reader   : Ty .shape s
  | box      : Ty .capt s → Ty .shape s
  | prod     : Ty .capt s → Ty .capt s → Ty .shape s
  | linProd  : Ty .capt (s,C) → Ty .capt (s,C) → Ty .shape s
  | sum      : Ty .capt s → Ty .capt s → Ty .shape s
  | tagged   : DataTag → Ty .shape s → Ty .shape s
  | arrow    : Ty .capt s → Ty .exi (s,x) → Ty .shape s
  | consumer : Ty .capt (s,C) → Ty .exi s → Ty .shape s
  | poly     : Ty .shape s → Ty .exi (s,X) → Ty .shape s
  | cpoly    : ParamAuth → CaptureBound s → Ty .exi (s,C) → Ty .shape s
  -- Capturing types (`S ^ C`)
  | capt     : CaptureSet s → Ty .shape s → Ty .capt s
  -- Existential result types (`T` or `∃c. T`)
  | typ      : Ty .capt s → Ty .exi s
  | exi      : Ty .capt (s,C) → Ty .exi s
  deriving DecidableEq, Repr

namespace Ty

/-- Pure shape `S ^ ∅` as a capturing type. -/
abbrev pure (S : Ty .shape s) : Ty .capt s := .capt {} S

/-- Outer capture set `cs(T)` of a capturing type. -/
def captureSet : Ty .capt s → CaptureSet s
  | .capt C _ => C

/-- Underlying shape of a capturing type. -/
def shapeOf : Ty .capt s → Ty .shape s
  | .capt _ S => S

/-- Replace the outer capture set of a capturing type (`T.refineCaptureSet C'`). -/
def refineCaptureSet : Ty .capt s → CaptureSet s → Ty .capt s
  | .capt _ S, C' => .capt C' S

/-- True for shapes whose runtime values carry no unboxed ambient authority at rest. -/
def isPureShape : Ty .shape s → Bool
  | .unit | .bool | .nat | .box _ => true
  | _ => false

/-- Rename all bound variables inside a type. -/
def rename : Ty sort s₁ → Rename s₁ s₂ → Ty sort s₂
  | .top, _ => .top
  | .tvar X, f => .tvar (f.var X)
  | .unit, _ => .unit
  | .bool, _ => .bool
  | .nat, _ => .nat
  | .cell, _ => .cell
  | .reader, _ => .reader
  | .box T, f => .box (T.rename f)
  | .prod T₁ T₂, f => .prod (T₁.rename f) (T₂.rename f)
  | .linProd T₁ T₂, f => .linProd (T₁.rename f.lift) (T₂.rename f.lift)
  | .sum T₁ T₂, f => .sum (T₁.rename f) (T₂.rename f)
  | .tagged κ S, f => .tagged κ (S.rename f)
  | .arrow T₁ E₂, f => .arrow (T₁.rename f) (E₂.rename f.lift)
  | .consumer T₁ E₂, f => .consumer (T₁.rename f.lift) (E₂.rename f)
  | .poly S₁ E₂, f => .poly (S₁.rename f) (E₂.rename f.lift)
  | .cpoly a B E₂, f => .cpoly a (B.rename f) (E₂.rename f.lift)
  | .capt C S, f => .capt (C.rename f) (S.rename f)
  | .typ T, f => .typ (T.rename f)
  | .exi T, f => .exi (T.rename f.lift)

@[simp] theorem captureSet_rename (T : Ty .capt s₁) (f : Rename s₁ s₂) :
    (T.rename f).captureSet = T.captureSet.rename f := by
  cases T; rfl

@[simp] theorem refineCaptureSet_rename (T : Ty .capt s₁) (C : CaptureSet s₁) (f : Rename s₁ s₂) :
    (T.refineCaptureSet C).rename f = (T.rename f).refineCaptureSet (C.rename f) := by
  cases T; rfl

@[simp] theorem rename_id (T : Ty sort s) : T.rename Rename.id = T := by
  induction T with
  | top | tvar _ | unit | bool | nat | cell | reader => rfl
  | box _ ih => simp [rename, ih]
  | prod _ _ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | linProd _ _ ih₁ ih₂ => simp [rename, Rename.lift_id, ih₁, ih₂]
  | sum _ _ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | tagged _ _ ih => simp [rename, ih]
  | arrow _ _ ih₁ ih₂ => simp [rename, Rename.lift_id, ih₁, ih₂]
  | consumer _ _ ih₁ ih₂ => simp [rename, Rename.lift_id, ih₁, ih₂]
  | poly _ _ ih₁ ih₂ => simp [rename, Rename.lift_id, ih₁, ih₂]
  | cpoly _ _ _ ih => simp [rename, Rename.lift_id, ih]
  | capt _ _ ih => simp [rename, ih]
  | typ _ ih => simp [rename, ih]
  | exi _ ih => simp [rename, Rename.lift_id, ih]

theorem rename_comp (T : Ty sort s₁) (f : Rename s₁ s₂) (g : Rename s₂ s₃) :
    (T.rename f).rename g = T.rename (f.comp g) := by
  induction T generalizing s₂ s₃ with
  | top | tvar _ | unit | bool | nat | cell | reader => rfl
  | box _ ih => simp [rename, ih]
  | prod _ _ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | linProd _ _ ih₁ ih₂ => simp [rename, Rename.lift_comp, ih₁, ih₂]
  | sum _ _ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | tagged _ _ ih => simp [rename, ih]
  | arrow _ _ ih₁ ih₂ => simp [rename, Rename.lift_comp, ih₁, ih₂]
  | consumer _ _ ih₁ ih₂ => simp [rename, Rename.lift_comp, ih₁, ih₂]
  | poly _ _ ih₁ ih₂ => simp [rename, Rename.lift_comp, ih₁, ih₂]
  | cpoly _ _ _ ih => simp [rename, CaptureBound.rename_comp, Rename.lift_comp, ih]
  | capt _ _ ih => simp [rename, CaptureSet.rename_comp, ih]
  | typ _ ih => simp [rename, ih]
  | exi _ ih => simp [rename, Rename.lift_comp, ih]

theorem weaken_rename_comm (T : Ty sort s₁) (f : Rename s₁ s₂) {k : Kind} :
    (T.rename (@Rename.succ s₁ k)).rename (f.lift (k := k)) =
      (T.rename f).rename (@Rename.succ s₂ k) := by
  rw [rename_comp, Rename.succ_lift_comm, ← rename_comp]

end Ty

end Patterns
