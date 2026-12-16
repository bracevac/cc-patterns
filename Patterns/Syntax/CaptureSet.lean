import Patterns.Debruijn

/-!
# Capture Sets, Access Modes, and Capture Bounds

Mutability modes (`.ro` read-only vs `.epsilon` read-write) and computation access
modes (`.M m` vs `.drop` consumption), together with intrinsically-scoped capture
sets and capture bounds.
-/

namespace Patterns

/-- Mutability qualifier on a capability reference. -/
inductive Mutability : Type where
  | ro      : Mutability
  | epsilon : Mutability
  deriving DecidableEq, Repr

namespace Mutability

inductive Le : Mutability → Mutability → Prop where
  | refl   : Le m m
  | ro_eps : Le .ro .epsilon

instance : LE Mutability := ⟨Mutability.Le⟩

theorem Le.trans {m₁ m₂ m₃ : Mutability} (h₁ : m₁ ≤ m₂) (h₂ : m₂ ≤ m₃) : m₁ ≤ m₃ := by
  cases h₁ with
  | refl => exact h₂
  | ro_eps => cases h₂; exact .ro_eps

theorem Le.ro_le {m : Mutability} : .ro ≤ m := by
  cases m with
  | ro => exact .refl
  | epsilon => exact .ro_eps

end Mutability

/-- Access mode in a capture or use set: read/write access (`.M m`) or consumption (`.drop`). -/
inductive Access : Type where
  | M    : Mutability → Access
  | drop : Access
  deriving DecidableEq, Repr

namespace Access

/-- Project an access mode to its read-only image (preserving `.drop`). -/
def applyRO : Access → Access
  | .M _ => .M .ro
  | .drop => .drop

/-- Compose an outer access modifier onto an existing access mode.
    Read-only `.ro` references carry no write/drop capability and remain `.ro` under `.drop`. -/
def compose : Access → Access → Access
  | .M .epsilon, b           => b
  | .M .ro,      .M _        => .M .ro
  | .M .ro,      .drop       => .drop
  | .drop,       .M .ro      => .M .ro
  | .drop,       .M .epsilon => .drop
  | .drop,       .drop       => .drop

@[simp] theorem compose_eps_left (a : Access) : Access.compose (.M .epsilon) a = a := by
  cases a <;> rfl

@[simp] theorem compose_eps_right (a : Access) : Access.compose a (.M .epsilon) = a := by
  cases a with
  | M m => cases m <;> rfl
  | drop => rfl

@[simp] theorem compose_ro_left (a : Access) : Access.compose (.M .ro) a = a.applyRO := by
  cases a <;> rfl

@[simp] theorem compose_assoc (a₁ a₂ a₃ : Access) :
    Access.compose a₁ (Access.compose a₂ a₃) = Access.compose (Access.compose a₁ a₂) a₃ := by
  cases a₁ with
  | drop =>
    cases a₂ with
    | drop => cases a₃ with | drop => rfl | M m₃ => cases m₃ <;> rfl
    | M m₂ => cases m₂ <;> (cases a₃ with | drop => rfl | M m₃ => cases m₃ <;> rfl)
  | M m₁ =>
    cases m₁ <;> (cases a₂ with
      | drop => cases a₃ with | drop => rfl | M m₃ => cases m₃ <;> rfl
      | M m₂ => cases m₂ <;> (cases a₃ with | drop => rfl | M m₃ => cases m₃ <;> rfl))

@[simp] theorem applyRO_idempotent (a : Access) : a.applyRO.applyRO = a.applyRO := by
  cases a <;> rfl

inductive Le : Access → Access → Prop where
  | M    : m₁ ≤ m₂ → Le (.M m₁) (.M m₂)
  | drop : Le a .drop

instance : LE Access := ⟨Access.Le⟩

theorem Le.refl {a : Access} : a ≤ a := by
  cases a with
  | M _ => exact .M .refl
  | drop => exact .drop

theorem Le.trans {a₁ a₂ a₃ : Access} (h₁ : a₁ ≤ a₂) (h₂ : a₂ ≤ a₃) : a₁ ≤ a₃ := by
  cases h₁ with
  | M hm₁ =>
    cases h₂ with
    | M hm₂ => exact .M (Mutability.Le.trans hm₁ hm₂)
    | drop => exact .drop
  | drop => cases h₂; exact .drop

theorem applyRO_le (a : Access) : a.applyRO ≤ a := by
  cases a with
  | M _ => exact .M Mutability.Le.ro_le
  | drop => exact .drop

theorem compose_mono_left {a₁ a₂ : Access} (h : a₁ ≤ a₂) (b : Access) :
    Access.compose a₁ b ≤ Access.compose a₂ b := by
  cases h with
  | M hm =>
    cases hm with
    | refl => exact Le.refl
    | ro_eps =>
      cases b with
      | M m => exact .M Mutability.Le.ro_le
      | drop => exact .drop
  | drop =>
    cases a₁ with
    | drop => cases b with | drop => exact .drop | M m => cases m <;> exact Le.refl
    | M m₁ =>
      cases m₁ <;> (cases b with
        | drop => exact .drop
        | M m => cases m with
          | ro => exact .M .refl
          | epsilon => exact .drop)

theorem compose_mono_right (a : Access) {b₁ b₂ : Access} (h : b₁ ≤ b₂) :
    Access.compose a b₁ ≤ Access.compose a b₂ := by
  cases a with
  | drop =>
    cases h with
    | M hm =>
      cases hm with
      | refl => exact Le.refl
      | ro_eps => exact .drop
    | drop => exact .drop
  | M m =>
    cases m with
    | ro =>
      cases h with
      | M _ => exact .M .refl
      | drop => exact .drop
    | epsilon =>
      simp only [compose_eps_left]
      exact h

end Access

/-- Intrinsically-scoped capture/use set over scope `s`. -/
inductive CaptureSet : Sig → Type where
  | empty : CaptureSet s
  | union : CaptureSet s → CaptureSet s → CaptureSet s
  | var   : Access → BVar s .var → CaptureSet s
  | cvar  : Access → BVar s .cvar → CaptureSet s
  deriving DecidableEq, Repr

namespace CaptureSet

instance : EmptyCollection (CaptureSet s) := ⟨.empty⟩
instance : Union (CaptureSet s) := ⟨.union⟩

/-- Read-write singleton term capture `{x}`. -/
abbrev singletonVar (x : BVar s .var) : CaptureSet s := .var (.M .epsilon) x

/-- Read-only singleton term capture `{x.ro}`. -/
abbrev roVar (x : BVar s .var) : CaptureSet s := .var (.M .ro) x

/-- Consume/drop singleton term capture `{x.drop}`. -/
abbrev dropVar (x : BVar s .var) : CaptureSet s := .var .drop x

/-- Read-write singleton capture variable `{c}`. -/
abbrev singletonCVar (c : BVar s .cvar) : CaptureSet s := .cvar (.M .epsilon) c

/-- Consume/drop singleton capture variable `{c.drop}`. -/
abbrev dropCVar (c : BVar s .cvar) : CaptureSet s := .cvar .drop c

/-- Apply an access modifier across a capture set. -/
def applyAccess (a : Access) : CaptureSet s → CaptureSet s
  | .empty => .empty
  | .union C₁ C₂ => .union (C₁.applyAccess a) (C₂.applyAccess a)
  | .var b x => .var (Access.compose a b) x
  | .cvar b c => .cvar (Access.compose a b) c

/-- Read-only projection `C.ro`. -/
abbrev applyRO (C : CaptureSet s) : CaptureSet s := C.applyAccess (.M .ro)

/-- Consume projection `C.drop`. -/
abbrev applyDrop (C : CaptureSet s) : CaptureSet s := C.applyAccess .drop

@[simp] theorem applyAccess_eps (C : CaptureSet s) : C.applyAccess (.M .epsilon) = C := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [applyAccess, ih₁, ih₂]
  | var _ _ => simp [applyAccess]
  | cvar _ _ => simp [applyAccess]

@[simp] theorem applyAccess_comp (a₁ a₂ : Access) (C : CaptureSet s) :
    (C.applyAccess a₂).applyAccess a₁ = C.applyAccess (Access.compose a₁ a₂) := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [applyAccess, ih₁, ih₂]
  | var _ _ => simp [applyAccess]
  | cvar _ _ => simp [applyAccess]

/-- Syntactic elementwise inclusion on capture sets. -/
inductive Mem : CaptureSet s → CaptureSet s → Prop where
  | var_here  : Mem (.var a x) (.var a x)
  | cvar_here : Mem (.cvar a c) (.cvar a c)
  | union_l   : Mem e C₁ → Mem e (.union C₁ C₂)
  | union_r   : Mem e C₂ → Mem e (.union C₁ C₂)

inductive Subset : CaptureSet s → CaptureSet s → Prop where
  | empty : Subset .empty C
  | union : Subset C₁ C → Subset C₂ C → Subset (.union C₁ C₂) C
  | mem_var  : Mem (.var a x) C → Subset (.var a x) C
  | mem_cvar : Mem (.cvar a c) C → Subset (.cvar a c) C
  | refl  : Subset C C
  | union_l : Subset C₁ (.union C₁ C₂)
  | union_r : Subset C₂ (.union C₁ C₂)

/-- True iff `C` contains no `.drop` entries (pure access-only capture set). -/
def isAccessOnly : CaptureSet s → Bool
  | .empty => true
  | .union C₁ C₂ => C₁.isAccessOnly && C₂.isAccessOnly
  | .var (.M _) _ => true
  | .var .drop _ => false
  | .cvar (.M _) _ => true
  | .cvar .drop _ => false

/-- Strip `.drop` entries down to read-only `.ro` inspection (used for structural rollback). -/
def stripDropToRO : CaptureSet s → CaptureSet s
  | .empty => .empty
  | .union C₁ C₂ => .union C₁.stripDropToRO C₂.stripDropToRO
  | .var _ x => .var (.M .ro) x
  | .cvar _ c => .cvar (.M .ro) c

theorem stripDropToRO_accessOnly (C : CaptureSet s) : C.stripDropToRO.isAccessOnly = true := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [stripDropToRO, isAccessOnly, ih₁, ih₂]
  | var _ _ => rfl
  | cvar _ _ => rfl

/-- Rename bound variables in a capture set. -/
def rename : CaptureSet s₁ → Rename s₁ s₂ → CaptureSet s₂
  | .empty, _ => .empty
  | .union C₁ C₂, f => .union (C₁.rename f) (C₂.rename f)
  | .var a x, f => .var a (f.var x)
  | .cvar a c, f => .cvar a (f.var c)

@[simp] theorem rename_id (C : CaptureSet s) : C.rename Rename.id = C := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | var _ _ => rfl
  | cvar _ _ => rfl

theorem rename_comp (C : CaptureSet s₁) (f : Rename s₁ s₂) (g : Rename s₂ s₃) :
    (C.rename f).rename g = C.rename (f.comp g) := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | var _ _ => rfl
  | cvar _ _ => rfl

@[simp] theorem applyAccess_rename (a : Access) (C : CaptureSet s₁) (f : Rename s₁ s₂) :
    (C.applyAccess a).rename f = (C.rename f).applyAccess a := by
  induction C with
  | empty => rfl
  | union _ _ ih₁ ih₂ => simp [applyAccess, rename, ih₁, ih₂]
  | var _ _ => rfl
  | cvar _ _ => rfl

end CaptureSet

/-- Upper bound on a quantified capture variable. -/
inductive CaptureBound : Sig → Type where
  | unbound : CaptureBound s
  | bound   : CaptureSet s → CaptureBound s
  deriving DecidableEq, Repr

namespace CaptureBound

def rename : CaptureBound s₁ → Rename s₁ s₂ → CaptureBound s₂
  | .unbound, _ => .unbound
  | .bound C, f => .bound (C.rename f)

@[simp] theorem rename_id (B : CaptureBound s) : B.rename Rename.id = B := by
  cases B with
  | unbound => rfl
  | bound C => simp [rename]

theorem rename_comp (B : CaptureBound s₁) (f : Rename s₁ s₂) (g : Rename s₂ s₃) :
    (B.rename f).rename g = B.rename (f.comp g) := by
  cases B with
  | unbound => rfl
  | bound C => simp [rename, CaptureSet.rename_comp]

end CaptureBound

end Patterns
