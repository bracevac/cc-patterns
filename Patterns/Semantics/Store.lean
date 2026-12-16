import Patterns.Syntax.Exp

/-!
# Mutable Store and Execution Traces

Concrete mutable store mapping heap addresses `Loc := Nat` to integer cells
that are either `.live n` or `.dead` (after `.drop`), together with execution
traces recording `.alloc`, `.read`, `.write`, and `.drop` events.
-/

namespace Patterns

abbrev Loc : Type := Nat

/-- State of an allocated mutable cell on the heap. -/
inductive CellEntry : Type where
  | live : Nat → CellEntry
  | dead : CellEntry
  deriving DecidableEq, Repr

/-- Concrete heap store with monotonically growing address space `0 .. size - 1`. -/
structure Store where
  cells : List CellEntry
  deriving DecidableEq, Repr

namespace Store

/-- Empty initial store. -/
def empty : Store := ⟨[]⟩

/-- Number of allocated locations. -/
def size (σ : Store) : Nat := σ.cells.length

/-- Look up heap location `l`. -/
def lookup (σ : Store) (l : Loc) : Option CellEntry := σ.cells[l]?

/-- Allocate a fresh live cell initialized to `n`. -/
def alloc (σ : Store) (n : Nat) : Loc × Store :=
  (σ.cells.length, ⟨σ.cells ++ [.live n]⟩)

/-- Read a live cell; returns `none` if `l` is out of bounds or `.dead`. -/
def read (σ : Store) (l : Loc) : Option Nat :=
  match σ.lookup l with
  | some (.live n) => some n
  | _ => none

/-- Mutate a live cell in place; returns `none` if `l` is out of bounds or `.dead`. -/
def write (σ : Store) (l : Loc) (n : Nat) : Option Store :=
  match σ.lookup l with
  | some (.live _) => some ⟨σ.cells.set l (.live n)⟩
  | _ => none

/-- Deallocate/consume a live cell (marking it `.dead`); returns `none` if already `.dead` or invalid. -/
def drop (σ : Store) (l : Loc) : Option Store :=
  match σ.lookup l with
  | some (.live _) => some ⟨σ.cells.set l .dead⟩
  | _ => none

theorem size_alloc (σ : Store) (n : Nat) : (σ.alloc n).2.size = σ.size + 1 := by
  simp [alloc, size]

theorem fst_alloc (σ : Store) (n : Nat) : (σ.alloc n).1 = σ.size := rfl

theorem lookup_lt_size {σ : Store} {l : Loc} {e : CellEntry}
    (h : σ.lookup l = some e) : l < σ.size := by
  simp only [lookup, size] at h ⊢
  exact (List.getElem?_eq_some_iff.mp h).1

theorem lookup_none_of_ge {σ : Store} {l : Loc} (h : σ.size ≤ l) :
    σ.lookup l = none := by
  simp only [lookup, size] at h ⊢
  exact List.getElem?_eq_none h

theorem lookup_alloc_self (σ : Store) (n : Nat) :
    (σ.alloc n).2.lookup σ.size = some (.live n) := by
  simp [alloc, lookup, size]

theorem lookup_alloc_old {σ : Store} {l : Loc} (hl : l < σ.size) (n : Nat) :
    (σ.alloc n).2.lookup l = σ.lookup l := by
  simp only [alloc, lookup, size] at hl ⊢
  rw [List.getElem?_append_left hl]

theorem write_eq_some_iff {σ σ' : Store} {l : Loc} {n : Nat} :
    σ.write l n = some σ' ↔ (∃ m, σ.lookup l = some (.live m)) ∧ σ' = ⟨σ.cells.set l (.live n)⟩ := by
  unfold write
  cases h : σ.lookup l with
  | none => simp
  | some entry =>
    cases entry with
    | dead => simp
    | live m => simp [eq_comm]

theorem drop_eq_some_iff {σ σ' : Store} {l : Loc} :
    σ.drop l = some σ' ↔ (∃ m, σ.lookup l = some (.live m)) ∧ σ' = ⟨σ.cells.set l .dead⟩ := by
  unfold drop
  cases h : σ.lookup l with
  | none => simp
  | some entry =>
    cases entry with
    | dead => simp
    | live m => simp [eq_comm]

theorem size_of_write {σ σ' : Store} {l : Loc} {n : Nat} (h : σ.write l n = some σ') :
    σ'.size = σ.size := by
  obtain ⟨_, rfl⟩ := write_eq_some_iff.mp h
  simp [size]

theorem size_of_drop {σ σ' : Store} {l : Loc} (h : σ.drop l = some σ') :
    σ'.size = σ.size := by
  obtain ⟨_, rfl⟩ := drop_eq_some_iff.mp h
  simp [size]

theorem lookup_of_write_self {σ σ' : Store} {l : Loc} {n : Nat} (h : σ.write l n = some σ') :
    σ'.lookup l = some (.live n) := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := write_eq_some_iff.mp h
  have hlt : l < σ.cells.length := lookup_lt_size hm
  simp [lookup, hlt]

theorem lookup_of_write_ne {σ σ' : Store} {l l' : Loc} {n : Nat}
    (h : σ.write l n = some σ') (hne : l ≠ l') :
    σ'.lookup l' = σ.lookup l' := by
  obtain ⟨_, rfl⟩ := write_eq_some_iff.mp h
  simp [lookup, List.getElem?_set_ne hne]

theorem lookup_of_drop_self {σ σ' : Store} {l : Loc} (h : σ.drop l = some σ') :
    σ'.lookup l = some .dead := by
  obtain ⟨⟨m, hm⟩, rfl⟩ := drop_eq_some_iff.mp h
  have hlt : l < σ.cells.length := lookup_lt_size hm
  simp [lookup, hlt]

theorem lookup_of_drop_ne {σ σ' : Store} {l l' : Loc}
    (h : σ.drop l = some σ') (hne : l ≠ l') :
    σ'.lookup l' = σ.lookup l' := by
  obtain ⟨_, rfl⟩ := drop_eq_some_iff.mp h
  simp [lookup, List.getElem?_set_ne hne]

end Store

/-- Observable heap event emitted during evaluation. -/
inductive Event : Type where
  | alloc : Loc → Event
  | read  : Loc → Event
  | write : Loc → Event
  | drop  : Loc → Event
  deriving DecidableEq, Repr

abbrev Trace : Type := List Event

namespace Trace

/-- True if `e` touches pre-existing location `l < bound` with a read, write, or drop. -/
def touchesBefore (bound : Nat) (τ : Trace) : Prop :=
  ∀ ev ∈ τ, match ev with
    | .alloc _ => True
    | .read l | .write l | .drop l => l < bound → True

/-- External reads/writes/drops on locations `< base` (excluding cells freshly allocated at `≥ base`). -/
def extReads (base : Nat) (τ : Trace) (l : Loc) : Prop :=
  l < base ∧ (.read l ∈ τ ∨ .write l ∈ τ ∨ .drop l ∈ τ)

def extWrites (base : Nat) (τ : Trace) (l : Loc) : Prop :=
  l < base ∧ .write l ∈ τ

def extDrops (base : Nat) (τ : Trace) (l : Loc) : Prop :=
  l < base ∧ .drop l ∈ τ

end Trace

end Patterns
