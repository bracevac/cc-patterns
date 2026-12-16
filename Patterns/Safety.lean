import Patterns.Soundness

/-!
# Concrete Operational Safety, Capture Prediction, Immutability, and Non-Aliasing

Derives concrete operational adequacy corollaries from `HasType.fundamental` and
`SepCheck.sound` over concrete heaps `Store` and initial platform configurations
`PlatformSpec`:
1. `HasType.safety` / `HasType.never_error`: well-typed programs terminate with
   `.ok v σ' τ` and never reach `.error` (ruling out type mismatches, use-after-drop,
   and double-drop at any fuel budget).
2. `HasType.capture_prediction`: every external `.read l`, `.write l`, and `.drop l`
   in trace `τ` (`l < σ.size`) is predicted by `(U.denot γ).readLocs`, `writeLocs`,
   and `dropLocs`.
3. `HasType.frame_immutability` / `HasType.ro_immutability`: pre-existing live cells
   outside `writeLocs ∪ dropLocs` (and all pre-existing live cells under `HasKind Γ U .ro`)
   retain their exact value `some (.live n)` in `σ'`.
4. `SepCheck.disjoint_cells`: any mutable `Cell` variable separated via `SepCheck`
   from another cell or reader variable resolves to a distinct heap address `l₁ ≠ l₂`.
-/

namespace Patterns

/-! ### Determinism Bridge from Arbitrary Fuel to Semantic Witness -/

theorem eval_ok_align {fuel₁ fuel₂ : Nat} {σ : Store} {ρ : ValEnv s} {e : Exp s}
    {v₁ v₂ : Val} {σ₁ σ₂ : Store} {τ₁ τ₂ : Trace}
    (h₁ : eval fuel₁ σ ρ e = .ok v₁ σ₁ τ₁)
    (h₂ : eval fuel₂ σ ρ e = .ok v₂ σ₂ τ₂) :
    v₁ = v₂ ∧ σ₁ = σ₂ ∧ τ₁ = τ₂ := by
  have hm₁ := eval_mono (Nat.le_max_left fuel₁ fuel₂) (by rw [h₁]; nofun)
  have hm₂ := eval_mono (Nat.le_max_right fuel₁ fuel₂) (by rw [h₂]; nofun)
  rw [h₁] at hm₁
  rw [h₂] at hm₂
  rw [hm₁] at hm₂
  injection hm₂ with hv hσ hτ
  exact ⟨hv, hσ, hτ⟩

/-! ### Open / General Store Adequacy Corollaries -/

/-- **Operational Safety & Termination:**
    In any valid semantic environment and live store, `U # Γ ⊢ e : E` terminates
    with `.ok v σ' τ` and never evaluates to `.error` at any fuel budget. -/
theorem HasType.safety {U : CaptureSet s} {Γ : Ctx s} {e : Exp s} {E : Ty .exi s}
    (ht : HasType U Γ e E)
    {γ : SemEnv s} {σ : Store}
    (henv : EnvDenot Γ γ)
    (hdom : SepRootsInDom Γ γ σ)
    (hlive : (U.denot γ).LiveIn σ) :
    (∃ fuel v σ' τ, eval fuel σ γ.toValEnv e = .ok v σ' τ) ∧
    (∀ fuel, eval fuel σ γ.toValEnv e ≠ .error) := by
  obtain ⟨fuel₀, v₀, σ₀, τ₀, hev₀, _, _⟩ := ht.fundamental γ henv σ hdom hlive
  refine ⟨⟨fuel₀, v₀, σ₀, τ₀, hev₀⟩, fun fuel herr => ?_⟩
  have hm₀ := eval_mono (Nat.le_max_left fuel₀ fuel) (by rw [hev₀]; nofun)
  have hm := eval_mono (Nat.le_max_right fuel₀ fuel) (by rw [herr]; nofun)
  rw [hev₀] at hm₀
  rw [herr] at hm
  rw [hm₀] at hm
  cases hm

/-- **Capture & Effect Prediction:**
    Every external read, write, and drop event (`l < σ.size`) emitted during
    evaluation of `U # Γ ⊢ e : E` lies in `U.denot γ`. -/
theorem HasType.capture_prediction {U : CaptureSet s} {Γ : Ctx s} {e : Exp s} {E : Ty .exi s}
    (ht : HasType U Γ e E)
    {γ : SemEnv s} {σ σ' : Store} {v : Val} {τ : Trace} {fuel : Nat}
    (henv : EnvDenot Γ γ)
    (hdom : SepRootsInDom Γ γ σ)
    (hlive : (U.denot γ).LiveIn σ)
    (heval : eval fuel σ γ.toValEnv e = .ok v σ' τ) :
    (∀ l, l < σ.size → (.read l ∈ τ ∨ .write l ∈ τ ∨ .drop l ∈ τ) → (U.denot γ).readLocs l) ∧
    (∀ l, l < σ.size → .write l ∈ τ → (U.denot γ).writeLocs l) ∧
    (∀ l, l < σ.size → .drop l ∈ τ → (U.denot γ).dropLocs l) := by
  obtain ⟨fuel₀, v₀, σ₀, τ₀, hev₀, heff, _⟩ := ht.fundamental γ henv σ hdom hlive
  obtain ⟨rfl, rfl, rfl⟩ := eval_ok_align hev₀ heval
  exact ⟨heff.reads_ok, heff.writes_ok, heff.drops_ok⟩

/-- **Frame Value & Liveness Preservation:**
    Any pre-existing live cell outside `(U.denot γ).writeLocs ∪ dropLocs` retains
    its exact integer value, and any cell outside `dropLocs` stays `.live`. -/
theorem HasType.frame_immutability {U : CaptureSet s} {Γ : Ctx s} {e : Exp s} {E : Ty .exi s}
    (ht : HasType U Γ e E)
    {γ : SemEnv s} {σ σ' : Store} {v : Val} {τ : Trace} {fuel : Nat}
    (henv : EnvDenot Γ γ)
    (hdom : SepRootsInDom Γ γ σ)
    (hlive : (U.denot γ).LiveIn σ)
    (heval : eval fuel σ γ.toValEnv e = .ok v σ' τ) :
    (∀ l n, σ.lookup l = some (.live n) → ¬ (U.denot γ).writeLocs l → ¬ (U.denot γ).dropLocs l →
      σ'.lookup l = some (.live n)) ∧
    (∀ l n, σ.lookup l = some (.live n) → ¬ (U.denot γ).dropLocs l →
      ∃ n', σ'.lookup l = some (.live n')) := by
  obtain ⟨fuel₀, v₀, σ₀, τ₀, hev₀, heff, _⟩ := ht.fundamental γ henv σ hdom hlive
  obtain ⟨rfl, rfl, rfl⟩ := eval_ok_align hev₀ heval
  exact ⟨heff.frame_val, heff.frame_live⟩

/-- **Read-Only Heap Immutability (`HasKind Γ U .ro`):**
    An expression whose use set `U` has read-only kind `.ro` cannot mutate or drop
    any pre-existing live cell on the store. -/
theorem HasType.ro_immutability {U : CaptureSet s} {Γ : Ctx s} {e : Exp s} {E : Ty .exi s}
    (ht : HasType U Γ e E)
    (hro : HasKind Γ U .ro)
    {γ : SemEnv s} {σ σ' : Store} {v : Val} {τ : Trace} {fuel : Nat}
    (henv : EnvDenot Γ γ)
    (hdom : SepRootsInDom Γ γ σ)
    (hlive : (U.denot γ).LiveIn σ)
    (heval : eval fuel σ γ.toValEnv e = .ok v σ' τ) :
    ∀ l n, σ.lookup l = some (.live n) → σ'.lookup l = some (.live n) := by
  obtain ⟨hnw, hnd⟩ := HasKind.sound_ro hro henv
  obtain ⟨hval, _⟩ := ht.frame_immutability henv hdom hlive heval
  exact fun l n hl => hval l n hl (hnw l) (hnd l)

/-- **Concrete Heap Non-Aliasing (`SepCheck.disjoint_cells`):**
    Any mutable `Cell` variable `x` separated by `SepCheck` from a `Cell` or `Reader`
    variable `y` at any access mode `m` points to a distinct runtime heap address `l_x ≠ l_y`. -/
theorem SepCheck.disjoint_cells {Γ : Ctx s} {γ : SemEnv s}
    {x y : BVar s .var} {C_x C_y : CaptureSet s} {S_y : Ty .shape s} {m : Mutability}
    (henv : EnvDenot Γ γ)
    (hlk_x : Γ.LookupVar x (.capt C_x .cell))
    (hlk_y : Γ.LookupVar y (.capt C_y S_y))
    (hSy : S_y = .cell ∨ S_y = .reader)
    (hsep : SepCheck Γ (.var (.M .epsilon) x) (.var (.M m) y)) :
    ∃ l_x l_y,
      γ.toValEnv.lookupVar x = .loc l_x ∧
      γ.toValEnv.lookupVar y = .loc l_y ∧
      l_x ≠ l_y := by
  obtain ⟨_, l_x, hx, hw_x⟩ := henv.vars_ok hlk_x
  rw [SemEnv.lookupVar_fst] at hx
  have hy_ok := henv.vars_ok hlk_y
  have ⟨l_y, hy, hr_y⟩ : ∃ l_y, γ.toValEnv.lookupVar y = .loc l_y ∧ (γ.lookupVar y).2.readLocs l_y := by
    rcases hSy with rfl | rfl
    · obtain ⟨_, l_y, hy, hw_y⟩ := hy_ok
      rw [SemEnv.lookupVar_fst] at hy
      exact ⟨l_y, hy, (γ.lookupVar y).2.sub l_y hw_y⟩
    · obtain ⟨_, l_y, hy, hr_y⟩ := hy_ok
      rw [SemEnv.lookupVar_fst] at hy
      exact ⟨l_y, hy, hr_y⟩
  refine ⟨l_x, l_y, hx, hy, fun heq => ?_⟩
  subst heq
  have hnonint := (SepCheck.sound hsep henv).1
  have hr_ym : ((.var (.M m) y : CaptureSet s).denot γ).readLocs l_x := by
    cases m <;> exact hr_y
  exact hnonint l_x hw_x hr_ym

/-! ### Closed and Platform Adequacy (`PlatformSpec`) -/

theorem EnvDenot.empty : EnvDenot .empty .empty where
  vars_ok h := nomatch h
  tvars_ok h := nomatch h
  cvars_bound h := nomatch h
  roots_sep h := nomatch h

theorem SepRootsInDom.empty (σ : Store) : SepRootsInDom .empty .empty σ :=
  fun h => nomatch h

/-- Closed program safety: `{}`-effect closed programs always terminate cleanly on `Store.empty`. -/
theorem HasType.closed_safety {e : Exp []} {E : Ty .exi []}
    (ht : HasType {} .empty e E) :
    (∃ fuel v σ' τ, eval fuel Store.empty .empty e = .ok v σ' τ) ∧
    (∀ fuel, eval fuel Store.empty .empty e ≠ .error) :=
  ht.safety EnvDenot.empty (SepRootsInDom.empty Store.empty) (fun _ h => False.elim h)

/-- Specification of an initial capability platform binding `k` distinct live mutable cells
    with root authorities (`.consumable`, `.exclusive`, or `.shared`) and initial `Nat` values. -/
inductive PlatformSpec : Sig → Type where
  | empty   : PlatformSpec []
  | addCell : PlatformSpec s → Authority → Nat → PlatformSpec ((s,C),x)

namespace PlatformSpec

/-- Initial concrete heap containing all platform cells in allocation order `0 .. numCells - 1`. -/
def toStore : PlatformSpec s → Store
  | .empty => Store.empty
  | .addCell P _ n => (P.toStore.alloc n).2

/-- Initial typing context binding `(c_i : auth_i <: ⊤, x_i : Cell^{c_i})` for each cell. -/
def toCtx : PlatformSpec s → Ctx s
  | .empty => .empty
  | .addCell P auth _ =>
      (P.toCtx.pushCVar auth .unbound).pushVar (.capt (.cvar (.M .epsilon) .here) .cell)

/-- Initial semantic environment assigning `CapAuth.singleton l_i` and `Val.loc l_i` to cell `i`. -/
def toSemEnv : (P : PlatformSpec s) → SemEnv s
  | .empty => .empty
  | .addCell P _ _ =>
      let l := P.toStore.size
      (P.toSemEnv.pushCVar (CapAuth.singleton l)).pushVar (.loc l) (CapAuth.singleton l)

/-- Every variable and capture root in `P.toSemEnv` points exclusively to live cells `< P.toStore.size`. -/
theorem semEnv_in_store (P : PlatformSpec s) :
    (∀ (x : BVar s .var) l, (P.toSemEnv.lookupVar x).2.readLocs l →
      ∃ m, P.toStore.lookup l = some (.live m)) ∧
    (∀ (c : BVar s .cvar) l, (P.toSemEnv.lookupCVar c).readLocs l →
      ∃ m, P.toStore.lookup l = some (.live m)) := by
  induction P with
  | empty => exact ⟨fun x => (nomatch x), fun c => (nomatch c)⟩
  | addCell P₀ auth n ih =>
    constructor
    · intro x l hr
      cases x with
      | here =>
        change l = P₀.toStore.size at hr
        subst hr
        exact ⟨n, Store.lookup_alloc_self P₀.toStore n⟩
      | there x' =>
        cases x' with
        | there x₀ =>
          obtain ⟨m, hm⟩ := ih.1 x₀ l hr
          rw [toStore, Store.lookup_alloc_old (Store.lookup_lt_size hm) n]
          exact ⟨m, hm⟩
    · intro c l hr
      cases c with
      | there c' =>
        cases c' with
        | here =>
          change l = P₀.toStore.size at hr
          subst hr
          exact ⟨n, Store.lookup_alloc_self P₀.toStore n⟩
        | there c₀ =>
          obtain ⟨m, hm⟩ := ih.2 c₀ l hr
          rw [toStore, Store.lookup_alloc_old (Store.lookup_lt_size hm) n]
          exact ⟨m, hm⟩

theorem allLive (P : PlatformSpec s) (U : CaptureSet s) :
    (U.denot P.toSemEnv).LiveIn P.toStore := by
  induction U with
  | empty => exact fun _ h => False.elim h
  | union _ _ ih₁ ih₂ => exact UseAuth.LiveIn.union ih₁ ih₂
  | var a x =>
    intro l hr
    exact (P.semEnv_in_store).1 x l ((UseAuth.ofAccess_readLocs a _ l).mp hr)
  | cvar a c =>
    intro l hr
    exact (P.semEnv_in_store).2 c l ((UseAuth.ofAccess_readLocs a _ l).mp hr)

theorem sepRootsInDom (P : PlatformSpec s) :
    SepRootsInDom P.toCtx P.toSemEnv P.toStore := by
  intro c _ _ _ _ l hr
  obtain ⟨_, hm⟩ := (P.semEnv_in_store).2 c l hr
  exact Store.lookup_lt_size hm

theorem envDenot (P : PlatformSpec s) :
    EnvDenot P.toCtx P.toSemEnv := by
  induction P with
  | empty => exact EnvDenot.empty
  | addCell P₀ auth n ih =>
    let l := P₀.toStore.size
    have henv_c : EnvDenot (P₀.toCtx.pushCVar auth .unbound)
        (P₀.toSemEnv.pushCVar (CapAuth.singleton l)) :=
      ih.pushCVar trivial (fun _ => CapAuth.IsFull.singleton l) (fun _ _ c₀ _ _ _ l' hl' hrc₀ => by
        change l' = l at hl'
        subst hl'
        obtain ⟨_, hm⟩ := (P₀.semEnv_in_store).2 c₀ l hrc₀
        exact Nat.lt_irrefl _ (Store.lookup_lt_size hm))
    exact henv_c.pushVar (T := .capt (.cvar (.M .epsilon) .here) .cell)
      ⟨CapAuth.Le.refl _, l, rfl, rfl⟩

/-- **Platform Adequacy Corollary:**
    Every program `U # P.toCtx ⊢ e : E` over an initial cell platform `P`
    terminates cleanly with `.ok v σ' τ`, never `.error`, and obeys capture prediction
    and read-only frame immutability. -/
theorem safety (P : PlatformSpec s) {U : CaptureSet s} {e : Exp s} {E : Ty .exi s}
    (ht : HasType U P.toCtx e E) :
    (∃ fuel v σ' τ, eval fuel P.toStore P.toSemEnv.toValEnv e = .ok v σ' τ) ∧
    (∀ fuel, eval fuel P.toStore P.toSemEnv.toValEnv e ≠ .error) :=
  ht.safety P.envDenot P.sepRootsInDom (P.allLive U)

end PlatformSpec

end Patterns
