import Patterns.Semantics.Store

/-!
# Operational Semantics and Structural Pattern Store-Invariance

Fuel-indexed big-step evaluator `eval` and pattern matcher `evalPat` over
`Store` and `ValEnv`, distinguishing stuck states (`.error`, including type
errors, use-after-drop, and double-drop) from fuel exhaustion (`.timeout`) and
normal results (`.ok` / `.hit` / `.miss`).

Key operational theorems:
- `eval_mono`, `evalPat_mono`: determinism / monotonicity across fuel budgets.
- `evalPat_structural_miss`, `evalPat_structural_hit`: every purely structural
  pattern (`p.isStructural = true`) leaves the mutable store unchanged (`σ' = σ`)
  and emits the empty trace (`τ = []`) on both match and mismatch.
-/

namespace Patterns

mutual

/-- Erased runtime values of `Capybara^pat`. -/
inductive Val : Type where
  | unit     : Val
  | bool     : Bool → Val
  | nat      : Nat → Val
  | loc      : Loc → Val
  | box      : Val → Val
  | pair     : Val → Val → Val
  | linPair  : Val → Val → Val
  | inl      : Val → Val
  | inr      : Val → Val
  | clos     : ValEnv s → Exp (s,x) → Val
  | consumer : ValEnv s → Exp ((s,C),x) → Val
  | tclos    : ValEnv s → Exp (s,X) → Val
  | cclos    : ValEnv s → Exp (s,C) → Val

/-- Runtime environment aligned with scope signature `s`. -/
inductive ValEnv : Sig → Type where
  | empty    : ValEnv []
  | pushVar  : ValEnv s → Val → ValEnv (s,x)
  | pushTVar : ValEnv s → ValEnv (s,X)
  | pushCVar : ValEnv s → ValEnv (s,C)

end

namespace Val

/-- Primitive value/pointer identity equality (`Pat.stable`). -/
def primEq : Val → Val → Bool
  | .unit, .unit => true
  | .bool b₁, .bool b₂ => b₁ == b₂
  | .nat n₁, .nat n₂ => n₁ == n₂
  | .loc l₁, .loc l₂ => l₁ == l₂
  | _, _ => false

/-- Runtime constructor tag test (`Pat.typed`). -/
def hasTag : Val → DataTag → Bool
  | .unit, .unitTag => true
  | .bool _, .boolTag => true
  | .nat _, .natTag => true
  | .box _, .boxTag => true
  | .pair _ _, .pairTag => true
  | .linPair _ _, .linPairTag => true
  | .inl _, .inlTag => true
  | .inr _, .inrTag => true
  | _, _ => false

end Val

namespace ValEnv

/-- Total lookup of a term variable in `ValEnv s`. -/
def lookupVar : ValEnv s → BVar s .var → Val
  | .pushVar _ v, .here => v
  | .pushVar ρ _, .there x => ρ.lookupVar x
  | .pushTVar ρ, .there x => ρ.lookupVar x
  | .pushCVar ρ, .there x => ρ.lookupVar x

end ValEnv

/-- Outcome of evaluating an expression. -/
inductive Outcome : Type where
  | timeout : Outcome
  | error   : Outcome
  | ok      : Val → Store → Trace → Outcome

/-- Outcome of matching a pattern extending scope `s₁` to `s₂`. -/
inductive PatOutcome (s₂ : Sig) : Type where
  | timeout : PatOutcome s₂
  | error   : PatOutcome s₂
  | miss    : Store → Trace → PatOutcome s₂
  | hit     : ValEnv s₂ → Store → Trace → PatOutcome s₂

mutual

/-- Fuel-indexed big-step expression evaluator. -/
def eval : Nat → Store → ValEnv s → Exp s → Outcome
  | 0, _, _, _ => .timeout
  | _ + 1, σ, ρ, .var x => .ok (ρ.lookupVar x) σ []
  | _ + 1, σ, _, .unit => .ok .unit σ []
  | _ + 1, σ, _, .litBool b => .ok (.bool b) σ []
  | _ + 1, σ, _, .litNat n => .ok (.nat n) σ []
  | _ + 1, σ, ρ, .box x => .ok (.box (ρ.lookupVar x)) σ []
  | _ + 1, σ, ρ, .unbox x =>
      match ρ.lookupVar x with
      | .box v => .ok v σ []
      | _ => .error
  | _ + 1, σ, ρ, .pair x y => .ok (.pair (ρ.lookupVar x) (ρ.lookupVar y)) σ []
  | _ + 1, σ, ρ, .mkLinPair x y => .ok (.linPair (ρ.lookupVar x) (ρ.lookupVar y)) σ []
  | _ + 1, σ, ρ, .inl x => .ok (.inl (ρ.lookupVar x)) σ []
  | _ + 1, σ, ρ, .inr x => .ok (.inr (ρ.lookupVar x)) σ []
  | _ + 1, σ, ρ, .alloc x =>
      match ρ.lookupVar x with
      | .nat n =>
          let (l, σ') := σ.alloc n
          .ok (.loc l) σ' [.alloc l]
      | _ => .error
  | _ + 1, σ, ρ, .mkReader x =>
      match ρ.lookupVar x with
      | .loc l => .ok (.loc l) σ []
      | _ => .error
  | _ + 1, σ, ρ, .read x =>
      match ρ.lookupVar x with
      | .loc l =>
          match σ.read l with
          | some n => .ok (.nat n) σ [.read l]
          | none => .error
      | _ => .error
  | _ + 1, σ, ρ, .write x y =>
      match ρ.lookupVar x, ρ.lookupVar y with
      | .loc l, .nat n =>
          match σ.write l n with
          | some σ' => .ok .unit σ' [.write l]
          | none => .error
      | _, _ => .error
  | _ + 1, σ, ρ, .drop x =>
      match ρ.lookupVar x with
      | .loc l =>
          match σ.drop l with
          | some σ' => .ok .unit σ' [.drop l]
          | none => .error
      | _ => .error
  | _ + 1, σ, ρ, .abs e => .ok (.clos ρ e) σ []
  | _ + 1, σ, ρ, .consumer e => .ok (.consumer ρ e) σ []
  | _ + 1, σ, ρ, .tabs e => .ok (.tclos ρ e) σ []
  | _ + 1, σ, ρ, .cabs e => .ok (.cclos ρ e) σ []
  | fuel + 1, σ, ρ, .app f x =>
      match ρ.lookupVar f with
      | .clos ρ_f body => eval fuel σ (ρ_f.pushVar (ρ.lookupVar x)) body
      | _ => .error
  | fuel + 1, σ, ρ, .consumerApp f x =>
      match ρ.lookupVar f with
      | .consumer ρ_f body => eval fuel σ ((ρ_f.pushCVar).pushVar (ρ.lookupVar x)) body
      | _ => .error
  | fuel + 1, σ, ρ, .tapp f _ =>
      match ρ.lookupVar f with
      | .tclos ρ_f body => eval fuel σ ρ_f.pushTVar body
      | _ => .error
  | fuel + 1, σ, ρ, .capp f _ =>
      match ρ.lookupVar f with
      | .cclos ρ_f body => eval fuel σ ρ_f.pushCVar body
      | _ => .error
  | _ + 1, σ, ρ, .pack _ x => .ok (ρ.lookupVar x) σ []
  | fuel + 1, σ, ρ, .letin e₁ e₂ =>
      match eval fuel σ ρ e₁ with
      | .timeout => .timeout
      | .error => .error
      | .ok v₁ σ₁ τ₁ =>
          match eval fuel σ₁ (ρ.pushVar v₁) e₂ with
          | .timeout => .timeout
          | .error => .error
          | .ok v₂ σ₂ τ₂ => .ok v₂ σ₂ (τ₁ ++ τ₂)
  | fuel + 1, σ, ρ, .unpack e₁ e₂ =>
      match eval fuel σ ρ e₁ with
      | .timeout => .timeout
      | .error => .error
      | .ok v₁ σ₁ τ₁ =>
          match eval fuel σ₁ ((ρ.pushCVar).pushVar v₁) e₂ with
          | .timeout => .timeout
          | .error => .error
          | .ok v₂ σ₂ τ₂ => .ok v₂ σ₂ (τ₁ ++ τ₂)
  | fuel + 1, σ, ρ, .cond x e₁ e₂ =>
      match ρ.lookupVar x with
      | .bool true => eval fuel σ ρ e₁
      | .bool false => eval fuel σ ρ e₂
      | _ => .error
  | fuel + 1, σ, ρ, .caseStructural z p body fallback =>
      match evalPat fuel σ ρ ρ (ρ.lookupVar z) p with
      | .timeout => .timeout
      | .error => .error
      | .hit ρ_out σ₁ τ₁ =>
          match eval fuel σ₁ ρ_out body with
          | .timeout => .timeout
          | .error => .error
          | .ok v₂ σ₂ τ₂ => .ok v₂ σ₂ (τ₁ ++ τ₂)
      | .miss σ₁ τ₁ =>
          match eval fuel σ₁ ρ fallback with
          | .timeout => .timeout
          | .error => .error
          | .ok v₂ σ₂ τ₂ => .ok v₂ σ₂ (τ₁ ++ τ₂)
  | fuel + 1, σ, ρ, .caseGeneral z p guard body fallback =>
      match evalPat fuel σ ρ ρ (ρ.lookupVar z) p with
      | .timeout => .timeout
      | .error => .error
      | .hit ρ_out σ₁ τ₁ =>
          match eval fuel σ₁ ρ_out guard with
          | .timeout => .timeout
          | .error => .error
          | .ok (.bool true) σ₂ τ₂ =>
              match eval fuel σ₂ ρ_out body with
              | .timeout => .timeout
              | .error => .error
              | .ok v₃ σ₃ τ₃ => .ok v₃ σ₃ (τ₁ ++ τ₂ ++ τ₃)
          | .ok (.bool false) σ₂ τ₂ =>
              match eval fuel σ₂ ρ fallback with
              | .timeout => .timeout
              | .error => .error
              | .ok v₃ σ₃ τ₃ => .ok v₃ σ₃ (τ₁ ++ τ₂ ++ τ₃)
          | .ok _ _ _ => .error
      | .miss σ₁ τ₁ =>
          match eval fuel σ₁ ρ fallback with
          | .timeout => .timeout
          | .error => .error
          | .ok v₂ σ₂ τ₂ => .ok v₂ σ₂ (τ₁ ++ τ₂)

/-- Fuel-indexed ordered pattern matcher. -/
def evalPat : Nat → Store → ValEnv s → ValEnv s₁ → Val → Pat s s₁ s₂ → PatOutcome s₂
  | 0, _, _, _, _, _ => .timeout
  | _ + 1, σ, _, ρ₁, _, .wild => .hit ρ₁ σ []
  | _ + 1, σ, _, ρ₁, v, .litBool b =>
      if Val.primEq v (.bool b) then .hit ρ₁ σ [] else .miss σ []
  | _ + 1, σ, _, ρ₁, v, .litNat n =>
      if Val.primEq v (.nat n) then .hit ρ₁ σ [] else .miss σ []
  | _ + 1, σ, ρ₀, ρ₁, v, .stable y =>
      if Val.primEq v (ρ₀.lookupVar y) then .hit ρ₁ σ [] else .miss σ []
  | fuel + 1, σ, ρ₀, ρ₁, v, .bind p =>
      match evalPat fuel σ ρ₀ ρ₁ v p with
      | .timeout => .timeout
      | .error => .error
      | .miss σ' τ => .miss σ' τ
      | .hit ρ₂ σ' τ => .hit (ρ₂.pushVar v) σ' τ
  | fuel + 1, σ, ρ₀, ρ₁, v, .unbox p =>
      match v with
      | .box u => evalPat fuel σ ρ₀ ρ₁ u p
      | _ => .error
  | fuel + 1, σ, ρ₀, ρ₁, v, .typed κ p =>
      if v.hasTag κ then evalPat fuel σ ρ₀ ρ₁ v p else .miss σ []
  | fuel + 1, σ, ρ₀, ρ₁, v, .inl p =>
      match v with
      | .inl u => evalPat fuel σ ρ₀ ρ₁ u p
      | .inr _ => .miss σ []
      | _ => .error
  | fuel + 1, σ, ρ₀, ρ₁, v, .inr p =>
      match v with
      | .inr u => evalPat fuel σ ρ₀ ρ₁ u p
      | .inl _ => .miss σ []
      | _ => .error
  | fuel + 1, σ, ρ₀, ρ₁, v, .pair p₁ p₂ =>
      match v with
      | .pair v₁ v₂ =>
          match evalPat fuel σ ρ₀ ρ₁ v₁ p₁ with
          | .timeout => .timeout
          | .error => .error
          | .miss σ₁ τ₁ => .miss σ₁ τ₁
          | .hit ρ₂ σ₁ τ₁ =>
              match evalPat fuel σ₁ ρ₀ ρ₂ v₂ p₂ with
              | .timeout => .timeout
              | .error => .error
              | .miss σ₂ τ₂ => .miss σ₂ (τ₁ ++ τ₂)
              | .hit ρ₃ σ₂ τ₂ => .hit ρ₃ σ₂ (τ₁ ++ τ₂)
      | _ => .error
  | fuel + 1, σ, ρ₀, ρ₁, v, .linPair p₁ p₂ =>
      match v with
      | .linPair v₁ v₂ =>
          match evalPat fuel σ ρ₀ ((ρ₁.pushCVar).pushCVar) v₁ p₁ with
          | .timeout => .timeout
          | .error => .error
          | .miss σ₁ τ₁ => .miss σ₁ τ₁
          | .hit ρ₂ σ₁ τ₁ =>
              match evalPat fuel σ₁ ρ₀ ρ₂ v₂ p₂ with
              | .timeout => .timeout
              | .error => .error
              | .miss σ₂ τ₂ => .miss σ₂ (τ₁ ++ τ₂)
              | .hit ρ₃ σ₂ τ₂ => .hit ρ₃ σ₂ (τ₁ ++ τ₂)
      | _ => .error
  | fuel + 1, σ, ρ₀, ρ₁, v, .alt p₁ p₂ =>
      match evalPat fuel σ ρ₀ ρ₁ v p₁ with
      | .timeout => .timeout
      | .error => .error
      | .hit ρ₂ σ₁ τ₁ => .hit ρ₂ σ₁ τ₁
      | .miss σ₁ τ₁ =>
          match evalPat fuel σ₁ ρ₀ ρ₁ v p₂ with
          | .timeout => .timeout
          | .error => .error
          | .miss σ₂ τ₂ => .miss σ₂ (τ₁ ++ τ₂)
          | .hit ρ₂ σ₂ τ₂ => .hit ρ₂ σ₂ (τ₁ ++ τ₂)
  | fuel + 1, σ, ρ₀, ρ₁, v, .view f p =>
      match ρ₀.lookupVar f with
      | .clos ρ_f body =>
          match eval fuel σ (ρ_f.pushVar v) body with
          | .timeout => .timeout
          | .error => .error
          | .ok (.inl _) σ₁ τ₁ => .miss σ₁ τ₁
          | .ok (.inr u) σ₁ τ₁ =>
              match evalPat fuel σ₁ ρ₀ ρ₁ u p with
              | .timeout => .timeout
              | .error => .error
              | .miss σ₂ τ₂ => .miss σ₂ (τ₁ ++ τ₂)
              | .hit ρ₂ σ₂ τ₂ => .hit ρ₂ σ₂ (τ₁ ++ τ₂)
          | .ok _ _ _ => .error
      | _ => .error

end

/-! ### Fuel Monotonicity and Structural Store-Invariance -/

mutual

theorem eval_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    {σ : Store} {ρ : ValEnv s} {e : Exp s}
    (h : eval fuel₁ σ ρ e ≠ .timeout) :
    eval fuel₂ σ ρ e = eval fuel₁ σ ρ e := by
  cases fuel₁ with
  | zero => exact absurd rfl h
  | succ k₁ =>
    cases fuel₂ with
    | zero => omega
    | succ k₂ =>
      have hk : k₁ ≤ k₂ := Nat.le_of_succ_le_succ hle
      cases e with
      | var _ | unit | litBool _ | litNat _ | box _ | unbox _
      | pair _ _ | mkLinPair _ _ | inl _ | inr _ | alloc _
      | mkReader _ | read _ | write _ _ | drop _
      | abs _ | consumer _ | tabs _ | cabs _ | pack _ _ => rfl
      | app f x =>
        simp only [eval] at h ⊢
        cases hlk : ρ.lookupVar f <;> simp only [hlk] at h ⊢ <;> first | rfl | exact eval_mono hk h
      | consumerApp f x =>
        simp only [eval] at h ⊢
        cases hlk : ρ.lookupVar f <;> simp only [hlk] at h ⊢ <;> first | rfl | exact eval_mono hk h
      | tapp f S =>
        simp only [eval] at h ⊢
        cases hlk : ρ.lookupVar f <;> simp only [hlk] at h ⊢ <;> first | rfl | exact eval_mono hk h
      | capp f D =>
        simp only [eval] at h ⊢
        cases hlk : ρ.lookupVar f <;> simp only [hlk] at h ⊢ <;> first | rfl | exact eval_mono hk h
      | letin e₁ e₂ =>
        simp only [eval] at h ⊢
        cases h₁ : eval k₁ σ ρ e₁ with
        | timeout => simp only [h₁] at h; exact absurd rfl h
        | error =>
          have ih₁ := eval_mono hk (by rw [h₁]; nofun)
          simp only [ih₁, h₁]
        | ok v₁ σ₁ τ₁ =>
          have ih₁ := eval_mono hk (by rw [h₁]; nofun)
          simp only [ih₁, h₁] at h ⊢
          cases h₂ : eval k₁ σ₁ (ρ.pushVar v₁) e₂ with
          | timeout => simp only [h₂] at h; exact absurd rfl h
          | error | ok _ _ _ =>
            have ih₂ := eval_mono hk (by rw [h₂]; nofun)
            simp only [ih₂, h₂]
      | unpack e₁ e₂ =>
        simp only [eval] at h ⊢
        cases h₁ : eval k₁ σ ρ e₁ with
        | timeout => simp only [h₁] at h; exact absurd rfl h
        | error =>
          have ih₁ := eval_mono hk (by rw [h₁]; nofun)
          simp only [ih₁, h₁]
        | ok v₁ σ₁ τ₁ =>
          have ih₁ := eval_mono hk (by rw [h₁]; nofun)
          simp only [ih₁, h₁] at h ⊢
          cases h₂ : eval k₁ σ₁ ((ρ.pushCVar).pushVar v₁) e₂ with
          | timeout => simp only [h₂] at h; exact absurd rfl h
          | error | ok _ _ _ =>
            have ih₂ := eval_mono hk (by rw [h₂]; nofun)
            simp only [ih₂, h₂]
      | cond x e₁ e₂ =>
        simp only [eval] at h ⊢
        cases hlk : ρ.lookupVar x with
        | bool b =>
          simp only [hlk] at h ⊢
          cases b <;> exact eval_mono hk h
        | _ => rfl
      | caseStructural z p body fallback =>
        simp only [eval] at h ⊢
        cases hp : evalPat k₁ σ ρ ρ (ρ.lookupVar z) p with
        | timeout => simp only [hp] at h; exact absurd rfl h
        | error =>
          have ihp := evalPat_mono hk (by rw [hp]; nofun)
          simp only [ihp, hp]
        | hit ρ_out σ₁ τ₁ =>
          have ihp := evalPat_mono hk (by rw [hp]; nofun)
          simp only [ihp, hp] at h ⊢
          cases hb : eval k₁ σ₁ ρ_out body with
          | timeout => simp only [hb] at h; exact absurd rfl h
          | error | ok _ _ _ =>
            have ihb := eval_mono hk (by rw [hb]; nofun)
            simp only [ihb, hb]
        | miss σ₁ τ₁ =>
          have ihp := evalPat_mono hk (by rw [hp]; nofun)
          simp only [ihp, hp] at h ⊢
          cases hf : eval k₁ σ₁ ρ fallback with
          | timeout => simp only [hf] at h; exact absurd rfl h
          | error | ok _ _ _ =>
            have ihf := eval_mono hk (by rw [hf]; nofun)
            simp only [ihf, hf]
      | caseGeneral z p guard body fallback =>
        simp only [eval] at h ⊢
        cases hp : evalPat k₁ σ ρ ρ (ρ.lookupVar z) p with
        | timeout => simp only [hp] at h; exact absurd rfl h
        | error =>
          have ihp := evalPat_mono hk (by rw [hp]; nofun)
          simp only [ihp, hp]
        | miss σ₁ τ₁ =>
          have ihp := evalPat_mono hk (by rw [hp]; nofun)
          simp only [ihp, hp] at h ⊢
          cases hf : eval k₁ σ₁ ρ fallback with
          | timeout => simp only [hf] at h; exact absurd rfl h
          | error | ok _ _ _ =>
            have ihf := eval_mono hk (by rw [hf]; nofun)
            simp only [ihf, hf]
        | hit ρ_out σ₁ τ₁ =>
          have ihp := evalPat_mono hk (by rw [hp]; nofun)
          simp only [ihp, hp] at h ⊢
          cases hg : eval k₁ σ₁ ρ_out guard with
          | timeout => simp only [hg] at h; exact absurd rfl h
          | error =>
            have ihg := eval_mono hk (by rw [hg]; nofun)
            simp only [ihg, hg]
          | ok vg σ₂ τ₂ =>
            have ihg := eval_mono hk (by rw [hg]; nofun)
            simp only [ihg, hg] at h ⊢
            cases vg with
            | bool b =>
              cases b with
              | true =>
                cases hb : eval k₁ σ₂ ρ_out body with
                | timeout => simp only [hb] at h; exact absurd rfl h
                | error | ok _ _ _ =>
                  have ihb := eval_mono hk (by rw [hb]; nofun)
                  simp only [ihb, hb]
              | false =>
                cases hf : eval k₁ σ₂ ρ fallback with
                | timeout => simp only [hf] at h; exact absurd rfl h
                | error | ok _ _ _ =>
                  have ihf := eval_mono hk (by rw [hf]; nofun)
                  simp only [ihf, hf]
            | _ => rfl

theorem evalPat_mono {fuel₁ fuel₂ : Nat} (hle : fuel₁ ≤ fuel₂)
    {σ : Store} {ρ₀ : ValEnv s} {ρ₁ : ValEnv s₁} {v : Val} {p : Pat s s₁ s₂}
    (h : evalPat fuel₁ σ ρ₀ ρ₁ v p ≠ .timeout) :
    evalPat fuel₂ σ ρ₀ ρ₁ v p = evalPat fuel₁ σ ρ₀ ρ₁ v p := by
  cases fuel₁ with
  | zero => exact absurd rfl h
  | succ k₁ =>
    cases fuel₂ with
    | zero => omega
    | succ k₂ =>
      have hk : k₁ ≤ k₂ := Nat.le_of_succ_le_succ hle
      cases p with
      | wild | litBool _ | litNat _ | stable _ => rfl
      | bind q =>
        simp only [evalPat] at h ⊢
        cases hq : evalPat k₁ σ ρ₀ ρ₁ v q with
        | timeout => simp only [hq] at h; exact absurd rfl h
        | error | miss _ _ | hit _ _ _ =>
          have ihq := evalPat_mono hk (by rw [hq]; nofun)
          simp only [ihq, hq]
      | unbox q =>
        cases v <;> first | rfl | (simp only [evalPat] at h ⊢; exact evalPat_mono hk h)
      | typed κ q =>
        simp only [evalPat] at h ⊢
        split
        · rename_i htag; simp only [htag, ↓reduceIte] at h; exact evalPat_mono hk h
        · rfl
      | inl q =>
        cases v <;> first | rfl | (simp only [evalPat] at h ⊢; exact evalPat_mono hk h)
      | inr q =>
        cases v <;> first | rfl | (simp only [evalPat] at h ⊢; exact evalPat_mono hk h)
      | pair q₁ q₂ =>
        cases v with
        | pair v₁ v₂ =>
          simp only [evalPat] at h ⊢
          cases h₁ : evalPat k₁ σ ρ₀ ρ₁ v₁ q₁ with
          | timeout => simp only [h₁] at h; exact absurd rfl h
          | error | miss _ _ =>
            have ih₁ := evalPat_mono hk (by rw [h₁]; nofun)
            simp only [ih₁, h₁]
          | hit ρ₂ σ₁ τ₁ =>
            have ih₁ := evalPat_mono hk (by rw [h₁]; nofun)
            simp only [ih₁, h₁] at h ⊢
            rw [evalPat_mono hk (fun hc => h (by simp [hc]))]
        | _ => rfl
      | linPair q₁ q₂ =>
        cases v with
        | linPair v₁ v₂ =>
          simp only [evalPat] at h ⊢
          cases h₁ : evalPat k₁ σ ρ₀ ((ρ₁.pushCVar).pushCVar) v₁ q₁ with
          | timeout => simp only [h₁] at h; exact absurd rfl h
          | error | miss _ _ =>
            have ih₁ := evalPat_mono hk (by rw [h₁]; nofun)
            simp only [ih₁, h₁]
          | hit ρ₂ σ₁ τ₁ =>
            have ih₁ := evalPat_mono hk (by rw [h₁]; nofun)
            simp only [ih₁, h₁] at h ⊢
            rw [evalPat_mono hk (fun hc => h (by simp [hc]))]
        | _ => rfl
      | alt q₁ q₂ =>
        simp only [evalPat] at h ⊢
        cases h₁ : evalPat k₁ σ ρ₀ ρ₁ v q₁ with
        | timeout => simp only [h₁] at h; exact absurd rfl h
        | error | hit _ _ _ =>
          have ih₁ := evalPat_mono hk (by rw [h₁]; nofun)
          simp only [ih₁, h₁]
        | miss σ₁ τ₁ =>
          have ih₁ := evalPat_mono hk (by rw [h₁]; nofun)
          simp only [ih₁, h₁] at h ⊢
          rw [evalPat_mono hk (fun hc => h (by simp [hc]))]
      | view f q =>
        simp only [evalPat] at h ⊢
        cases hlk : ρ₀.lookupVar f with
        | clos ρ_f body =>
          simp only [hlk] at h ⊢
          cases he : eval k₁ σ (ρ_f.pushVar v) body with
          | timeout => simp only [he] at h; exact absurd rfl h
          | error =>
            have ihe := eval_mono hk (by rw [he]; nofun)
            simp only [ihe, he]
          | ok vr σ₁ τ₁ =>
            have ihe := eval_mono hk (by rw [he]; nofun)
            simp only [ihe, he] at h ⊢
            cases vr with
            | inr u =>
              dsimp only at h ⊢
              rw [evalPat_mono hk (fun hc => h (by simp [hc]))]
            | _ => rfl
        | _ => rfl

end

/-- **Structural Pattern Silence & Store-Invariance (`#27644` Operational Justification):**
    Every purely structural pattern (`p.isStructural = true`) leaves the store `σ`
    identical (`σ' = σ`) and emits no heap events (`τ = []`) on both `.hit` and `.miss`. -/
theorem evalPat_structural_silent {fuel : Nat} {σ : Store} {ρ₀ : ValEnv s} {ρ₁ : ValEnv s₁}
    {v : Val} {p : Pat s s₁ s₂} (hstruct : p.isStructural = true) :
    (∀ ρ₂ σ' τ, evalPat fuel σ ρ₀ ρ₁ v p = .hit ρ₂ σ' τ → σ' = σ ∧ τ = []) ∧
    (∀ σ' τ, evalPat fuel σ ρ₀ ρ₁ v p = .miss σ' τ → σ' = σ ∧ τ = []) := by
  induction fuel generalizing s₁ s₂ σ ρ₁ v p with
  | zero =>
    exact ⟨fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
  | succ k ih =>
    cases p with
    | wild =>
      exact ⟨fun _ _ _ h => by injection h with _ hσ hτ; exact ⟨hσ.symm, hτ.symm⟩,
             fun _ _ h => (nomatch h)⟩
    | litBool b =>
      constructor
      · intro _ _ _ h
        simp only [evalPat] at h
        split at h
        · injection h with _ hσ hτ; exact ⟨hσ.symm, hτ.symm⟩
        · cases h
      · intro _ _ h
        simp only [evalPat] at h
        split at h
        · cases h
        · injection h with hσ hτ; exact ⟨hσ.symm, hτ.symm⟩
    | litNat n =>
      constructor
      · intro _ _ _ h
        simp only [evalPat] at h
        split at h
        · injection h with _ hσ hτ; exact ⟨hσ.symm, hτ.symm⟩
        · cases h
      · intro _ _ h
        simp only [evalPat] at h
        split at h
        · cases h
        · injection h with hσ hτ; exact ⟨hσ.symm, hτ.symm⟩
    | stable y =>
      constructor
      · intro _ _ _ h
        simp only [evalPat] at h
        split at h
        · injection h with _ hσ hτ; exact ⟨hσ.symm, hτ.symm⟩
        · cases h
      · intro _ _ h
        simp only [evalPat] at h
        split at h
        · cases h
        · injection h with hσ hτ; exact ⟨hσ.symm, hτ.symm⟩
    | bind q =>
      have ⟨ih_hit, ih_miss⟩ := ih (p := q) (σ := σ) (ρ₁ := ρ₁) (v := v) hstruct
      constructor
      · intro ρ₂ σ' τ h
        simp only [evalPat] at h
        cases hq : evalPat k σ ρ₀ ρ₁ v q with
        | timeout | error | miss _ _ => simp only [hq] at h; cases h
        | hit ρ_q σ₁ τ₁ =>
          simp only [hq] at h
          injection h with _ hσ hτ
          rw [← hσ, ← hτ]
          exact ih_hit ρ_q σ₁ τ₁ hq
      · intro σ' τ h
        simp only [evalPat] at h
        cases hq : evalPat k σ ρ₀ ρ₁ v q with
        | timeout | error | hit _ _ _ => simp only [hq] at h; cases h
        | miss σ₁ τ₁ =>
          simp only [hq] at h
          injection h with hσ hτ
          rw [← hσ, ← hτ]
          exact ih_miss σ₁ τ₁ hq
    | unbox q =>
      cases v with
      | box u => exact ih (p := q) hstruct
      | _ => exact ⟨fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    | typed κ q =>
      constructor
      · intro ρ₂ σ' τ h
        simp only [evalPat] at h
        split at h
        · exact (ih (p := q) hstruct).1 ρ₂ σ' τ h
        · cases h
      · intro σ' τ h
        simp only [evalPat] at h
        split at h
        · exact (ih (p := q) hstruct).2 σ' τ h
        · injection h with hσ hτ; exact ⟨hσ.symm, hτ.symm⟩
    | inl q =>
      cases v with
      | inl u => exact ih (p := q) hstruct
      | inr _ =>
        exact ⟨fun _ _ _ h => (nomatch h), fun _ _ h => by injection h with hσ hτ; exact ⟨hσ.symm, hτ.symm⟩⟩
      | _ => exact ⟨fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    | inr q =>
      cases v with
      | inr u => exact ih (p := q) hstruct
      | inl _ =>
        exact ⟨fun _ _ _ h => (nomatch h), fun _ _ h => by injection h with hσ hτ; exact ⟨hσ.symm, hτ.symm⟩⟩
      | _ => exact ⟨fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    | pair q₁ q₂ =>
      simp only [Pat.isStructural, Bool.and_eq_true] at hstruct
      obtain ⟨hs₁, hs₂⟩ := hstruct
      cases v with
      | pair v₁ v₂ =>
        constructor
        · intro ρ₃ σ' τ h
          simp only [evalPat] at h
          cases h₁ : evalPat k σ ρ₀ ρ₁ v₁ q₁ with
          | timeout | error | miss _ _ => simp only [h₁] at h; cases h
          | hit ρ₂ σ₁ τ₁ =>
            simp only [h₁] at h
            obtain ⟨hσ₁, hτ₁⟩ := (ih hs₁).1 ρ₂ σ₁ τ₁ h₁
            cases h₂ : evalPat k σ₁ ρ₀ ρ₂ v₂ q₂ with
            | timeout | error | miss _ _ => simp only [h₂] at h; cases h
            | hit ρ₃' σ₂ τ₂ =>
              simp only [h₂] at h
              injection h with _ hσ hτ
              obtain ⟨hσ₂, hτ₂⟩ := (ih hs₂).1 ρ₃' σ₂ τ₂ h₂
              exact ⟨by rw [← hσ, hσ₂, hσ₁], by rw [← hτ, hτ₁, hτ₂]; rfl⟩
        · intro σ' τ h
          simp only [evalPat] at h
          cases h₁ : evalPat k σ ρ₀ ρ₁ v₁ q₁ with
          | timeout | error => simp only [h₁] at h; cases h
          | miss σ₁ τ₁ =>
            simp only [h₁] at h
            injection h with hσ hτ
            rw [← hσ, ← hτ]
            exact (ih hs₁).2 σ₁ τ₁ h₁
          | hit ρ₂ σ₁ τ₁ =>
            simp only [h₁] at h
            obtain ⟨hσ₁, hτ₁⟩ := (ih hs₁).1 ρ₂ σ₁ τ₁ h₁
            cases h₂ : evalPat k σ₁ ρ₀ ρ₂ v₂ q₂ with
            | timeout | error | hit _ _ _ => simp only [h₂] at h; cases h
            | miss σ₂ τ₂ =>
              simp only [h₂] at h
              injection h with hσ hτ
              obtain ⟨hσ₂, hτ₂⟩ := (ih hs₂).2 σ₂ τ₂ h₂
              exact ⟨by rw [← hσ, hσ₂, hσ₁], by rw [← hτ, hτ₁, hτ₂]; rfl⟩
      | _ => exact ⟨fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    | linPair q₁ q₂ =>
      simp only [Pat.isStructural, Bool.and_eq_true] at hstruct
      obtain ⟨hs₁, hs₂⟩ := hstruct
      cases v with
      | linPair v₁ v₂ =>
        constructor
        · intro ρ₃ σ' τ h
          simp only [evalPat] at h
          cases h₁ : evalPat k σ ρ₀ ((ρ₁.pushCVar).pushCVar) v₁ q₁ with
          | timeout | error | miss _ _ => simp only [h₁] at h; cases h
          | hit ρ₂ σ₁ τ₁ =>
            simp only [h₁] at h
            obtain ⟨hσ₁, hτ₁⟩ := (ih hs₁).1 ρ₂ σ₁ τ₁ h₁
            cases h₂ : evalPat k σ₁ ρ₀ ρ₂ v₂ q₂ with
            | timeout | error | miss _ _ => simp only [h₂] at h; cases h
            | hit ρ₃' σ₂ τ₂ =>
              simp only [h₂] at h
              injection h with _ hσ hτ
              obtain ⟨hσ₂, hτ₂⟩ := (ih hs₂).1 ρ₃' σ₂ τ₂ h₂
              exact ⟨by rw [← hσ, hσ₂, hσ₁], by rw [← hτ, hτ₁, hτ₂]; rfl⟩
        · intro σ' τ h
          simp only [evalPat] at h
          cases h₁ : evalPat k σ ρ₀ ((ρ₁.pushCVar).pushCVar) v₁ q₁ with
          | timeout | error => simp only [h₁] at h; cases h
          | miss σ₁ τ₁ =>
            simp only [h₁] at h
            injection h with hσ hτ
            rw [← hσ, ← hτ]
            exact (ih hs₁).2 σ₁ τ₁ h₁
          | hit ρ₂ σ₁ τ₁ =>
            simp only [h₁] at h
            obtain ⟨hσ₁, hτ₁⟩ := (ih hs₁).1 ρ₂ σ₁ τ₁ h₁
            cases h₂ : evalPat k σ₁ ρ₀ ρ₂ v₂ q₂ with
            | timeout | error | hit _ _ _ => simp only [h₂] at h; cases h
            | miss σ₂ τ₂ =>
              simp only [h₂] at h
              injection h with hσ hτ
              obtain ⟨hσ₂, hτ₂⟩ := (ih hs₂).2 σ₂ τ₂ h₂
              exact ⟨by rw [← hσ, hσ₂, hσ₁], by rw [← hτ, hτ₁, hτ₂]; rfl⟩
      | _ => exact ⟨fun _ _ _ h => (nomatch h), fun _ _ h => (nomatch h)⟩
    | alt q₁ q₂ =>
      simp only [Pat.isStructural, Bool.and_eq_true] at hstruct
      obtain ⟨hs₁, hs₂⟩ := hstruct
      constructor
      · intro ρ₂ σ' τ h
        simp only [evalPat] at h
        cases h₁ : evalPat k σ ρ₀ ρ₁ v q₁ with
        | timeout | error => simp only [h₁] at h; cases h
        | hit ρ₂' σ₁ τ₁ =>
          simp only [h₁] at h
          injection h with _ hσ hτ
          rw [← hσ, ← hτ]
          exact (ih hs₁).1 ρ₂' σ₁ τ₁ h₁
        | miss σ₁ τ₁ =>
          simp only [h₁] at h
          obtain ⟨hσ₁, hτ₁⟩ := (ih hs₁).2 σ₁ τ₁ h₁
          cases h₂ : evalPat k σ₁ ρ₀ ρ₁ v q₂ with
          | timeout | error | miss _ _ => simp only [h₂] at h; cases h
          | hit ρ₂' σ₂ τ₂ =>
            simp only [h₂] at h
            injection h with _ hσ hτ
            obtain ⟨hσ₂, hτ₂⟩ := (ih hs₂).1 ρ₂' σ₂ τ₂ h₂
            exact ⟨by rw [← hσ, hσ₂, hσ₁], by rw [← hτ, hτ₁, hτ₂]; rfl⟩
      · intro σ' τ h
        simp only [evalPat] at h
        cases h₁ : evalPat k σ ρ₀ ρ₁ v q₁ with
        | timeout | error | hit _ _ _ => simp only [h₁] at h; cases h
        | miss σ₁ τ₁ =>
          simp only [h₁] at h
          obtain ⟨hσ₁, hτ₁⟩ := (ih hs₁).2 σ₁ τ₁ h₁
          cases h₂ : evalPat k σ₁ ρ₀ ρ₁ v q₂ with
          | timeout | error | hit _ _ _ => simp only [h₂] at h; cases h
          | miss σ₂ τ₂ =>
            simp only [h₂] at h
            injection h with hσ hτ
            obtain ⟨hσ₂, hτ₂⟩ := (ih hs₂).2 σ₂ τ₂ h₂
            exact ⟨by rw [← hσ, hσ₂, hσ₁], by rw [← hτ, hτ₁, hτ₂]; rfl⟩
    | view _ _ =>
      simp [Pat.isStructural] at hstruct

theorem evalPat_structural_miss {fuel : Nat} {σ σ' : Store} {ρ₀ : ValEnv s} {ρ₁ : ValEnv s₁}
    {v : Val} {p : Pat s s₁ s₂} {τ : Trace}
    (hstruct : p.isStructural = true)
    (heval : evalPat fuel σ ρ₀ ρ₁ v p = .miss σ' τ) :
    σ' = σ ∧ τ = [] :=
  (evalPat_structural_silent hstruct).2 σ' τ heval

theorem evalPat_structural_hit {fuel : Nat} {σ σ' : Store} {ρ₀ : ValEnv s} {ρ₁ : ValEnv s₁}
    {ρ₂ : ValEnv s₂} {v : Val} {p : Pat s s₁ s₂} {τ : Trace}
    (hstruct : p.isStructural = true)
    (heval : evalPat fuel σ ρ₀ ρ₁ v p = .hit ρ₂ σ' τ) :
    σ' = σ ∧ τ = [] :=
  (evalPat_structural_silent hstruct).1 ρ₂ σ' τ heval

end Patterns
