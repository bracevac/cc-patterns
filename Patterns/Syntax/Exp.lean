import Patterns.Syntax.Ty

/-!
# Expressions and Nested Patterns of Capybara-pat

Patterns `Pat s s₁ s₂` are parameterized by:
- `s`: the outer match scope (referenced by `stable` identifiers and `view` extractors),
- `s₁`: the incoming scope before matching the pattern,
- `s₂`: the outgoing scope extended with all capability and term bindings introduced on match.

Threading `(s₁, s₂)` relationally (`s₁ → s₂ → s₃` for `pair` and `linPair`) avoids
all dependent signature-associativity casts.
-/

namespace Patterns

/-- Nested patterns matching against a scrutinee in outer scope `s`, extending scope `s₁` to `s₂`. -/
inductive Pat (s : Sig) : Sig → Sig → Type where
  | wild    : Pat s s₁ s₁
  | litBool : Bool → Pat s s₁ s₁
  | litNat  : Nat → Pat s s₁ s₁
  | stable  : BVar s .var → Pat s s₁ s₁
  | bind    : Pat s s₁ s₂ → Pat s s₁ (s₂,x)
  | unbox   : Pat s s₁ s₂ → Pat s s₁ s₂
  | typed   : DataTag → Pat s s₁ s₂ → Pat s s₁ s₂
  | inl     : Pat s s₁ s₂ → Pat s s₁ s₂
  | inr     : Pat s s₁ s₂ → Pat s s₁ s₂
  | pair    : Pat s s₁ s₂ → Pat s s₂ s₃ → Pat s s₁ s₃
  | linPair : Pat s ((s₁,C),C) s₂ → Pat s s₂ s₃ → Pat s s₁ s₃
  | alt     : Pat s s₁ s₂ → Pat s s₁ s₂ → Pat s s₁ s₂
  | view    : BVar s .var → Pat s s₁ s₂ → Pat s s₁ s₂

namespace Pat

/-- Bare variable binder pattern `x` (`x @ _`). -/
abbrev pvar {s s₁ : Sig} : Pat s s₁ (s₁,x) := .bind .wild

/-- Unboxing variable binder pattern `open x` (for boxed generic tuple/sum elements). -/
abbrev openVar {s s₁ : Sig} : Pat s s₁ (s₁,x) := .unbox (.bind .wild)

/-- Purely structural patterns (`#27644`): invoke no user-defined `view` extractors.
    A failed structural match performs zero store mutations and exposes no extracted
    linear fields, permitting consumption rollback on guardless fallthrough. -/
def isStructural : Pat s s₁ s₂ → Bool
  | .wild | .litBool _ | .litNat _ | .stable _ => true
  | .bind p | .unbox p | .typed _ p | .inl p | .inr p => p.isStructural
  | .pair p₁ p₂ => p₁.isStructural && p₂.isStructural
  | .linPair p₁ p₂ => p₁.isStructural && p₂.isStructural
  | .alt p₁ p₂ => p₁.isStructural && p₂.isStructural
  | .view _ _ => false

end Pat

/-- Monadic-normal-form expressions of `Capybara^pat` with rich pattern-matching rows. -/
inductive Exp : Sig → Type where
  | var            : BVar s .var → Exp s
  | unit           : Exp s
  | litBool        : Bool → Exp s
  | litNat         : Nat → Exp s
  | box            : BVar s .var → Exp s
  | unbox          : BVar s .var → Exp s
  | pair           : BVar s .var → BVar s .var → Exp s
  | mkLinPair      : BVar s .var → BVar s .var → Exp s
  | inl            : BVar s .var → Exp s
  | inr            : BVar s .var → Exp s
  | alloc          : BVar s .var → Exp s
  | mkReader       : BVar s .var → Exp s
  | read           : BVar s .var → Exp s
  | write          : BVar s .var → BVar s .var → Exp s
  | drop           : BVar s .var → Exp s
  | abs            : Exp (s,x) → Exp s
  | consumer       : Exp ((s,C),x) → Exp s
  | tabs           : Exp (s,X) → Exp s
  | cabs           : Exp (s,C) → Exp s
  | app            : BVar s .var → BVar s .var → Exp s
  | consumerApp    : BVar s .var → BVar s .var → Exp s
  | tapp           : BVar s .var → Ty .shape s → Exp s
  | capp           : BVar s .var → CaptureSet s → Exp s
  | pack           : CaptureSet s → BVar s .var → Exp s
  | letin          : Exp s → Exp (s,x) → Exp s
  | unpack         : Exp s → Exp ((s,C),x) → Exp s
  | cond           : BVar s .var → Exp s → Exp s → Exp s
  | caseStructural : {s_out : Sig} → BVar s .var → Pat s s s_out → Exp s_out → Exp s → Exp s
  | caseGeneral    : {s_out : Sig} → BVar s .var → Pat s s s_out → Exp s_out → Exp s_out → Exp s → Exp s

end Patterns
