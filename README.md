# Pattern Matching with Capture and Separation Checking (`Capybara^pat`)

This repository contains a Lean 4 mechanization and accompanying technical report ([`report/patterns.pdf`](report/patterns.pdf)) for **`Capybara^pat`**, a sequential capability calculus modeling static capture checking and flow-sensitive separation checking on surface pattern matching prior to pattern compilation.

The development provides formal foundations for moving Scala 3's capture checker (`CheckCaptures`) and separation checker (`SepCheck`) immediately after `PostTyper`, ahead of `PatternMatcher` ([scala/scala3#27643](https://github.com/scala/scala3/pull/27643), [scala/scala3#27644](https://github.com/scala/scala3/pull/27644)). Rather than splitting capture tracking, pattern compilation, and ownership replay across separate calculi, `Capybara^pat` extends the foundations of `CC_<:□`, `Capless`, and `Capybara` directly over a concrete mutable store with explicit cell deallocation (`drop`) and execution traces:

- **Unified shapes, boxes, and capturing aggregates (`Patterns/Syntax/`):** Types are stratified into shapes `S`, capturing types `T = S^C`, and existential result types `E ::= T | ∃c. T`. Shape variables `X` range over shapes and `□T` is a pure shape, while products `T₁ × T₂` and sums `T₁ + T₂` take capturing types directly. This represents boxed generic containers (`(□T₁ × □T₂)^∅`), direct-field monomorphic case classes (`(T₁ × T₂)^C`), mixed parameterized case classes, and linear case classes (`T₁ ⊗_c T₂`) within a single type grammar.
- **Two-exit pattern typing and separation (`Patterns/TypeSystem/`):** A relational scope-transition pattern grammar (`Pat s s₁ s₂`) and a single two-exit pattern judgment (`ChecksPat`) track both the match budget `U_yes` and mismatch budget `U_no` alongside consumed capability roots. Because structural patterns are provably store-invariant and silent (`evalPat_structural_silent`), `U_no` collapses to an access-only (`ro`) budget on structural patterns, allowing guardless structural rows (`HasType.caseStructural`) to roll back linear ownership transfer on fallthrough while guarded or extractor-bearing rows (`HasType.caseGeneral`) persist consumption.
- **Concrete store semantics and Kripke logical relation (`Patterns/Semantics/`, `Patterns/Denotation.lean`, `Patterns/Soundness.lean`, `Patterns/Safety.lean`):** Evaluated against concrete heaps of `.live n` and `.dead` cells with `.alloc`/`.read`/`.write`/`.drop` traces, well-typed programs are proved terminating, free of runtime errors (ruling out use-after-drop and double-drop), bounded by their static capture budgets, frame-immutable under `ro` kinding, and non-aliasing on separated mutable cells.
- **Mechanized Scala 3 case studies and counterexamples (`Patterns/Examples/`):** Positive derivations and negative soundness counterexamples for `#27643` (selective binder unboxing surviving dropped sibling capabilities, direct vs. mixed fields), `#27610` (box-preserving runtime tag refinement vs. unsound pure narrowing), `*:` cons-tuple spines, `#27611` (alternative binder joins and `∃c` match-return avoidance), `#27644` (linear guardless structural fallthrough vs. guarded retry and consuming `unapply`), and commit `9043d34217` (primitive stable-identifier equality vs. overloaded `==` stashing aliases).

## Building and Verifying

The Lean mechanization targets Lean `4.36.0` (pinned in [`lean-toolchain`](lean-toolchain)) and uses only Lean's core `Init` library, with zero external dependencies and `-DwarningAsError=true`.

```sh
make check
make demo
make report
```

- `make check` compiles all 20 modules under `Patterns/` (`lake build`), runs [`Audit.lean`](Audit.lean) to verify full directory import closure, zero local `axiom` declarations, zero `sorry` placeholders, and restriction of transitive axioms across all 46 core and example theorems to `{propext, Classical.choice, Quot.sound}`, and replays the compiled environment from scratch with `leanchecker --fresh Patterns`.
- `make demo` runs [`Demo.lean`](Demo.lean), executing both the well-typed example programs and the statically rejected counterexamples on concrete stores and printing their resulting values, heap states, and event traces.
- `make report` compiles [`report/patterns.tex`](report/patterns.tex) into [`report/patterns.pdf`](report/patterns.pdf) via `latexmk` (requires TeX Live).
- `make crosscheck` (optional) exports the environment via `leanexport` and replays it across external Lean kernel checkers (`scripts/replay.sh`).

## Paper-to-Lean Correspondence

[`Patterns.lean`](Patterns.lean) is the library root, and [`report/patterns.pdf`](report/patterns.pdf) presents the calculus, rules, and metatheory. All declarations below reside in the `Patterns` namespace.

| Paper Reference | Concept / Theorem | Primary Lean Declarations | Module |
| --- | --- | --- | --- |
| §3.1 | Intrinsic De Bruijn scopes & renamings | `Kind`, `Sig`, `BVar`, `Rename` | [`Patterns/Debruijn.lean`](Patterns/Debruijn.lean) |
| §3.2, Fig. 1 | 3-element access monoid & capture sets | `Mutability`, `Access`, `Access.compose`, `CaptureSet` | [`Patterns/Syntax/CaptureSet.lean`](Patterns/Syntax/CaptureSet.lean) |
| §3.3, Fig. 1 | Shapes, boxes, products, sums, linear products, existentials | `TySort`, `Ty`, `Ty.isPureShape` | [`Patterns/Syntax/Ty.lean`](Patterns/Syntax/Ty.lean) |
| §3.1, §4.1 | Contexts, root authorities & peak demotion | `Authority`, `Ctx`, `Ctx.demoteMask`, `Subst` | [`Patterns/Syntax/Context.lean`](Patterns/Syntax/Context.lean), [`Patterns/Substitution.lean`](Patterns/Substitution.lean) |
| §3.1, Fig. 1 | Relational scope-transition patterns & MNF expressions | `Pat`, `Pat.isStructural`, `Exp` | [`Patterns/Syntax/Exp.lean`](Patterns/Syntax/Exp.lean) |
| §3.4, Fig. 2, Thm. 3.1 | Mutable store (`.live n` / `.dead`), traces & structural silence | `Store`, `Trace`, `eval`, `evalPat`, `evalPat_structural_silent` | [`Patterns/Semantics/Store.lean`](Patterns/Semantics/Store.lean), [`Patterns/Semantics/Eval.lean`](Patterns/Semantics/Eval.lean) |
| §4.2, Fig. 3 | Subcapturing, mutability kinding, `SepCheck` & `SeqComp` | `Subcapt`, `HasKind`, `DisjointCap`, `SepCheck`, `DropCover`, `SeqComp` | [`Patterns/TypeSystem/Capture.lean`](Patterns/TypeSystem/Capture.lean) |
| §4.3–4.5, Figs. 3–5 | Safe tag refinement, subtyping, `ChecksPat` & `HasType` | `TagRefine`, `Subtyp`, `CtxJoinLe`, `ChecksPat`, `HasType` | [`Patterns/TypeSystem/Typing.lean`](Patterns/TypeSystem/Typing.lean) |
| §5.1–5.2, Fig. 6, Lem. 5.1 | Authorities, `StepEffect`, Kripke logical relation & substitution | `CapAuth`, `UseAuth`, `StepEffect`, `Ty.denot`, `CaptureSet.denot_applyAccess`, `Ty.denot_subst` | [`Patterns/Denotation.lean`](Patterns/Denotation.lean), [`Patterns/Denotation/Props.lean`](Patterns/Denotation/Props.lean) |
| §5.3, Thm. 5.2 | Universal non-interference of `SepCheck` & static judgment soundness | `SepCheck.sound`, `Subcapt.sound`, `TagRefine.sound`, `Subtyp.sound`, `CtxJoinLe.sound` | [`Patterns/Soundness/Judgments.lean`](Patterns/Soundness/Judgments.lean) |
| §5.3–5.4, Thms. 5.3 & 5.4 | Two-exit pattern soundness & fundamental theorem | `PreserveLive`, `ChecksPat.sound`, `HasType.fundamental` | [`Patterns/Soundness.lean`](Patterns/Soundness.lean) |
| §5.4, Cors. 5.5–5.8 | Termination, memory safety, capture prediction, `ro` immutability & cell non-aliasing | `HasType.safety`, `HasType.capture_prediction`, `HasType.ro_immutability`, `SepCheck.disjoint_cells`, `PlatformSpec.safety` | [`Patterns/Safety.lean`](Patterns/Safety.lean) |
| §2.1, §6.1 (`#27643`) | Boxed generic pairs vs. direct/mixed case classes & dropped sibling liveness | `boxedPair_neither_typed`, `boxedPair_first_typed`, `boxedPair_survives_dropped_sibling_typed`, `mixedNode_survives_dropped_boxed_field_typed` | [`Patterns/Examples/Storage.lean`](Patterns/Examples/Storage.lean) |
| §2.2, §6.1 (`#27610`, `#27611`) | Safe tag narrowing, unsound pure narrowing counterexample, `*:` spine, alternatives & `∃d` avoidance | `tagNarrow_preserves_box_typed`, `unsound_pure_narrowing_not_hasType`, `consSpine_second_typed`, `alt_binder_widen_typed`, `match_return_avoid_exi_typed` | [`Patterns/Examples/CaptureBugs.lean`](Patterns/Examples/CaptureBugs.lean) |
| §2.3, §6.1 (`#27644`) | Linear guardless structural fallthrough vs. guarded retry & double-drop | `linear_structural_fallthrough_typed`, `linear_guarded_retry_illTyped`, `linear_double_drop_illTyped` | [`Patterns/Examples/LinearMatch.lean`](Patterns/Examples/LinearMatch.lean) |
| §2.3–2.4, §6.1 (`9043d34217`) | Path-dependent borrowing vs. consuming `unapply`; primitive stable equality vs. overloaded `==` aliasing | `view_dep_borrow_typed`, `consuming_extractor_fallthrough_illTyped`, `stable_eq_disjoint_fallthrough_typed`, `overloaded_eq_saved_and_field_not_separated` | [`Patterns/Examples/ExtractorsAndEq.lean`](Patterns/Examples/ExtractorsAndEq.lean) |

## Repository Layout

- [`Patterns/`](Patterns) — Lean 4 mechanization of `Capybara^pat` (syntax, type and separation system, store semantics, Kripke logical relation, soundness theorems, and compiler examples).
- [`Patterns.lean`](Patterns.lean) — Root library file importing every module under `Patterns/`.
- [`Audit.lean`](Audit.lean) — `CoreM` import-closure and transitive axiom auditor.
- [`Demo.lean`](Demo.lean) — Executable store runner printing outcomes and traces for positive examples and negative counterexamples.
- [`report/`](report) — PACMPL (`acmsmall`) LaTeX sources ([`report/patterns.tex`](report/patterns.tex)) and compiled technical report ([`report/patterns.pdf`](report/patterns.pdf)).
- [`probes/`](probes) — Standalone Scala 3 compiler probes corresponding to the mechanized examples (`Storage.scala`, `Fallthrough.scala`, `Controls.scala`, `DirectAlias.scala`, `StableAlias.scala`).
- [`scripts/`](scripts) — Auxiliary verification scripts (`replay.sh`, `check-storage.py`).
