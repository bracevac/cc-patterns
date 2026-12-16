import Patterns

/-!
# Executable Operational Demonstrations (`make demo`)

Evaluates the mechanized Scala 3 pattern-matching scenarios and counterexamples
on concrete `Store` heaps and prints their final values, heap cell states, and
execution traces.
-/

namespace Patterns

def formatCell : CellEntry → String
  | .live n => s!"live({n})"
  | .dead   => "dead"

def formatEvent : Event → String
  | .alloc l => s!"alloc({l})"
  | .read l  => s!"read({l})"
  | .write l => s!"write({l})"
  | .drop l  => s!"drop({l})"

def formatVal : Val → String
  | .unit        => "()"
  | .bool b      => s!"{b}"
  | .nat n       => s!"{n}"
  | .loc l       => s!"loc({l})"
  | .box v       => s!"box({formatVal v})"
  | .pair a b    => s!"({formatVal a}, {formatVal b})"
  | .linPair a b => s!"lin({formatVal a}, {formatVal b})"
  | .inl v       => s!"inl({formatVal v})"
  | .inr v       => s!"inr({formatVal v})"
  | _            => "<closure>"

def formatOutcome : Outcome → String
  | .timeout => "TIMEOUT"
  | .error   => "ERROR (stuck / use-after-drop / double-drop)"
  | .ok v σ τ =>
      let cells := String.intercalate ", " (σ.cells.map formatCell)
      let evs   := String.intercalate ", " (τ.map formatEvent)
      s!"OK value={formatVal v} | store=[{cells}] | trace=[{evs}]"

def runDemo (label : String) (σ : Store) (ρ : ValEnv s) (e : Exp s) : IO Unit := do
  IO.println s!"[{label}]\n  {formatOutcome (eval 20 σ ρ e)}"

open Examples Examples.Storage Examples.CaptureBugs Examples.LinearMatch Examples.ExtractorsAndEq in
#eval show IO Unit from do
  IO.println "=== Capybara^pat Concrete Store Demonstrations ==="
  runDemo "#27643 Boxed pair survives dropped sibling: drop(x1); (_, open b) => read(b)"
    Storage.P2.toStore Storage.P2.toSemEnv.toValEnv boxedPairAfterDropExp
  runDemo "#27643 Mixed Node[□Cell]: drop(x2); Node(f, _) => read(f)"
    Storage.P2.toStore Storage.P2.toSemEnv.toValEnv mkMixedNodeAfterDropExp
  runDemo "#27610 Safe tag narrowing Option[□Cell^{c1}] => read(a)"
    CaptureBugs.P1.toStore CaptureBugs.P1.toSemEnv.toValEnv tagNarrowGoodExp
  runDemo "#27610 Unsound pure narrowing counterexample (mutates cell 0!)"
    CaptureBugs.P1.toStore CaptureBugs.P1.toSemEnv.toValEnv unsoundPureNarrowMutExp
  runDemo "Cons-tuple spine _ *: open b *: _ => read(b)"
    CaptureBugs.P3.toStore CaptureBugs.P3.toSemEnv.toValEnv consSpineSecondExp
  runDemo "#27611 Alternative binder (inl(a) | inr(a)) => read(a)"
    CaptureBugs.P2.toStore CaptureBugs.P2.toSemEnv.toValEnv altBinderExp
  runDemo "#27611 Match return avoidance via ∃d. Cell^{d}"
    Store.empty .empty matchReturnAvoidExp
  runDemo "#27644 Linear guardless structural fallthrough (Fallthrough.scala)"
    LinearMatch.P1.toStore LinearMatch.P1.toSemEnv.toValEnv linearFallthroughExp
  runDemo "#27644 Guarded linear retry (Controls.scala — rejected, faults at runtime)"
    LinearMatch.P1.toStore LinearMatch.P1.toSemEnv.toValEnv linearGuardedRetryExp
  runDemo "#27644 Linear double-drop (Controls.scala — rejected, faults at runtime)"
    LinearMatch.P1.toStore LinearMatch.P1.toSemEnv.toValEnv linearDoubleDropExp
  runDemo "Path-dependent borrowing extractor view_dep"
    ExtractorsAndEq.P1.toStore ExtractorsAndEq.P1.toSemEnv.toValEnv viewDepBorrowExp
  runDemo "Consuming extractor fallthrough (checkProperConsume — rejected, faults)"
    ExtractorsAndEq.P1.toStore ExtractorsAndEq.P1.toSemEnv.toValEnv consumingExtractorProg
  runDemo "9043d34217 Primitive stable `target` equality (non-aliasing => 1)"
    ExtractorsAndEq.P2.toStore ExtractorsAndEq.P2.toSemEnv.toValEnv stableEqDisjointExp
  runDemo "9043d34217 Overloaded `==` stashing alias (DirectAlias.scala => 2!)"
    ExtractorsAndEq.P2.toStore ExtractorsAndEq.P2.toSemEnv.toValEnv overloadedEqAliasExp

end Patterns
