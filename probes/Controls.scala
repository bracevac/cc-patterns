// Negative controls for StableAlias.scala. Compile together.
import language.experimental.separationChecking
import caps.*
import StableAlias.*

object Controls:
  def explicit(target: Sink^, consume w: Wrap^): Int =
    w match
      case Wrap(other) =>
        if target == other then 0
        else two(target.saved, other) // error

  def duplicate(consume w: Wrap^): Int =
    w match
      case Wrap(other) => two(other, other) // error

  def guard(target: Sink^, consume w: Wrap^): Int =
    w match
      case Wrap(other) if target == other => 0
      case Wrap(other) => two(target.saved, other) // error
