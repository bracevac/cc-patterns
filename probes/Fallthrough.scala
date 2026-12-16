// Check of the case rules
import scala.language.experimental.separationChecking
import caps.*

object Fallthrough:
  class Cell extends Mutable:
    var value = 0
    update def set(i: Int): Unit = value = i

  case class Wrap(consume val cell: Cell^, flag: Boolean)
  def test(consume w: Wrap^): Unit =
    w match
      case Wrap(x, true) => x.set(0)
      case Wrap(y, _) => y.set(1)
