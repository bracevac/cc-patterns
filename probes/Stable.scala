// Local experiment for the structural-pattern boundary.
import language.experimental.separationChecking
import caps.*

object Stable:
  class Cell extends Mutable:
    var value = 0
    update def set(i: Int): Unit = value = i
    override def equals(other: Any): Boolean =
      println("equals called")
      false
    override def hashCode: Int = 0

  case class Wrap(consume val cell: Cell^)

  def choose(target: Cell^, consume w: Wrap^): Int =
    w match
      case Wrap(`target`) => 1
      case Wrap(other) =>
        other.set(2)
        other.value

  def main(args: Array[String]): Unit =
    println(choose(Cell(), Wrap(Cell())))
