// Local experiment for a stable test with an overloaded ==.
import language.experimental.separationChecking
import caps.*

object Overload:
  class Cell extends Mutable:
    var value = 0
    update def set(i: Int): Unit = value = i
    update def ==(consume other: Cell^): Boolean =
      println("overloaded comparison called")
      other.set(1)
      false

  case class Wrap(consume val cell: Cell^)

  def choose(target: Cell^, consume w: Wrap^): Int =
    w match
      case Wrap(`target`) => 0
      case Wrap(other) => other.value

  def main(args: Array[String]): Unit =
    println(choose(Cell(), Wrap(Cell())))
