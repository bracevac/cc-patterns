// Local test of linear fallthrough after a stable pattern.
import language.experimental.separationChecking
import caps.*

object StableAlias:
  class Cell extends Mutable:
    var value = 0
    update def set(i: Int): Unit = value = i

  class Sink(var saved: Cell^) extends Cell:
    update def ==(consume other: Cell^): Boolean =
      saved = other
      false

  case class Wrap(consume val cell: Cell^)

  def two(x: Cell^, y: Cell^): Int =
    x.set(1)
    y.set(2)
    x.value

  def choose(target: Sink^, consume w: Wrap^): Int =
    w match
      case Wrap(`target`) => 0
      case Wrap(other) => two(target.saved, other)

  def main(args: Array[String]): Unit =
    println(choose(Sink(Cell()), Wrap(Cell())))
