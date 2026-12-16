// Local test of stable comparison without linear unapply.
import language.experimental.separationChecking
import caps.*

object DirectAlias:
  class Cell extends Mutable:
    var value = 0
    update def set(i: Int): Unit = value = i

  class Sink(var saved: Cell^) extends Cell:
    update def ==(consume other: Cell^): Boolean =
      saved = other
      false

  def two(x: Cell^, y: Cell^): Int =
    x.set(1)
    y.set(2)
    x.value

  def choose(target: Sink^, consume field: Cell^): Int =
    field match
      case `target` => 0
      case other => two(target.saved, other)

  def main(args: Array[String]): Unit =
    println(choose(Sink(Cell()), Cell()))
