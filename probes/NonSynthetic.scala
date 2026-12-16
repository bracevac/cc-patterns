// Check of the case rules
import scala.language.experimental.separationChecking
import caps.*

object NonSynthetic:
  class Cell extends Mutable:
    var value = 0
    update def set(i: Int): Unit = value = i

  object Take:
    def unapply(consume c: Cell^): Option[Int] = None
  object TakeSeq:
    def unapplySeq(consume c: Cell^): Option[Seq[Int]] = None
