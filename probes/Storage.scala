// Type inspection probe for boxed generic containers vs. direct case classes (#27643).
import scala.language.experimental.captureChecking

object Storage:
  class Cap extends caps.SharedCapability
  case class Raw(a: () => Unit, b: () => Unit)
  case class Duo[+A, +B](a: A, b: B)

  def passThrough[A, B](p: (A, B)): A =
    p match
      case (a, _) => a

  def check(c: Cap, d: Cap)(x: () ->{c} Unit, y: () ->{d} Unit): Unit =
    val pair = (x, y)
    val build = () => (x, y)
    val pass = () => pair
    val direct = () => pair._1
    val neither = () => pair match
      case (_, _) => 0
    val first = () => pair match
      case (a, _) => a
    val unused = () => pair match
      case (a, _) => 0
    val both = () => pair match
      case (a, b) => a
    val abstracted = () => passThrough(pair)
    val nested = (pair, x)
    val nestedFirst = () => nested match
      case ((a, _), _) => a
    val raw = Raw(x, y)
    val buildRaw = () => Raw(x, y)
    val rawFirst = () => raw match
      case Raw(a, _) => a
    val duo = Duo(x, y)
    val buildDuo = () => Duo(x, y)
    val duoFirst = () => duo match
      case Duo(a, _) => a
    val seq = Seq(x, y)
    val buildSeq = () => Seq(x, y)
    val seqFirst = () => seq match
      case Seq(a, _*) => a
      case _ => () => ()
    val seqIgnore = () => seq match
      case Seq(_, _*) => 0
      case _ => 0
    val seqRest = () => seq match
      case Seq(_, tail*) => tail
      case _ => seq
    val sum = Left(x)
    val buildSum = () => Left(x)
    val sumFirst = () => sum match
      case Left(a) => a
    ()
