import SquareSound
import FinitePolynomial
import Dim04
import Dim05
import Dim06
import Dim07
import Dim08
import Dim09
import Dim10
import Dim11
import Dim12
import Dim13
import Dim14
import Dim15
import Dim16
import Dim17
import Dim18
import Dim19
import Dim20
import Dim21
import Dim22
import Dim23
import Dim24
import Dim25
import Dim26
import Dim27
import Dim28
import Dim29
import Dim30
import Dim31
import Dim32
import Dim33
import Dim34
import Dim35
import Dim36
import Dim37
import Dim38
import Dim39
import Dim40
import Dim41

noncomputable section
namespace PlaneWave
open MeasureTheory Upper
set_option maxHeartbeats 2000000

theorem middle_done : middleAlgebra := by
  intro d lo hi
  interval_cases d
  · exact Projective.sound (by decide) (by decide) Projective.pass04
  · exact Projective.sound (by decide) (by decide) Projective.pass05
  · exact Projective.sound (by decide) (by decide) Projective.pass06
  · exact Projective.sound (by decide) (by decide) Projective.pass07
  · exact Projective.sound (by decide) (by decide) Projective.pass08
  · exact Projective.sound (by decide) (by decide) Projective.pass09
  · exact Projective.sound (by decide) (by decide) Projective.pass10
  · exact Projective.sound (by decide) (by decide) Projective.pass11
  · exact Projective.sound (by decide) (by decide) Projective.pass12
  · exact Projective.sound (by decide) (by decide) Projective.pass13
  · exact Projective.sound (by decide) (by decide) Projective.pass14
  · exact Projective.sound (by decide) (by decide) Projective.pass15
  · exact Projective.sound (by decide) (by decide) Projective.pass16
  · exact Projective.sound (by decide) (by decide) Projective.pass17
  · exact Projective.sound (by decide) (by decide) Projective.pass18
  · exact Projective.sound (by decide) (by decide) Projective.pass19
  · exact Projective.square_sound (by decide) (by decide) Projective.pass20
  · exact Projective.square_sound (by decide) (by decide) Projective.pass21
  · exact Projective.square_sound (by decide) (by decide) Projective.pass22
  · exact Projective.square_sound (by decide) (by decide) Projective.pass23
  · exact Projective.square_sound (by decide) (by decide) Projective.pass24
  · exact Projective.square_sound (by decide) (by decide) Projective.pass25
  · exact Projective.square_sound (by decide) (by decide) Projective.pass26
  · exact Projective.square_sound (by decide) (by decide) Projective.pass27
  · exact Projective.square_sound (by decide) (by decide) Projective.pass28
  · exact Projective.square_sound (by decide) (by decide) Projective.pass29
  · exact Projective.square_sound (by decide) (by decide) Projective.pass30
  · exact Projective.square_sound (by decide) (by decide) Projective.pass31
  · exact Projective.square_sound (by decide) (by decide) Projective.pass32
  · exact Projective.square_sound (by decide) (by decide) Projective.pass33
  · exact Projective.square_sound (by decide) (by decide) Projective.pass34
  · exact Projective.square_sound (by decide) (by decide) Projective.pass35
  · exact Projective.square_sound (by decide) (by decide) Projective.pass36
  · exact Projective.square_sound (by decide) (by decide) Projective.pass37
  · exact Projective.square_sound (by decide) (by decide) Projective.pass38
  · exact Projective.square_sound (by decide) (by decide) Projective.pass39
  · exact Projective.square_sound (by decide) (by decide) Projective.pass40
  · exact Projective.square_sound (by decide) (by decide) Projective.pass41

theorem count_all : CountingClaim := (lower_of_polynomials middle_done).1

theorem trace_lower : 3617/5000 ≤ traceConstant := (lower_of_polynomials middle_done).2

theorem trace_all {d : ℕ} (hd : 2 ≤ d) {Ω : Set (E d)} (a : Admissible Ω) :
    3617/5000 < bestRatio Ω :=
  pointwise_trace hd (lenses_of_polynomials middle_done d hd) a

theorem trace_of_upper (geo : ∀ d, 2 ≤ d → Nonempty (Stripes d))
    (rad : SoftRadial) (num : witnessBound) : TraceClaim :=
  ⟨trace_lower,ceiling_of_transfer (transfer_of_models geo rad) num⟩

end PlaneWave
