import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass21 : squareCheck 21 3072 ⟨11520,9,827988071959461,625000000000000,80⟩ ⟨133,1,2⟩ = true := by decide +kernel
end PlaneWave.Projective
