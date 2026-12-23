import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass36 : squareCheck 36 4608 ⟨19200,10,13210539645444859,10000000000000000,132⟩ ⟨106,1,4⟩ = true := by decide +kernel
end PlaneWave.Projective
