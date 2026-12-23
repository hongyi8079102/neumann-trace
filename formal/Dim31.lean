import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass31 : squareCheck 31 3840 ⟨15616,9,661295129917461,500000000000000,114⟩ ⟨110,2,7⟩ = true := by decide +kernel
end PlaneWave.Projective
