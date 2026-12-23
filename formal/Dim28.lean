import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass28 : squareCheck 28 3584 ⟨15616,10,661543477257541,500000000000000,104⟩ ⟨101,2,7⟩ = true := by decide +kernel
end PlaneWave.Projective
