import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass34 : squareCheck 34 4480 ⟨18688,10,3303259541251401,2500000000000000,125⟩ ⟨101,1,4⟩ = true := by decide +kernel
end PlaneWave.Projective
