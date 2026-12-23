import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass37 : squareCheck 37 4736 ⟨18688,10,13209389961933741,10000000000000000,135⟩ ⟨101,1,4⟩ = true := by decide +kernel
end PlaneWave.Projective
