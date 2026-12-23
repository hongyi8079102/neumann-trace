import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass41 : squareCheck 41 4992 ⟨21248,10,6602671745635563,5000000000000000,149⟩ ⟨90,4,17⟩ = true := by decide +kernel
end PlaneWave.Projective
