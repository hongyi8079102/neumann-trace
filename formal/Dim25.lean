import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass25 : squareCheck 25 3328 ⟨13312,9,330924948109941,250000000000000,94⟩ ⟨111,1,3⟩ = true := by decide +kernel
end PlaneWave.Projective
