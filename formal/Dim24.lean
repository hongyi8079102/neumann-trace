import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass24 : squareCheck 24 3328 ⟨13568,9,2647874405658913,2000000000000000,90⟩ ⟨117,1,3⟩ = true := by decide +kernel
end PlaneWave.Projective
