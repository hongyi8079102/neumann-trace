import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass27 : squareCheck 27 3456 ⟨13824,9,13232764637889109,10000000000000000,101⟩ ⟨124,1,3⟩ = true := by decide +kernel
end PlaneWave.Projective
