import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass32 : squareCheck 32 3968 ⟨17152,10,6612224874196511,5000000000000000,118⟩ ⟨140,2,7⟩ = true := by decide +kernel
end PlaneWave.Projective
