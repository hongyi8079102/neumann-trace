import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass35 : squareCheck 35 4480 ⟨17920,10,2642350770190023,2000000000000000,128⟩ ⟨89,1,4⟩ = true := by decide +kernel
end PlaneWave.Projective
