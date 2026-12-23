import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass04 : check 4 ⟨8192,9,13496630625000001,10000000000000000,18⟩ = true := by decide +kernel
end PlaneWave.Projective
