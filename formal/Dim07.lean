import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass07 : check 7 ⟨8192,9,6686996346369777,5000000000000000,29⟩ = true := by decide +kernel
end PlaneWave.Projective
