import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass13 : check 13 ⟨10240,9,2657679107186903,2000000000000000,51⟩ = true := by decide +kernel
end PlaneWave.Projective
