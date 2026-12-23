import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass09 : check 9 ⟨10240,9,1666720207525107,1250000000000000,37⟩ = true := by decide +kernel
end PlaneWave.Projective
