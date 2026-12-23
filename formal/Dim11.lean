import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass11 : check 11 ⟨10240,9,6653605837075427,5000000000000000,44⟩ = true := by decide +kernel
end PlaneWave.Projective
