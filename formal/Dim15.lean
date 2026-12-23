import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass15 : check 15 ⟨10240,9,13274369638322233,10000000000000000,59⟩ = true := by decide +kernel
end PlaneWave.Projective
