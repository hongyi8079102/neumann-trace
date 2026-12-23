import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass08 : check 8 ⟨8192,9,3337896483725403,2500000000000000,33⟩ = true := by decide +kernel
end PlaneWave.Projective
