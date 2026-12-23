import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass05 : check 5 ⟨8192,9,13441886099579661,10000000000000000,22⟩ = true := by decide +kernel
end PlaneWave.Projective
