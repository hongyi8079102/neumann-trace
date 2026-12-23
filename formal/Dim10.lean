import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass10 : check 10 ⟨10240,9,13319250917292991,10000000000000000,41⟩ = true := by decide +kernel
end PlaneWave.Projective
