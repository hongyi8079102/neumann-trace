import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass18 : check 18 ⟨11008,9,13258957108262351,10000000000000000,69⟩ = true := by decide +kernel
end PlaneWave.Projective
