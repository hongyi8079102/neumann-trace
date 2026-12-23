import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass02 : check 2 ⟨7168,8,13710000000000001,10000000000000000,8⟩ = true := by decide +kernel
end PlaneWave.Projective
