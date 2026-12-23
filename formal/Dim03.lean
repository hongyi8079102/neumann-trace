import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass03 : check 3 ⟨7168,8,424330056565649,312500000000000,13⟩ = true := by decide +kernel
end PlaneWave.Projective
