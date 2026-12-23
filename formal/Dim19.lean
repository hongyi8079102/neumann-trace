import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass19 : check 19 ⟨10752,9,3313715864333097,2500000000000000,73⟩ = true := by decide +kernel
end PlaneWave.Projective
