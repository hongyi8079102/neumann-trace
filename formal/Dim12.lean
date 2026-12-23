import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass12 : check 12 ⟨10240,9,13297063943368857,10000000000000000,48⟩ = true := by decide +kernel
end PlaneWave.Projective
