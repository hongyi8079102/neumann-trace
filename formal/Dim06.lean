import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass06 : check 6 ⟨8192,9,13402982352085049,10000000000000000,26⟩ = true := by decide +kernel
end PlaneWave.Projective
