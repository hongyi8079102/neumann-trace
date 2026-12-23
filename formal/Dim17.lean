import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass17 : check 17 ⟨10240,9,828969609633433,625000000000000,66⟩ = true := by decide +kernel
end PlaneWave.Projective
