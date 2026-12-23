import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass14 : check 14 ⟨10240,9,13280905633544367,10000000000000000,55⟩ = true := by decide +kernel
end PlaneWave.Projective
