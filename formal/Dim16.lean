import SignTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass16 : check 16 ⟨11264,9,3317154129070567,2500000000000000,62⟩ = true := by decide +kernel
end PlaneWave.Projective
