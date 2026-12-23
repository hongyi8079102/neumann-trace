import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass30 : squareCheck 30 3712 ⟨16128,10,6613725117684961,5000000000000000,111⟩ ⟨111,2,7⟩ = true := by decide +kernel
end PlaneWave.Projective
