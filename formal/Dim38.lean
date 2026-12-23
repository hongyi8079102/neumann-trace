import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass38 : squareCheck 38 4864 ⟨19968,10,6604149895946227,5000000000000000,139⟩ ⟨127,1,4⟩ = true := by decide +kernel
end PlaneWave.Projective
