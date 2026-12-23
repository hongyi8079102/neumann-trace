import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass33 : squareCheck 33 4352 ⟨17408,9,13214398838032669,10000000000000000,121⟩ ⟨126,2,7⟩ = true := by decide +kernel
end PlaneWave.Projective
