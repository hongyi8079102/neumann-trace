import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass23 : squareCheck 23 3200 ⟨12544,9,3310486691009551,2500000000000000,87⟩ ⟨94,1,3⟩ = true := by decide +kernel
end PlaneWave.Projective
