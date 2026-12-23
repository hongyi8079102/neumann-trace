import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass40 : squareCheck 40 4992 ⟨22528,10,13206280421893807,10000000000000000,145⟩ ⟨105,5,21⟩ = true := by decide +kernel
end PlaneWave.Projective
