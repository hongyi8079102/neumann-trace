import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass26 : squareCheck 26 3456 ⟨14336,9,13234801894356413,10000000000000000,97⟩ ⟨135,1,3⟩ = true := by decide +kernel
end PlaneWave.Projective
