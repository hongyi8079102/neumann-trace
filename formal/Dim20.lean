import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass20 : squareCheck 20 3072 ⟨12032,9,828197857274121,625000000000000,76⟩ ⟨151,1,2⟩ = true := by decide +kernel
end PlaneWave.Projective
