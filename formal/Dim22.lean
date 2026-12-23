import SquareTest
namespace PlaneWave.Projective
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pass22 : squareCheck 22 3200 ⟨12800,9,13244748664311983,10000000000000000,83⟩ ⟨157,1,2⟩ = true := by decide +kernel
end PlaneWave.Projective
