import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
namespace SP24
open Real
def phi (u : ℝ) := 2 * exp (-(u^2)/6) - exp (-2*u^2/3)
end SP24
