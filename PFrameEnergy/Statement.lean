module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The `p`-frame energy on the unit sphere and the `E₇ + E₇*` bound at `p = 5`
-/

@[expose] public section

open MeasureTheory

namespace PFrameEnergy

/-- The unit sphere of `ℝ^m`. -/
noncomputable abbrev Sp (m : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1

/-- The `p`-frame energy `∬ |⟨x, y⟩|^p dμ(x) dμ(y)`. -/
noncomputable def pFrameEnergy (m : ℕ) (p : ℝ) (μ : ProbabilityMeasure (Sp m)) : ℝ :=
  ∫ x : Sp m, ∫ y : Sp m,
    |inner ℝ (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m))| ^ p
      ∂(μ : Measure (Sp m)) ∂(μ : Measure (Sp m))

/-- The sharp constant for `m = 7`, `p = 5`. -/
noncomputable def E7_p5_bound : ℝ := (36 + 16 * √3) / 2079

end PFrameEnergy
