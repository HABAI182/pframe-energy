module

public import PFrameEnergy.Main
public import PFrameEnergy.E6Dim6P5.Main

/-!
# Explicit point-mass measure expansions for `E₇ + E₇*` (`p = 5`) and `E₆ + E₆*` (`p = 5`)

This standalone audit module exports the explicit weighted sums of Dirac point masses for both
attaining probability measures without modifying any certified proof shard.
-/

@[expose] public section

open MeasureTheory

namespace PFrameEnergy

/-- Explicit point-mass expansion of `E7_p5_measure` over the 63 root lines of `E₇` and the
28 minimal lines of `E₇*`. -/
theorem E7_p5_measure_eq_sum :
    (E7_p5_measure : Measure (Sp 7)) =
      (∑ i : Fin 63,
          ENNReal.ofReal ((7 / 11 + 2 * √3 / 33) / 63) • Measure.dirac (e7Point (Sum.inl i))) +
      (∑ j : Fin 28,
          ENNReal.ofReal ((4 / 11 - 2 * √3 / 33) / 28) • Measure.dirac (e7Point (Sum.inr j))) := by
  dsimp only [E7_p5_measure, atomicMeasure, ProbabilityMeasure.coe_mk]
  rw [Fintype.sum_sum_type]
  simp only [e7Weight, Sum.elim_inl, Sum.elim_inr]

/-- Explicit point-mass expansion of `E6_p5_measure` over the 36 root lines of `E₆` and the
27 minimal lines of `E₆*`. -/
theorem E6_p5_measure_eq_sum :
    (E6Dim6P5.E6_p5_measure : Measure (Sp 6)) =
      (∑ i : Fin 36,
          ENNReal.ofReal ((5107 + 189 * √6) / 9073 / 36) •
            Measure.dirac (E6Dim6P5.e6Point (Sum.inl i))) +
      (∑ j : Fin 27,
          ENNReal.ofReal ((3966 - 189 * √6) / 9073 / 27) •
            Measure.dirac (E6Dim6P5.e6Point (Sum.inr j))) := by
  dsimp only [E6Dim6P5.E6_p5_measure, atomicMeasure, ProbabilityMeasure.coe_mk]
  rw [Fintype.sum_sum_type]
  simp only [E6Dim6P5.e6Weight, Sum.elim_inl, Sum.elim_inr]

end PFrameEnergy
