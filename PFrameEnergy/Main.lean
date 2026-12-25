module

public import PFrameEnergy.Kernel
public import PFrameEnergy.Attain
public import PFrameEnergy.Certs.Cover

/-!
# The sharp lower bound for the `5`-frame energy on `S⁶` and its attainment by `E₇ + E₇*`
-/

@[expose] public section

open MeasureTheory

namespace PFrameEnergy

open Chk

/-- **Lower bound.** Every Borel probability measure on `S⁶` has `5`-frame energy at least
`(36 + 16 √3) / 2079`. -/
theorem e7_p5_lower_bound (μ : ProbabilityMeasure (Sp 7)) : E7_p5_bound ≤ pFrameEnergy 7 5 μ :=
  energy_bound (n := 6) (blocks_kerSOS root) den3_pos blocks_symm
    (fun neg _ _ _ h0 h1 h2 h3 h4 => by
      cases neg
      · exact sector_p h0 h1 h2 h3 h4
      · exact sector_m h0 h1 h2 h3 h4) bound_eq μ

/-- **Attainment.** The weighted measure on the 91 lines of `E₇ + E₇*` has energy equal to the
bound. -/
theorem e7_p5_attained : pFrameEnergy 7 5 E7_p5_measure = E7_p5_bound := e7_energy

/-- `E₇ + E₇*` minimises the `5`-frame energy among all probability measures on `S⁶`. -/
theorem e7_p5_isLeast :
    IsLeast (Set.range fun μ : ProbabilityMeasure (Sp 7) => pFrameEnergy 7 5 μ) E7_p5_bound :=
  ⟨⟨E7_p5_measure, e7_p5_attained⟩, by rintro _ ⟨μ, rfl⟩; exact e7_p5_lower_bound μ⟩

end PFrameEnergy
