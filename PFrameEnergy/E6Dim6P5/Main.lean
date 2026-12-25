module

public import PFrameEnergy.E6Dim6P5.Kernel
public import PFrameEnergy.E6Dim6P5.Attain
public import PFrameEnergy.E6Dim6P5.Certs.Cover

/-!
# The sharp lower bound for the `5`-frame energy on `S⁵` and its attainment by `E₆ + E₆*`
-/

@[expose] public section

open MeasureTheory

namespace PFrameEnergy.E6Dim6P5

open Chk

/-- **Lower bound.** Every Borel probability measure on `S⁵` has `5`-frame energy at least
`(7661 + 2538 √6) / 326628`. -/
theorem e6_p5_lower_bound (μ : ProbabilityMeasure (Sp 6)) :
    E6_p5_bound ≤ pFrameEnergy 6 5 μ :=
  energy_bound (n := 5) (blocks_kerSOS root) den3_pos blocks_symm
    (fun neg _ _ _ h0 h1 h2 h3 h4 => by
      cases neg
      · exact sector_p h0 h1 h2 h3 h4
      · exact sector_m h0 h1 h2 h3 h4) bound_eq μ

/-- **Attainment.** The weighted measure on the 63 lines of `E₆ + E₆*` has energy equal to the
bound. -/
theorem e6_p5_attained : pFrameEnergy 6 5 E6_p5_measure = E6_p5_bound := e6_energy

/-- `E₆ + E₆*` minimises the `5`-frame energy among all probability measures on `S⁵`. -/
theorem e6_p5_isLeast :
    IsLeast (Set.range fun μ : ProbabilityMeasure (Sp 6) => pFrameEnergy 6 5 μ) E6_p5_bound :=
  ⟨⟨E6_p5_measure, e6_p5_attained⟩, by rintro _ ⟨μ, rfl⟩; exact e6_p5_lower_bound μ⟩

end PFrameEnergy.E6Dim6P5
