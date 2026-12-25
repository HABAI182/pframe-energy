module

public import PFrameEnergy.Statement

/-!
# The sharp constant for the `5`-frame energy on `S⁵`
-/

@[expose] public section

namespace PFrameEnergy.E6Dim6P5

/-- The sharp constant for `m = 6`, `p = 5`. -/
noncomputable def E6_p5_bound : ℝ := (7661 + 2538 * √6) / 326628

end PFrameEnergy.E6Dim6P5
