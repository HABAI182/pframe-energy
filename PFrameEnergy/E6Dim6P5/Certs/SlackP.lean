module

public import PFrameEnergy.E6Dim6P5.Contact
public import PFrameEnergy.E6Dim6P5.ExactData
public import PFrameEnergy.E6Dim6P5.SlackData
public import PFrameEnergy.E6Dim6P5.ExactP

/-!
# The stored exact slack of sector `1` is the slack of the certificate (generated)
-/

@[expose] public section

set_option maxRecDepth 100000

namespace PFrameEnergy.E6Dim6P5

open Chk

theorem eq_p : (fr3 (slackQ 6 den3 lcst false blocks) fun S => eq3 17 S Ep) = true := by
  decide +kernel

theorem near_p : near3 sr 17 (3 * den3) Ep Rp = true := by
  decide +kernel

end PFrameEnergy.E6Dim6P5
