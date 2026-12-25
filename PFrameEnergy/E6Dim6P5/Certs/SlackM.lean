module

public import PFrameEnergy.E6Dim6P5.Contact
public import PFrameEnergy.E6Dim6P5.ExactData
public import PFrameEnergy.E6Dim6P5.SlackData
public import PFrameEnergy.E6Dim6P5.ExactM

/-!
# The stored exact slack of sector `-1` is the slack of the certificate (generated)
-/

@[expose] public section

set_option maxRecDepth 100000

namespace PFrameEnergy.E6Dim6P5

open Chk

theorem eq_m : (fr3 (slackQ 6 den3 lcst true blocks) fun S => eq3 17 S Em) = true := by
  decide +kernel

theorem near_m : near3 sr 17 (3 * den3) Em Rm = true := by
  decide +kernel

end PFrameEnergy.E6Dim6P5
