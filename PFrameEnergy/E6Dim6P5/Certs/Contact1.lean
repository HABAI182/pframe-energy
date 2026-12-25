module

public import PFrameEnergy.E6Dim6P5.Contact
public import PFrameEnergy.E6Dim6P5.ExactData
public import PFrameEnergy.E6Dim6P5.SlackData
public import PFrameEnergy.E6Dim6P5.Scales
public import PFrameEnergy.E6Dim6P5.ExactP

/-!
# Exact contact checks (generated)
-/

@[expose] public section

set_option maxRecDepth 100000

namespace PFrameEnergy.E6Dim6P5

open Chk

theorem ctp_0 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 0).take 1)
    ((Bp.drop 0).take 1) = true := by
  decide +kernel

theorem ctp_1 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 1).take 1)
    ((Bp.drop 1).take 1) = true := by
  decide +kernel

theorem ctp_2 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 2).take 1)
    ((Bp.drop 2).take 1) = true := by
  decide +kernel

theorem ctp_3 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 3).take 1)
    ((Bp.drop 3).take 1) = true := by
  decide +kernel

theorem ctp_4 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 4).take 1)
    ((Bp.drop 4).take 1) = true := by
  decide +kernel

theorem ctp_5 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 5).take 1)
    ((Bp.drop 5).take 1) = true := by
  decide +kernel

end PFrameEnergy.E6Dim6P5
