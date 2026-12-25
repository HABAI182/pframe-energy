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

theorem ctp_6 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 6).take 1)
    ((Bp.drop 6).take 1) = true := by
  decide +kernel

theorem ctp_7 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 7).take 1)
    ((Bp.drop 7).take 1) = true := by
  decide +kernel

theorem ctp_8 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 8).take 1)
    ((Bp.drop 8).take 1) = true := by
  decide +kernel

theorem ctp_9 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 9).take 1)
    ((Bp.drop 9).take 1) = true := by
  decide +kernel

theorem ctp_10 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 10).take 1)
    ((Bp.drop 10).take 1) = true := by
  decide +kernel

theorem ctp_11 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 11).take 1)
    ((Bp.drop 11).take 1) = true := by
  decide +kernel

end PFrameEnergy.E6Dim6P5
