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

theorem ctp_12 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 12).take 1)
    ((Bp.drop 12).take 1) = true := by
  decide +kernel

theorem ctp_13 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 13).take 1)
    ((Bp.drop 13).take 1) = true := by
  decide +kernel

theorem ctp_14 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 14).take 1)
    ((Bp.drop 14).take 1) = true := by
  decide +kernel

theorem ctp_15 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 15).take 1)
    ((Bp.drop 15).take 1) = true := by
  decide +kernel

theorem ctp_16 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 16).take 1)
    ((Bp.drop 16).take 1) = true := by
  decide +kernel

theorem ctp_17 : ctsOKs 6 sr 4 16 false Ep (((ctsp.zip ksp).drop 17).take 1)
    ((Bp.drop 17).take 1) = true := by
  decide +kernel

end PFrameEnergy.E6Dim6P5
