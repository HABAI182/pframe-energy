module

public import PFrameEnergy.E6Dim6P5.Contact
public import PFrameEnergy.E6Dim6P5.ExactData
public import PFrameEnergy.E6Dim6P5.SlackData
public import PFrameEnergy.E6Dim6P5.Scales
public import PFrameEnergy.E6Dim6P5.ExactM

/-!
# Exact contact checks (generated)
-/

@[expose] public section

set_option maxRecDepth 100000

namespace PFrameEnergy.E6Dim6P5

open Chk

theorem ctm_4 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 4).take 1)
    ((Bm.drop 4).take 1) = true := by
  decide +kernel

theorem ctm_5 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 5).take 1)
    ((Bm.drop 5).take 1) = true := by
  decide +kernel

theorem ctm_6 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 6).take 1)
    ((Bm.drop 6).take 1) = true := by
  decide +kernel

theorem ctm_7 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 7).take 1)
    ((Bm.drop 7).take 1) = true := by
  decide +kernel

end PFrameEnergy.E6Dim6P5
