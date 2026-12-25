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

theorem ctm_0 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 0).take 1)
    ((Bm.drop 0).take 1) = true := by
  decide +kernel

theorem ctm_1 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 1).take 1)
    ((Bm.drop 1).take 1) = true := by
  decide +kernel

theorem ctm_2 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 2).take 1)
    ((Bm.drop 2).take 1) = true := by
  decide +kernel

theorem ctm_3 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 3).take 1)
    ((Bm.drop 3).take 1) = true := by
  decide +kernel

end PFrameEnergy.E6Dim6P5
