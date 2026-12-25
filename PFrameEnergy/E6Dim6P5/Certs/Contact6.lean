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

theorem ctm_8 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 8).take 1)
    ((Bm.drop 8).take 1) = true := by
  decide +kernel

theorem ctm_9 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 9).take 1)
    ((Bm.drop 9).take 1) = true := by
  decide +kernel

theorem ctm_10 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 10).take 1)
    ((Bm.drop 10).take 1) = true := by
  decide +kernel

theorem ctm_11 : ctsOKs 6 sr 4 16 true Em (((ctsm.zip ksm).drop 11).take 1)
    ((Bm.drop 11).take 1) = true := by
  decide +kernel

end PFrameEnergy.E6Dim6P5
