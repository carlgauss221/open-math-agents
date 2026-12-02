import Erdos1052Z11SingleElevenObstructionCheck
import Erdos1052Z11NearElevenSmallDivisorBlocks

namespace OMA.Erdos1052Z11SingleElevenObstructionData

open OMA.Erdos1052Z11NearElevenSmallDivisorBlocks (DivisorBlock)

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def rows_121238 : List (ℕ × ℕ) :=
  [(121283, 10726619), (121327, 2265903053), (121403, 10280406041), (121487, 70249),
   (121493, 67273), (121507, 37879), (121547, 7662143), (121607, 8506031),
   (121789, 111632771713), (121843, 288907), (121949, 1678018241), (121951, 23873),
   (121967, 7136045237), (121997, 704309), (122011, 18318243497), (122027, 2803579),
   (122033, 97387703453), (122039, 95000039161), (122041, 2075673329), (122147, 2747321),
   (122149, 2621929), (122209, 82472499233), (122231, 95213), (122263, 3868441)]

private def block_121238_122299 : DivisorBlock 121238 122299 24 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_121238 (by decide +kernel) (by decide +kernel) (by decide +kernel)

private def rows_122299 : List (ℕ × ℕ) :=
  [(122299, 6537053), (122387, 3258431489), (122501, 494939), (122597, 43691),
   (122663, 1422103), (122891, 40583), (123091, 3288006793), (123127, 32507),
   (123229, 875741), (123307, 42227), (123397, 859799), (123619, 5547031769),
   (123757, 27647), (123941, 38422701529), (123979, 21566395009), (124139, 306263),
   (124291, 21317), (124643, 89477), (124739, 4234301)]

private def block_122299_124934 : DivisorBlock 122299 124934 19 singleElevenObstructionRowCheck :=
  DivisorBlock.ofChecks rows_122299 (by decide +kernel) (by decide +kernel) (by decide +kernel)

def singleElevenObstructionsPart05 : DivisorBlock 121238 124934 43 singleElevenObstructionRowCheck :=
  DivisorBlock.append (lo := 121238) (mid := 122299) (hi := 124934)
    (m := 24) (n := 19) (check := singleElevenObstructionRowCheck) block_121238_122299 block_122299_124934 (by decide) (by decide)

#print axioms singleElevenObstructionsPart05

end OMA.Erdos1052Z11SingleElevenObstructionData
