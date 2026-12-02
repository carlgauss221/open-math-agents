import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_66_block_0000 :
    zeroSeedRowBlock 32480690174 0 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0064 :
    zeroSeedRowBlock 32480690174 64 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0128 :
    zeroSeedRowBlock 32480690174 128 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0192 :
    zeroSeedRowBlock 32480690174 192 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0256 :
    zeroSeedRowBlock 32480690174 256 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0320 :
    zeroSeedRowBlock 32480690174 320 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0384 :
    zeroSeedRowBlock 32480690174 384 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0448 :
    zeroSeedRowBlock 32480690174 448 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0512 :
    zeroSeedRowBlock 32480690174 512 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0576 :
    zeroSeedRowBlock 32480690174 576 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0640 :
    zeroSeedRowBlock 32480690174 640 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0704 :
    zeroSeedRowBlock 32480690174 704 64 = true := by decide +kernel

private theorem zero_multiplier_66_block_0768 :
    zeroSeedRowBlock 32480690174 768 20 = true := by decide +kernel

private theorem zero_multiplier_66_tail_end :
    zeroSeedRowTail 32480690174 788 = true := by decide +kernel

private theorem zero_multiplier_66_checked :
    oneParentPrimeSeedMultiplierCheck 32480690174 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail768 : zeroSeedRowTail 32480690174 768 = true :=
    zero_seed_row_tail_of_block (count := 20) zero_multiplier_66_block_0768 zero_multiplier_66_tail_end
  have hTail704 : zeroSeedRowTail 32480690174 704 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0704 hTail768
  have hTail640 : zeroSeedRowTail 32480690174 640 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0640 hTail704
  have hTail576 : zeroSeedRowTail 32480690174 576 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0576 hTail640
  have hTail512 : zeroSeedRowTail 32480690174 512 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0512 hTail576
  have hTail448 : zeroSeedRowTail 32480690174 448 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0448 hTail512
  have hTail384 : zeroSeedRowTail 32480690174 384 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0384 hTail448
  have hTail320 : zeroSeedRowTail 32480690174 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 32480690174 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 32480690174 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 32480690174 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 32480690174 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_66_block_0000 hTail64

def zeroSeedRowPart15 : List ℕ :=
  [32480690174]

theorem zero_seed_row_part_15_checked :
    zeroSeedRowPart15.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart15, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_66_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
