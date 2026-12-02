import Erdos1052Z11NearOneParentPrimeSeedRowsZeroSupport

namespace OMA.Erdos1052Z11NearOneParentPrimeSeedRows

open OMA.Erdos1052Z11NearOneParentPrimeSeedRowsData

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

private theorem zero_multiplier_11_block_0000 :
    zeroSeedRowBlock 54875873534 0 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0064 :
    zeroSeedRowBlock 54875873534 64 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0128 :
    zeroSeedRowBlock 54875873534 128 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0192 :
    zeroSeedRowBlock 54875873534 192 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0256 :
    zeroSeedRowBlock 54875873534 256 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0320 :
    zeroSeedRowBlock 54875873534 320 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0384 :
    zeroSeedRowBlock 54875873534 384 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0448 :
    zeroSeedRowBlock 54875873534 448 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0512 :
    zeroSeedRowBlock 54875873534 512 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0576 :
    zeroSeedRowBlock 54875873534 576 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0640 :
    zeroSeedRowBlock 54875873534 640 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0704 :
    zeroSeedRowBlock 54875873534 704 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0768 :
    zeroSeedRowBlock 54875873534 768 64 = true := by decide +kernel

private theorem zero_multiplier_11_block_0832 :
    zeroSeedRowBlock 54875873534 832 61 = true := by decide +kernel

private theorem zero_multiplier_11_tail_end :
    zeroSeedRowTail 54875873534 893 = true := by decide +kernel

private theorem zero_multiplier_11_checked :
    oneParentPrimeSeedMultiplierCheck 54875873534 = true := by
  apply zero_seed_row_multiplier_of_tail
  have hTail832 : zeroSeedRowTail 54875873534 832 = true :=
    zero_seed_row_tail_of_block (count := 61) zero_multiplier_11_block_0832 zero_multiplier_11_tail_end
  have hTail768 : zeroSeedRowTail 54875873534 768 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0768 hTail832
  have hTail704 : zeroSeedRowTail 54875873534 704 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0704 hTail768
  have hTail640 : zeroSeedRowTail 54875873534 640 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0640 hTail704
  have hTail576 : zeroSeedRowTail 54875873534 576 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0576 hTail640
  have hTail512 : zeroSeedRowTail 54875873534 512 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0512 hTail576
  have hTail448 : zeroSeedRowTail 54875873534 448 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0448 hTail512
  have hTail384 : zeroSeedRowTail 54875873534 384 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0384 hTail448
  have hTail320 : zeroSeedRowTail 54875873534 320 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0320 hTail384
  have hTail256 : zeroSeedRowTail 54875873534 256 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0256 hTail320
  have hTail192 : zeroSeedRowTail 54875873534 192 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0192 hTail256
  have hTail128 : zeroSeedRowTail 54875873534 128 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0128 hTail192
  have hTail64 : zeroSeedRowTail 54875873534 64 = true :=
    zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0064 hTail128
  exact zero_seed_row_tail_of_block (count := 64) zero_multiplier_11_block_0000 hTail64

def zeroSeedRowPart06 : List ℕ :=
  [54875873534]

theorem zero_seed_row_part_06_checked :
    zeroSeedRowPart06.all oneParentPrimeSeedMultiplierCheck = true := by
  simp only [zeroSeedRowPart06, List.all_cons, List.all_nil, Bool.true_and,
    zero_multiplier_11_checked]

end OMA.Erdos1052Z11NearOneParentPrimeSeedRows
