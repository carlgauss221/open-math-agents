import Erdos1052Z11TwelvePrefixTraversal
import Erdos1052Z11TwelvePrefixHeads
import Erdos1052Z11TwelvePrefixTablesData

namespace OMA.Erdos1052Z11TwelvePrefixStages

open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11TenPrefixTables (fourthBlocks)
open OMA.Erdos1052Z11TenPrefixTraversal (Stage initialUsed)
open OMA.Erdos1052Z11TwelvePrefixTraversal (checkTwelveTail)
open OMA.Erdos1052Z11TwelveRoundedBounds (initialRound)
open OMA.Erdos1052Z11TwelvePrefixHeads (twelvePrefixHeads)
open OMA.Erdos1052Z11TwelvePrefixTables
  (twelveFifthBlocks twelveSixthBlocks twelveSeventhBlocks twelveEighthBlocks twelveNinthBlocks)

def stageFour (b : ℕ) : Stage := ⟨8, 4700000000000000000000, fourthBlocks b⟩
def stageFive (b : ℕ) : Stage := ⟨7, 134000000000000000000000, twelveFifthBlocks b⟩
def stageSix (b : ℕ) : Stage := ⟨6, 2340000000000000000000000, twelveSixthBlocks b⟩
def stageSeven (b : ℕ) : Stage := ⟨5, 134000000000000000000000000, twelveSeventhBlocks b⟩
def stageEight (b : ℕ) : Stage := ⟨4, 1000000000000000000000000000, twelveEighthBlocks b⟩
def stageNine (b : ℕ) : Stage := ⟨3, 13400000000000000000000000000, twelveNinthBlocks b⟩

def stages (b : ℕ) : List Stage :=
  [stageFour b, stageFive b, stageSix b, stageSeven b, stageEight b, stageNine b]

theorem stage_blocks_sorted {b : ℕ} (hb : b ∈ partners) {stage : Stage} (hMem : stage ∈ stages b) :
    stage.blocks.Pairwise (fun a b => a.lower ≤ b.lower) := by
  have h : ∀ b ∈ partners, (stages b).all
      (fun stage => decide (stage.blocks.Pairwise (fun a b => a.lower ≤ b.lower))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (h b hb) stage hMem)

def headCheck (b : ℕ) (head : ℕ × ℕ × ℕ) : Bool :=
  let p := head.1
  let q := head.2.1
  let r := head.2.2
  checkTwelveTail (stages b) (initialRound (prefixProducts b [p,q,r])) r [r,q,p] (initialUsed b [r,q,p])

def headAt (b i : ℕ) : Bool := headCheck b ((twelvePrefixHeads b)[i]?.getD (0,0,0))

theorem head_at_index (b : ℕ) (i : Fin (twelvePrefixHeads b).length) :
    headAt b i.val = headCheck b ((twelvePrefixHeads b).get i) := by
  unfold headAt
  rw [List.getElem?_eq_getElem i.isLt]
  rfl

theorem check_in_slice {b start len : ℕ}
    (h : (List.range len).all (fun j => headAt b (start + j)) = true)
    (i : ℕ) (hi : start ≤ i) (hiHi : i < start + len) : headAt b i = true := by
  have hIndex : i - start < len := by omega
  have hCell := List.all_eq_true.mp h (i - start) (List.mem_range.mpr hIndex)
  simpa only [Nat.add_sub_of_le hi] using hCell

end OMA.Erdos1052Z11TwelvePrefixStages
