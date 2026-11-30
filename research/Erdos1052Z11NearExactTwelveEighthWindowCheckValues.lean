import Erdos1052Z11NearExactTwelveEighthWindowTypes
import Erdos1052Z11NearExactTwelveSeventhCoreWindows
import Erdos1052Z11NearExactTwelveSeventhSourceCacheData
import Erdos1052Z11NearExactTwelveSeventhCandidateCases

namespace OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTwelveEighthTraversal (EighthWindowBlock EighthWindowTail)
open OMA.Erdos1052Z11NearExactTwelveSeventhCoreWindows
  (seventhCoreWindowOK)
open OMA.Erdos1052Z11NearExactTwelveSeventhSourceCache
  (seventhSourceCacheAt)
open OMA.Erdos1052Z11NearExactTwelveSeventhCandidateCases
  (nearExactTwelveSeventhCandidates seventhUsedFactors)

/-- The index range in the ordered core catalog, any previously supplied
factors used in the check, and three source indices for the last choices. -/
structure EighthTailCheck where
  coreStart : ℕ
  coreStop : ℕ
  usedFactors : List ℕ
  tailSourceIndices : List ℕ

structure EighthBlockCheck where
  prefixSourceIndices : List ℕ
  tails : List EighthTailCheck

/-- Run a Boolean test on aligned lists and require equal lengths. -/
def checkPaired {α β : Type} (test : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => test a b && checkPaired test as bs
  | _, _ => false

theorem exists_paired_of_check {α β : Type} {test : α → β → Bool} {as : List α} {bs : List β}
    (hCheck : checkPaired test as bs = true) {a : α} (ha : a ∈ as) :
    ∃ b ∈ bs, test a b = true := by
  induction as generalizing bs with
  | nil => simp at ha
  | cons x xs ih =>
    cases bs with
    | nil => simp [checkPaired] at hCheck
    | cons y ys =>
      obtain ⟨hHead,hTail⟩ : test x y = true ∧ checkPaired test xs ys = true := by
        simpa only [checkPaired, Bool.and_eq_true] using hCheck
      rcases List.mem_cons.mp ha with rfl | hInner
      · exact ⟨y,List.mem_cons_self,hHead⟩
      · obtain ⟨z,hZ,hProof⟩ := ih hTail hInner
        exact ⟨z,List.mem_cons_of_mem _ hZ,hProof⟩

def sourceCacheWindowOK (b c lo hi d index : ℕ) : Bool :=
  match seventhSourceCacheAt b c index with
  | none => false
  | some (key, values) => decide (key = d) &&
      values.all (fun x => decide (x ≤ lo ∨ hi < x))

def eighthWindowCheck (b c : ℕ) (block : EighthWindowBlock) (tail : EighthWindowTail)
    (prefixIndices : List ℕ) (cert : EighthTailCheck) : Bool :=
  let xs := [block.p,block.q,block.r,tail.s,tail.t,tail.u]
  seventhCoreWindowOK b c cert.usedFactors cert.coreStart cert.coreStop tail.lo tail.hi &&
  cert.usedFactors.all (fun d => decide (d ∈ seventhUsedFactors b c xs.toFinset)) &&
  checkPaired (sourceCacheWindowOK b c tail.lo tail.hi) xs
    (prefixIndices ++ cert.tailSourceIndices)

def eighthWindowBlockCheck (b c : ℕ) (block : EighthWindowBlock) (cert : EighthBlockCheck) : Bool :=
  checkPaired (fun tail => eighthWindowCheck b c block tail cert.prefixSourceIndices)
    block.tails cert.tails

end OMA.Erdos1052Z11NearExactTwelveEighthWindowChecks
