import Erdos1052Z11NearHeavyPrefixHeadsAt2446ComputedCoverage
import Erdos1052Z11NearHeavyPrefixHeadsAt2446Data
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private nearHighHeadProfile from Erdos1052Z11NearHeavyPrefixHeadsAt2446Data

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

/-- Decode only the rows for the given pair of first and second primes. -/
def decodedHighRowsAtSecond (b c p q : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  let profile := nearHighHeadProfile b c
  match profile.2.find? (fun group => group.1 == p) with
  | none => []
  | some group =>
    (group.2.filter fun row => profile.1[row.1]! == q).flatMap fun row =>
      row.2.2.map fun s => (p, profile.1[row.1]!, profile.1[row.2.1]!, profile.1[s]!)

theorem near_high_head_mem_of_decoded {b c p q : ℕ} {row : ℕ × ℕ × ℕ × ℕ}
    (hMem : row ∈ decodedHighRowsAtSecond b c p q) : row ∈ nearHighHeadRows b c p := by
  simp only [decodedHighRowsAtSecond] at hMem
  split at hMem
  · exact (List.not_mem_nil hMem).elim
  · rename_i group hFind
    have hGroup := List.mem_of_find?_eq_some hFind
    have hTest : (group.1 == p) = true := List.find?_some (p := fun (g : ℕ × List (ℕ × ℕ × List ℕ)) => g.1 == p) hFind
    have hKey : group.1 = p := beq_iff_eq.mp hTest
    obtain ⟨r, hR, hRow⟩ := List.mem_flatMap.mp hMem
    unfold nearHighHeadRows
    apply List.mem_flatMap.mpr
    refine ⟨group, hGroup, ?_⟩
    rw [if_pos hKey]
    exact List.mem_flatMap.mpr ⟨r, (List.mem_filter.mp hR).1, hRow⟩

/-- The lists computed and decoded for one pair agree. -/
def nearHeadPairBridge (b c p q : ℕ) : Bool :=
  computedHighRowsAtSecond b c p q == decodedHighRowsAtSecond b c p q

def nearHeadSecondChoices (b c p : ℕ) : List ℕ :=
  (exactSecondChoicesAt2446 b c p).insertionSort (· ≤ ·)

/-- Check consecutive second-prime positions for fixed `b`, `c` and `p`. -/
def nearHeadBridgeRange (b c p start count : ℕ) : Bool :=
  let qs := nearHeadSecondChoices b c p
  (List.range' start count).all fun i =>
    match qs[i]? with
    | none => true
    | some q => nearHeadPairBridge b c p q

theorem near_head_bridge_range_append {b c p start m n : ℕ}
    (hFirst : nearHeadBridgeRange b c p start m = true)
    (hSecond : nearHeadBridgeRange b c p (start + m) n = true) :
    nearHeadBridgeRange b c p start (m + n) = true := by
  unfold nearHeadBridgeRange at *
  rw [← List.range'_append_1, List.all_append, hFirst, hSecond]
  rfl

theorem near_head_pair_eq_of_range {b c p q count : ℕ}
    (hSize : (nearHeadSecondChoices b c p).length ≤ count)
    (hCheck : nearHeadBridgeRange b c p 0 count = true)
    (hq : q ∈ exactSecondChoicesAt2446 b c p) :
    computedHighRowsAtSecond b c p q = decodedHighRowsAtSecond b c p q := by
  have hq' : q ∈ nearHeadSecondChoices b c p :=
    (List.mem_insertionSort (· ≤ ·)).mpr hq
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hq'
  have hi' : i < count := hi.trans_le hSize
  have hIndex : i ∈ List.range' 0 count :=
    List.mem_range'_1.mpr ⟨Nat.zero_le _, by simpa only [Nat.zero_add] using hi'⟩
  have hOk := List.all_eq_true.mp hCheck i hIndex
  rw [List.getElem?_eq_getElem hi, hAt] at hOk
  exact beq_iff_eq.mp hOk

end OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
