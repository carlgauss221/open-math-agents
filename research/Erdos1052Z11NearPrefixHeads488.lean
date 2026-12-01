import Erdos1052Z11NearHeavyPrefixHeadsAt2446ComputedCoverage
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearPrefixRankData488

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidateList nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearThirdCandidates (nearThirdCandidates)
open OMA.Erdos1052Z11NearFourthExterior (nearFourthCandidates)
open OMA.Erdos1052Z11NearHeavyPrefixHeadsAt2446
  (exactSecondChoicesAt2446 exactThirdChoicesAt2446 exactFourthChoicesAt2446)
open private exact_second_mem exact_third_mem exact_fourth_mem
  from Erdos1052Z11NearHeavyPrefixHeadsAt2446ComputedCoverage

/-- The first-prime keys for the close-profile head checks. -/
def nearPrefixHeadFirsts488 (b c : ℕ) : List ℕ :=
  nearMinimumCandidateList b c

/-- The second-prime keys for the selected first prime. -/
def nearPrefixHeadSeconds488 (b c p : ℕ) : List ℕ :=
  (exactSecondChoicesAt2446 b c p).insertionSort (· ≤ ·)

/-- Admissible third and fourth primes, ordered by their values within a fixed pair. -/
def nearPrefixHeadRowsAtSecond488 (b c p q : ℕ) : List (ℕ × ℕ) :=
  ((exactThirdChoicesAt2446 b c p q).insertionSort (· ≤ ·)).flatMap fun r =>
    ((exactFourthChoicesAt2446 b c p q r).insertionSort (· ≤ ·)).map fun s => (r,s)

/-- All first-four tuples of the close profile used in the prefix checks. -/
def nearPrefixHeads488 (b c : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  (nearPrefixHeadFirsts488 b c).flatMap fun p =>
    (nearPrefixHeadSeconds488 b c p).flatMap fun q =>
      (nearPrefixHeadRowsAtSecond488 b c p q).map fun rs => (p,q,rs.1,rs.2)

theorem near_prefix_head_first_mem_488 {b c p : ℕ} (hp : p ∈ nearMinimumCandidates b c) :
    p ∈ nearPrefixHeadFirsts488 b c :=
  List.mem_toFinset.mp hp

theorem near_prefix_head_second_mem_488 {b c p q : ℕ} (hq : q ∈ nearSecondCandidates b c p) :
    q ∈ nearPrefixHeadSeconds488 b c p :=
  (List.mem_insertionSort (· ≤ ·)).mpr (exact_second_mem hq)

theorem near_prefix_head_at_second_mem_488 {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r) :
    (r,s) ∈ nearPrefixHeadRowsAtSecond488 b c p q :=
  List.mem_flatMap.mpr ⟨r, (List.mem_insertionSort (· ≤ ·)).mpr (exact_third_mem hb hc hr),
    List.mem_map.mpr ⟨s, (List.mem_insertionSort (· ≤ ·)).mpr (exact_fourth_mem hb hc hs), rfl⟩⟩

theorem near_prefix_head_mem_488 {b c p q r s : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hp : p ∈ nearMinimumCandidates b c) (hq : q ∈ nearSecondCandidates b c p)
    (hr : r ∈ nearThirdCandidates b c p q) (hs : s ∈ nearFourthCandidates b c p q r) :
    (p,q,r,s) ∈ nearPrefixHeads488 b c :=
  List.mem_flatMap.mpr ⟨p, near_prefix_head_first_mem_488 hp,
    List.mem_flatMap.mpr ⟨q, near_prefix_head_second_mem_488 hq,
      List.mem_map.mpr ⟨(r,s), near_prefix_head_at_second_mem_488 hb hc hr hs, rfl⟩⟩⟩

#print axioms near_prefix_head_first_mem_488
#print axioms near_prefix_head_second_mem_488
#print axioms near_prefix_head_at_second_mem_488
#print axioms near_prefix_head_mem_488

end OMA.Erdos1052Z11NearPrefixRankData488
