import Erdos1052Z11NearExactTenSeedCore
import Erdos1052Z11NearExactTenSeedCoreIndex
import Erdos1052Z11NearExactTwelveSixthSourceCandidates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTwelveSixthCoreCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11NearExactTenSeedCore
  (coreFloor coreUpper nearSeedCoreTree near_seed_core_tree_valid near_seed_core_mem_of_shape)
open OMA.Erdos1052Z11NearExactTenSeedTraversal (coreTreeWindow)
open private mem_core_tree_window from Erdos1052Z11NearExactTenSeedCoreIndex
open private passesSourceSieve from Erdos1052Z11NearExactTenSixthSourceCandidates
open private passes_extended_source_sieve_of_prime from Erdos1052Z11NearExactTwelveSixthSourceCandidates

set_option maxRecDepth 32000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private def highCoreList (b c : ℕ) : List ℕ :=
  if b = 57541523965341613 ∧ c = 25364273089539473407 then
    [41117626872897041332774633471,
     43156625546800694741499379711,
     43496333128868102848542408703,
     46012781588151258294687629311,
     46672305253862345884509859087]
  else if b = 57541523965341613 ∧ c = 40509232342592651263 then
    [43156625546800694741499379711,
     43496333128868102848542408703,
     46012781588151258294687629311,
     46672305253862345884509859087]
  else if b = 57541523968855453 ∧ c = 25364273089539473407 then
    [41117626872897041332774633471,
     43496333128868102848542408703,
     46672305253862345884509859087]
  else if b = 57541523968855453 ∧ c = 40509232342592651263 then
    [43496333128868102848542408703,
     46672305253862345884509859087]
  else []

/-- Core-supported candidates in the added interval starting at the previous cutoff. -/
def nearExactTwelveSixthHighCoreCandidates (b c : ℕ) : Finset ℕ :=
  (highCoreList b c).toFinset

private def coreSievedWindow (b c : ℕ) : List ℕ :=
  (coreTreeWindow (nearSeedCoreTree b c) (41 * 10 ^ 27 - 1) (481 * 10 ^ 26 - 1)).filter
    fun x => decide (passesSourceSieve x)

private theorem checked_core_sieve {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    coreSievedWindow b c = highCoreList b c := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

theorem near_exact_twelve_sixth_high_core_cases {b c x a j : ℕ} {F : Finset ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hxPrime : x.Prime)
    (hxLo : 41 * 10 ^ 27 ≤ x) (hxHi : x < 481 * 10 ^ 26)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (ha : 1 ≤ a) (hA : a ≤ 95) (hJ : j ≤ 27)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) :
    x ∈ nearExactTwelveSixthHighCoreCandidates b c := by
  have hCoreLo : coreFloor < x := (by decide +kernel : coreFloor < 41 * 10 ^ 27).trans_le hxLo
  have hCoreHi : x < coreUpper := hxHi.trans (by decide +kernel)
  have hRaw := near_seed_core_mem_of_shape hb hc hCoreLo hCoreHi hF hCard ha
    (hA.trans (by decide)) hJ hShape
  have hxWindow : x ∈ coreTreeWindow (nearSeedCoreTree b c)
      (41 * 10 ^ 27 - 1) (481 * 10 ^ 26 - 1) :=
    mem_core_tree_window (near_seed_core_tree_valid b c) hRaw (by omega) (by omega)
  have hSourceLo : 41000000000000000000 < x := (by decide +kernel :
    41000000000000000000 < 41 * 10 ^ 27).trans_le hxLo
  have hxList : x ∈ coreSievedWindow b c := List.mem_filter.mpr
    ⟨hxWindow, decide_eq_true (passes_extended_source_sieve_of_prime hxPrime hSourceLo hxHi)⟩
  rw [checked_core_sieve hb hc] at hxList
  exact List.mem_toFinset.mpr hxList

theorem near_exact_twelve_sixth_high_core_counts :
    (nearExactTwelveSixthHighCoreCandidates 57541523965341613 25364273089539473407).card = 5 ∧
    (nearExactTwelveSixthHighCoreCandidates 57541523965341613 40509232342592651263).card = 4 ∧
    (nearExactTwelveSixthHighCoreCandidates 57541523968855453 25364273089539473407).card = 3 ∧
    (nearExactTwelveSixthHighCoreCandidates 57541523968855453 40509232342592651263).card = 2 := by
  decide +kernel

end OMA.Erdos1052Z11NearExactTwelveSixthCoreCandidates
