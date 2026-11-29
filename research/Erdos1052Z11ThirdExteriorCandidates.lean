import Erdos1052Z11SecondCoreMultiplier
import Erdos1052Z11SecondCoreSieve
import Erdos1052Z11SuppliesFirstShape
import Erdos1052Z11SuppliesFirstSieve
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThirdExteriorCandidates

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open OMA.Erdos1052Z11SecondCoreMultiplier (shape_in_multipliers)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates second_candidate_cases)
open OMA.Erdos1052Z11SuppliesFirstShape (supplies_first_shape)
open OMA.Erdos1052Z11SuppliesFirstSieve (pairCandidates pair_cases)
open private far_floor from Erdos1052Z11SuppliesFirstShape

/-- The original supported candidates and the sole possible successor supplying a far prime. -/
def thirdCandidates (b : ℕ) : Finset ℕ := insert 1149339649797187947661 (secondCandidates b)

/-- Classify a bounded third exterior prime and identify the unique supplying case. -/
theorem third_candidate_cases {m e b p q r : ℕ} {P : Finset ℕ}
    (hP : ∀ t ∈ P, t.Prime ∧ t ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ t ∈ P, (t + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ t ∈ P, t)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hb : b ∈ partners)
    (hCore : coreWith2179742219647188991 b ⊆ P)
    (hpFar : p ∈ farCandidates b) (hqFar : q ∈ farCandidates b)
    (hp : p ∈ P) (hq : q ∈ P) (hr : r ∈ P) (hpq : p < q) (hqr : q < r)
    (hrOut : r ∉ insert q (insert p (coreWith2179742219647188991 b)))
    (hFactors : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ r + 1 →
      t ∈ insert q (insert p (coreWith2179742219647188991 b)))
    (hFloor : 58922351164924629224 ≤ r) (hUpper : r < 4000000000000000000000) :
    r ∈ thirdCandidates b ∧ ((p ∣ r + 1 ∨ q ∣ r + 1) →
      r = 1149339649797187947661 ∧ (p = 574669824898593973831 ∨ q = 574669824898593973831)) := by
  let C := coreWith2179742219647188991 b
  have hrHi : r < 6700000000000000000000 := hUpper.trans (by decide)
  have hrOutP : r ∉ insert p C := fun h => hrOut (Finset.mem_insert_of_mem h)
  have hrOutQ : r ∉ insert q C := fun h => hrOut
    (Finset.insert_subset_insert _ (Finset.subset_insert _ _) h)
  have hStripQ (hNoQ : ¬ q ∣ r + 1) (t : ℕ) (ht : t.Prime) (ht2 : t ≠ 2)
      (ht11 : t ≠ 11) (htDiv : t ∣ r + 1) : t ∈ insert p C :=
    (Finset.mem_insert.mp (hFactors t ht ht2 ht11 htDiv)).resolve_left
      (fun h => hNoQ (h ▸ htDiv))
  have hStripP (hNoP : ¬ p ∣ r + 1) (t : ℕ) (ht : t.Prime) (ht2 : t ≠ 2)
      (ht11 : t ≠ 11) (htDiv : t ∣ r + 1) : t ∈ insert q C := by
    rcases Finset.mem_insert.mp (hFactors t ht ht2 ht11 htDiv) with hEq | htMem
    · exact Finset.mem_insert.mpr (Or.inl hEq)
    · exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp htMem).resolve_left
        (fun h => hNoP (h ▸ htDiv)))
  have hNotBoth (hpDiv : p ∣ r + 1) (hqDiv : q ∣ r + 1) : False := by
    have hCoprime := (Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq.ne
    have hPQ := Nat.le_of_dvd (Nat.succ_pos r) (hCoprime.mul_dvd_of_dvd_of_dvd hpDiv hqDiv)
    have hLoP := far_floor b hb p hpFar
    have hLoQ := far_floor b hb q hqFar
    exact (by decide : ¬ 58922351164924629223 * 58922351164924629223 ≤ 4000000000000000000000)
      ((Nat.mul_le_mul hLoP hLoQ).trans (hPQ.trans (Nat.succ_le_of_lt hUpper)))
  have hSupplying (s : ℕ) (hs : s ∈ P) (hsFar : s ∈ farCandidates b) (hsLt : s < r)
      (hrOutS : r ∉ insert s C)
      (hAllowed : ∀ t : ℕ, t.Prime → t ≠ 2 → t ≠ 11 → t ∣ r + 1 → t ∈ insert s C)
      (hsDiv : s ∣ r + 1) : r = 1149339649797187947661 ∧ s = 574669824898593973831 := by
    obtain ⟨a, j, haLo, haHi, hj, hEq⟩ :=
      supplies_first_shape hP E hm4 he4 hb hCore hs hsFar hr hrOutS hAllowed hrHi hsDiv
    have hPair := pair_cases hb hsFar (hP r hr).1 haLo haHi hj hEq hsLt hrHi
    have hEqPair : (s, r) = (574669824898593973831, 1149339649797187947661) := Finset.mem_singleton.mp hPair
    exact ⟨congrArg Prod.snd hEqPair, congrArg Prod.fst hEqPair⟩
  by_cases hpDiv : p ∣ r + 1
  · have hPair := hSupplying p hp hpFar (hpq.trans hqr) hrOutP (hStripQ (hNotBoth hpDiv)) hpDiv
    exact ⟨Finset.mem_insert.mpr (Or.inl hPair.1), fun _ => ⟨hPair.1, Or.inl hPair.2⟩⟩
  by_cases hqDiv : q ∣ r + 1
  · have hPair := hSupplying q hq hqFar hqr hrOutQ (hStripP hpDiv) hqDiv
    exact ⟨Finset.mem_insert.mpr (Or.inl hPair.1), fun _ => ⟨hPair.1, Or.inr hPair.2⟩⟩
  have hAllowed (t : ℕ) (ht : t.Prime) (ht2 : t ≠ 2) (ht11 : t ≠ 11) (htDiv : t ∣ r + 1) : t ∈ C :=
    (Finset.mem_insert.mp (hStripQ hqDiv t ht ht2 ht11 htDiv)).resolve_left
      (fun h => hpDiv (h ▸ htDiv))
  have hrOutC : r ∉ C := fun h => hrOutP (Finset.mem_insert_of_mem h)
  obtain ⟨a, j, d, ha, hd, hEq⟩ := shape_in_multipliers hP E hm4 he4 hb hCore hr hrOutC hAllowed hrHi
  have hrCandidate := second_candidate_cases hb (hP r hr).1 ha hd hEq hFloor hrHi
  exact ⟨Finset.mem_insert_of_mem hrCandidate, fun h => (h.elim hpDiv hqDiv).elim⟩

end OMA.Erdos1052Z11ThirdExteriorCandidates
