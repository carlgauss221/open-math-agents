import Erdos1052Z11ShortNinthExterior
import Erdos1052Z11FarNineCatalogData

namespace OMA.Erdos1052Z11FarNineSmallPrefixWeight

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11FarRootsAfterFirst (farFirsts)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthExteriorCandidateCases (fifthCandidates)
open OMA.Erdos1052Z11SixthExteriorCandidateCases (sixthCandidates)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

private theorem weight_le_of_no_dvd {p k : ℕ} (h : ¬ (2 : ℕ) ^ (k + 1) ∣ p + 1) :
    padicValNat 2 (p + 1) ≤ k := by
  by_contra! hHigh
  exact h ((pow_dvd_pow 2 (Nat.succ_le_of_lt hHigh)).trans pow_padicValNat_dvd)

private theorem pair_weight_le_of_no_dvd {p q k : ℕ}
    (h : ¬ (2 : ℕ) ^ (k + 1) ∣ (p + 1) * (q + 1)) :
    padicValNat 2 (p + 1) + padicValNat 2 (q + 1) ≤ k := by
  by_contra! hHigh
  apply h
  exact (pow_dvd_pow 2 (Nat.succ_le_of_lt hHigh)).trans (by
    rw [pow_add]
    exact Nat.mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd)

private theorem initial_pair_checks :
    ∀ b ∈ partners, ∀ p ∈ farFirsts b, ∀ q ∈ secondCandidates b,
      p < q → q < 900000000000000000000 →
      (¬ (2 : ℕ) ^ 98 ∣ (p + 1) * (q + 1)) ∧
      (q < 383634630657928331263 → ¬ (2 : ℕ) ^ 73 ∣ (p + 1) * (q + 1)) := by
  decide +kernel

private theorem third_checks :
    ∀ b ∈ partners, ∀ r ∈ secondCandidates b,
      (¬ (2 : ℕ) ^ 59 ∣ r + 1) ∧
      (383634630657928331263 < r → ¬ (2 : ℕ) ^ 39 ∣ r + 1) := by
  decide +kernel

theorem initial_three_weight_le {b p q r : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b) (hr : r ∈ secondCandidates b)
    (hpq : p < q) (hqr : q < r) :
    padicValNat 2 (p + 1) + padicValNat 2 (q + 1) + padicValNat 2 (r + 1) ≤ 135 := by
  obtain ⟨hIndependent, hpBound, hqBound⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hp, hq⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hIndependent).1
  have hpFar : p ∈ farFirsts b := Finset.mem_filter.mpr ⟨hp, hpBound⟩
  obtain ⟨hPairAll, hPairLow⟩ := initial_pair_checks b hb p hpFar q hq hpq hqBound
  obtain ⟨hrAll, hrHigh⟩ := third_checks b hb r hr
  by_cases hqLow : q < 383634630657928331263
  · have hpq : padicValNat 2 (p + 1) + padicValNat 2 (q + 1) ≤ 72 :=
      pair_weight_le_of_no_dvd (hPairLow hqLow)
    have hrWeight : padicValNat 2 (r + 1) ≤ 58 := weight_le_of_no_dvd hrAll
    omega
  · have hpq : padicValNat 2 (p + 1) + padicValNat 2 (q + 1) ≤ 97 :=
      pair_weight_le_of_no_dvd hPairAll
    have hrWeight : padicValNat 2 (r + 1) ≤ 38 := weight_le_of_no_dvd (hrHigh (by omega))
    omega

theorem middle_weights_le {b s t u : ℕ} (hb : b ∈ partners)
    (hs : s ∈ shortFourthCandidates b) (ht : t ∈ fifthCandidates b)
    (hu : u ∈ sixthCandidates b) (huHi : u < 10 ^ 26) :
    padicValNat 2 (s + 1) ≤ 58 ∧ padicValNat 2 (t + 1) ≤ 58 ∧
      padicValNat 2 (u + 1) ≤ 70 := by
  have hFourth : ∀ b ∈ partners, ∀ s ∈ shortFourthCandidates b, ¬ (2 : ℕ) ^ 59 ∣ s + 1 := by
    decide +kernel
  have hFifth : ∀ b ∈ partners, ∀ t ∈ fifthCandidates b, ¬ (2 : ℕ) ^ 59 ∣ t + 1 := by
    decide +kernel
  have hSixth : ∀ b ∈ partners, ∀ u ∈ sixthCandidates b, u < 10 ^ 26 → ¬ (2 : ℕ) ^ 71 ∣ u + 1 := by
    decide +kernel
  exact ⟨weight_le_of_no_dvd (hFourth b hb s hs), weight_le_of_no_dvd (hFifth b hb t ht),
    weight_le_of_no_dvd (hSixth b hb u hu huHi)⟩

private def lateWeightCap (p : ℕ) : ℕ :=
  75 + (if p = 618970019642690137449562111 then 14 else 0) +
    (if p = 6436321063628285726135681023 then 7 else 0)

private theorem late_caps_checked :
    farNinePrimeList.all (fun p => decide (¬ (2 : ℕ) ^ (lateWeightCap p + 1) ∣ p + 1)) = true := by
  decide +kernel

/-- Among three distinct entries, each exceptional weight can occur once. -/
theorem late_three_weight_le {V : Finset ℕ} (hV : ∀ p ∈ V, p ∈ farNinePrimeList)
    (hCard : V.card = 3) : (∑ p ∈ V, padicValNat 2 (p + 1)) ≤ 246 := by
  have hBonus (a c : ℕ) : (∑ p ∈ V, if p = a then c else 0) ≤ c := by
    rw [Finset.sum_ite_eq']
    by_cases ha : a ∈ V <;> simp [ha]
  calc
    _ ≤ ∑ p ∈ V, lateWeightCap p := Finset.sum_le_sum fun p hp =>
      weight_le_of_no_dvd (of_decide_eq_true (List.all_eq_true.mp late_caps_checked p (hV p hp)))
    _ = 225 + (∑ p ∈ V, if p = 618970019642690137449562111 then 14 else 0) +
        (∑ p ∈ V, if p = 6436321063628285726135681023 then 7 else 0) := by
      simp only [lateWeightCap, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hCard]
      rfl
    _ ≤ 246 := Nat.add_le_add (Nat.add_le_add_left (hBonus _ 14) 225) (hBonus _ 7)

#print axioms initial_three_weight_le
#print axioms middle_weights_le
#print axioms late_three_weight_le

end OMA.Erdos1052Z11FarNineSmallPrefixWeight
