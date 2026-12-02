import Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds
import Erdos1052Z11FiveLargeElevenSupplier
import Erdos1052Z11HighWeightNonseedSuppliers
import Erdos1052Z11Core45BinaryAtTwenty
import Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty
import Erdos1052Z11NearSevenLargeSmallSeedWeightAtTwenty

namespace OMA.Erdos1052Z11SevenLargeTwoNonseedsLowEleven

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedPrefixBounds (core45_exterior_binary_weight_split)
open OMA.Erdos1052Z11FiveLargeElevenSupplier (core45_large_nonseed_has_successor_supplier)
open OMA.Erdos1052Z11HighWeightNonseedSuppliers
  (high_weight_nonseed_supplier_not_binary two_nonseed_suppliers_bound_eleven)
open OMA.Erdos1052Z11Core45BinaryAtTwenty (core45_binary_half_ge_2657)
open OMA.Erdos1052Z11NearExactTwelveBinarySplit (binary_seed_two_factor_bounds_with_mod)
open OMA.Erdos1052Z11FiveLargeSupportDistribution (eleven_normalized_dvd_iff)
open OMA.Erdos1052OddIndexPowerDivisibility (pow_add_one_dvd_of_odd_index)
open OMA.Erdos1052Z11FarSevenLargeSmallSeedSupportAtTwenty (core45_far_seven_large_small_seed_support_at_twenty)
open OMA.Erdos1052Z11NearSevenLargeSmallSeedWeightAtTwenty (core45_near_seven_large_small_seed_weight_at_twenty)

set_option maxRecDepth 18000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 20000

private theorem successor_weight_le_of_binary_supplier {m p q : ℕ}
    (hm4 : m % 4 = 2) (hmLo : 5006 ≤ m) (hpPos : 0 < p) (hqPrime : q.Prime)
    (hLink : p ∣ q + 1) (hqBinary : q ∣ 2 ^ m + 1) : padicValNat 2 (p + 1) ≤ m / 4 + 5 := by
  by_contra! hHeavy
  exact (high_weight_nonseed_supplier_not_binary hm4 hmLo hpPos hqPrime hLink (by omega)) hqBinary

private theorem binary_seed_prime_lt_sophie_bound {m q : ℕ}
    (hm4 : m % 4 = 2) (hmLo : 6 ≤ m) (hqPrime : q.Prime) (hqBinary : q ∣ 2 ^ m + 1) :
    q < (2 : ℕ) ^ (m / 2 + 1) := by
  obtain ⟨A, B, hFact, hALo, hBLo, hAHi, hBHi, _, _⟩ := binary_seed_two_factor_bounds_with_mod hm4 hmLo
  rw [hFact] at hqBinary
  have hqCap : q ≤ (2 : ℕ) ^ (m / 2 + 1) := by
    rcases hqPrime.dvd_mul.mp hqBinary with hA | hB
    · exact (Nat.le_of_dvd (lt_of_lt_of_le (Nat.pow_pos Nat.zero_lt_two) hALo) hA).trans hAHi
    · exact (Nat.le_of_dvd (lt_of_lt_of_le (Nat.pow_pos Nat.zero_lt_two) hBLo) hB).trans hBHi
  apply hqCap.lt_of_ne
  intro hEq
  have hPowPrime : ((2 : ℕ) ^ (m / 2 + 1)).Prime := hEq ▸ hqPrime
  have hExp := ((Nat.Prime.pow_eq_iff (a := 2) (k := m / 2 + 1) hPowPrime).mp rfl).2
  omega

private theorem eleven_seed_positive {e : ℕ} (he4 : e % 4 = 2) : 0 < (1 + (11 : ℕ) ^ e) / 122 := by
  have h122 : 122 ∣ 1 + (11 : ℕ) ^ e := by
    rw [Nat.add_comm 1]
    exact (by decide : 122 ∣ (11 : ℕ) ^ (2 * 1) + 1).trans
      (pow_add_one_dvd_of_odd_index he4 (by decide : Odd 1) (one_dvd _))
  exact Nat.div_pos (Nat.le_of_dvd (Nat.add_pos_left Nat.zero_lt_one _) h122) (by decide)

/-- The largest of the two large nonseeds has a supplier in one of the seeds.
A binary supplier bounds the total binary exponent through the Sophie blocks.
An eleven supplier bounds both nonseed successors by a single eleven factor. -/
theorem core45_two_nonseeds_terminal_supplier_with_pair_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    N.card = 2 →
      m = 379 + (G.card - 2) + (∑ p ∈ S, w p) + (∑ p ∈ N, w p) ∧
      (m ≤ 4 * (379 + (G.card - 2) + ∑ p ∈ S, w p) + 18 ∨
        ∃ r ∈ N, ∃ q ∈ E, r + 1 ≤ q ∧ r ∣ q + 1 ∧ ∀ p ∈ N, p ≤ r) := by
  intro P T S G m e N E w hTwo
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hWeight := core45_exterior_binary_weight_split h hS hm4 he4 hb hCore
  change m = (∑ p ∈ S, w p) + (G.card - N.card) + (∑ p ∈ N, w p) + 379 at hWeight
  rw [hTwo] at hWeight
  have hSplit : m = 379 + (G.card - 2) + (∑ p ∈ S, w p) + (∑ p ∈ N, w p) := by omega
  refine ⟨hSplit, ?_⟩
  have hNonempty : N.Nonempty := Finset.card_pos.mp (by omega)
  let r := N.max' hNonempty
  have hrN : r ∈ N := Finset.max'_mem _ _
  have hMax (p : ℕ) (hp : p ∈ N) : p ≤ r := Finset.le_max' _ _ hp
  obtain ⟨q, hqG, hAfter, hDvd⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  change q ∈ G at hqG
  have hqNotN : q ∉ N := fun hq => (hMax q hq).not_gt (by omega)
  have hBelow (p : ℕ) (hp : p ∈ N) : p + 1 ≤ q := (Nat.succ_le_succ (hMax p hp)).trans hAfter
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))
  have hqPrime := hPrime q hqG
  by_cases hBinary : q ∣ 2 ^ m + 1
  · left
    have hmLo : 5314 ≤ m := by
      have hHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
      omega
    have hrPos := (hPrime r (Finset.mem_filter.mp hrN).1).pos
    have hrWeight : w r ≤ m / 4 + 5 :=
      successor_weight_le_of_binary_supplier hm4 (by omega) hrPos hqPrime hDvd hBinary
    have hqLt := binary_seed_prime_lt_sophie_bound hm4 (by omega) hqPrime hBinary
    have hSmallWeight (p : ℕ) (hp : p ∈ N) : w p ≤ m / 2 := by
      have hpPow : (2 : ℕ) ^ w p ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) pow_padicValNat_dvd
      have hpLt := (hpPow.trans (hBelow p hp)).trans_lt hqLt
      by_contra! hpHeavy
      exact hpLt.not_ge (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
    have hRest : (∑ p ∈ N.erase r, w p) ≤ m / 2 := calc
      _ ≤ ∑ _p ∈ N.erase r, m / 2 := Finset.sum_le_sum fun p hp => hSmallWeight p (Finset.mem_of_mem_erase hp)
      _ = _ := by simp [Finset.card_erase_of_mem hrN, hTwo]
    rw [← Finset.sum_erase_add N w hrN] at hSplit
    omega
  · right
    have hqRaw : q ∣ 1 + 11 ^ e := by
      by_contra hNoEleven
      exact hqNotN (Finset.mem_filter.mpr ⟨hqG, hBinary, hNoEleven⟩)
    have hqFloor : 122 < q :=
      (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hqG).2
    have hqE : q ∈ E := Finset.mem_filter.mpr ⟨hqG, (eleven_normalized_dvd_iff he4 hqPrime hqFloor).mpr hqRaw⟩
    exact ⟨r, hrN, q, hqE, hAfter, hDvd, hMax⟩

/-- For seven large exteriors the nonseed weight offset is 384. -/
theorem core45_seven_large_two_nonseeds_terminal_supplier_with_pair_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    G.card = 7 → N.card = 2 →
      m = 384 + (∑ p ∈ S, w p) + (∑ p ∈ N, w p) ∧
      (m ≤ 4 * (384 + ∑ p ∈ S, w p) + 18 ∨
        ∃ r ∈ N, ∃ q ∈ E, r + 1 ≤ q ∧ r ∣ q + 1 ∧ ∀ p ∈ N, p ≤ r) := by
  intro P T S G m e N E w hG hTwo
  have hGeneral := core45_two_nonseeds_terminal_supplier_with_pair_at_twenty h hS hm4 he4 hb hCore hTwo
  change (m = 379 + (G.card - 2) + (∑ p ∈ S, w p) + (∑ p ∈ N, w p) ∧
    (m ≤ 4 * (379 + (G.card - 2) + ∑ p ∈ S, w p) + 18 ∨
      ∃ r ∈ N, ∃ q ∈ E, r + 1 ≤ q ∧ r ∣ q + 1 ∧ ∀ p ∈ N, p ≤ r)) at hGeneral
  rw [hG] at hGeneral
  exact hGeneral

/-- The terminal supplier bounds the successors of both large nonseeds. -/
theorem core45_seven_large_two_nonseeds_terminal_supplier_at_twenty {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    G.card = 7 → N.card = 2 →
      m = 384 + (∑ p ∈ S, w p) + (∑ p ∈ N, w p) ∧
      (m ≤ 4 * (384 + ∑ p ∈ S, w p) + 18 ∨ ∃ q ∈ E, ∀ p ∈ N, p + 1 ≤ q) := by
  intro P T S G m e N E w hG hTwo
  obtain ⟨hSplit, hCases⟩ :=
    core45_seven_large_two_nonseeds_terminal_supplier_with_pair_at_twenty h hS hm4 he4 hb hCore hG hTwo
  refine ⟨hSplit, hCases.imp_right ?_⟩
  rintro ⟨r, _, q, hqE, hAfter, _, hMax⟩
  exact ⟨q, hqE, fun p hp => (Nat.succ_le_succ (hMax p hp)).trans hAfter⟩

private theorem two_nonseed_weight_le_of_eleven_terminal {n b r q logCap : ℕ} {F : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let Y := (1 + 11 ^ e) / 122
    let E := G.filter (fun p => p ∣ Y)
    let w (p : ℕ) := padicValNat 2 (p + 1)
    F ⊆ N → F.card = 2 → (∀ p ∈ F, ∀ z ∈ N, p < z → z ∈ F) →
      r ∈ F → q ∈ E → r + 1 ≤ q → r ∣ q + 1 → Y < 2 ^ (logCap + 1) →
      (∑ p ∈ F, w p) ≤ logCap + (m / 4 + 5) ∨ (∑ p ∈ F, w p) ≤ logCap + 3 := by
  intro P T G m e N Y E w hFN hTwo hUp hrF hqE hAfter hLink hYCap
  have hrN := hFN hrF
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hYPos : 0 < Y := eleven_seed_positive he4
  obtain ⟨hqG, hqDvd⟩ := Finset.mem_filter.mp hqE
  have hqCap := Nat.le_of_dvd hYPos hqDvd
  have hqLt := hqCap.trans_lt hYCap
  have hPow (p : ℕ) : (2 : ℕ) ^ w p ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd
  have hrW : w r ≤ logCap := by
    by_contra! hLarge
    exact hqLt.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans ((hPow r).trans hAfter))
  have hOtherCard : (F.erase r).card = 1 := by rw [Finset.card_erase_of_mem hrF, hTwo]
  obtain ⟨p, hOther⟩ := Finset.card_eq_one.mp hOtherCard
  have hpErase : p ∈ F.erase r := hOther.symm ▸ Finset.mem_singleton_self p
  have hpF := Finset.mem_of_mem_erase hpErase
  have hpN := hFN hpF
  have hrp := (Finset.ne_of_mem_erase hpErase).symm
  have hSum : (∑ z ∈ F, w z) = w r + w p := by
    rw [← Finset.sum_erase_add F w hrF, hOther, Finset.sum_singleton, Nat.add_comm]
  rw [hSum]
  obtain ⟨a, haG, haAfter, haLink⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hpN
  change a ∈ G at haG
  have hPrime (z : ℕ) (hz : z ∈ G) : z.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1))
  have hBig (z : ℕ) (hz : z ∈ G) : 122 < z :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hz).2
  have hpG := (Finset.mem_filter.mp hpN).1
  have hrG := (Finset.mem_filter.mp hrN).1
  have haPrime := hPrime a haG
  by_cases haBinary : a ∣ 2 ^ m + 1
  · left
    have hmLo : 5006 ≤ m := by
      have hmHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
      omega
    have hpW : w p ≤ m / 4 + 5 :=
      successor_weight_le_of_binary_supplier hm4 hmLo (hPrime p hpG).pos haPrime haLink haBinary
    omega
  · right
    by_cases haSame : a = r ∨ a = q
    · have haMember : a ∈ ({r, p, q} : Finset ℕ) := by
        rcases haSame with rfl | rfl <;> simp
      by_contra! hLarge
      have hrNeTwo : r ≠ 2 := by have hBigR := hBig r hrG; omega
      have hpNeTwo : p ≠ 2 := by have hBigP := hBig p hpG; omega
      exact hqLt.not_ge (two_nonseed_suppliers_bound_eleven
        (k := logCap + 1) (hPrime r hrG) (hPrime p hpG) hrNeTwo hpNeTwo hrp
        ⟨q, by simp, hAfter, hLink⟩ ⟨a, haMember, haAfter, haLink⟩
        (show logCap + 1 + 2 < w r + w p by omega))
    · have haNotN : a ∉ N := by
        intro haN
        have haF := hUp p hpF a haN (by omega)
        have haErase : a ∈ F.erase r := Finset.mem_erase.mpr ⟨fun haR => haSame (Or.inl haR), haF⟩
        have haEq := Finset.mem_singleton.mp (hOther ▸ haErase)
        omega
      have haRaw : a ∣ 1 + 11 ^ e := by
        by_contra haNoEleven
        exact haNotN (Finset.mem_filter.mpr ⟨haG, haBinary, haNoEleven⟩)
      have haDvd : a ∣ Y := (eleven_normalized_dvd_iff he4 haPrime (hBig a haG)).mpr haRaw
      have hqa : q ≠ a := fun hEq => haSame (Or.inr hEq.symm)
      have hFactors : q * a ∣ Y := ((Nat.coprime_primes (hPrime q hqG) haPrime).mpr hqa).mul_dvd_of_dvd_of_dvd hqDvd haDvd
      have hPower : (2 : ℕ) ^ (w r + w p) ≤ Y := calc
        _ = (2 : ℕ) ^ w r * 2 ^ w p := pow_add _ _ _
        _ ≤ q * a := Nat.mul_le_mul ((hPow r).trans hAfter) ((hPow p).trans haAfter)
        _ ≤ _ := Nat.le_of_dvd hYPos hFactors
      by_contra! hLarge
      exact hYCap.not_ge ((Nat.pow_le_pow_right Nat.zero_lt_two (by omega)).trans hPower)

/-- With two large nonseeds, the type of the two successor suppliers
improves the binary exponent bounds in the low eleven windows. -/
theorem core45_seven_large_two_nonseeds_refined_binary_caps_at_low_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 2 →
      (e < 4634 → m ≤ 23534) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 4590 → m ≤ 23158) := by
  intro P T G m e N hCount hG hTwo
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let W := ∑ p ∈ S, padicValNat 2 (p + 1)
  let Y := (1 + 11 ^ e) / 122
  let E := G.filter (fun p => p ∣ Y)
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  obtain ⟨hSplit, hCases⟩ :=
    core45_seven_large_two_nonseeds_terminal_supplier_with_pair_at_twenty h hS hm4 he4 hb hCore hG hTwo
  change m = 384 + W + ∑ p ∈ N, padicValNat 2 (p + 1) at hSplit
  change m ≤ 4 * (384 + W) + 18 ∨
    (∃ r ∈ N, ∃ q ∈ E, r + 1 ≤ q ∧ r ∣ q + 1 ∧ ∀ p ∈ N, p ≤ r) at hCases
  have hNumerical {cap logCap : ℕ} (heHi : e ≤ cap)
      (hCut : (1 + (11 : ℕ) ^ cap) / 122 < 2 ^ (logCap + 1)) :
      m ≤ 4 * (384 + W) + 18 ∨ m ≤ 384 + W + logCap + (m / 4 + 5) ∨ m ≤ 384 + W + logCap + 3 := by
    rcases hCases with hBinary | ⟨r, hrN, q, hqE, hAfter, hLink, _⟩
    · exact Or.inl hBinary
    have hYCap : Y < 2 ^ (logCap + 1) :=
      (Nat.div_le_div_right (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) heHi) 1)).trans_lt hCut
    have hWeights := two_nonseed_weight_le_of_eleven_terminal (F := N) h hS hm4 he4 hb hCore
      (fun _ hp => hp) hTwo (fun _ _ _ hz _ => hz) hrN hqE hAfter hLink hYCap
    change (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ logCap + (m / 4 + 5) ∨
      (∑ p ∈ N, padicValNat 2 (p + 1)) ≤ logCap + 3 at hWeights
    omega
  have hFarWeight (hAbsent : ∀ c ∈ closePrimes, ¬ c ∣ n) : W ≤ 1124 :=
    (Nat.le_add_right _ _).trans (core45_far_seven_large_small_seed_support_at_twenty
      h hS hm4 he4 hb hCore hAbsent hCount hG).2.2.1
  refine ⟨?_, ?_⟩
  · intro heLoWindow
    have hNearWeight : W ≤ 1254 := by
      by_cases hNear : ∃ c ∈ closePrimes, c ∣ n
      · obtain ⟨c, hc, hcD⟩ := hNear
        exact (Nat.le_add_right _ _).trans
          (core45_near_seven_large_small_seed_weight_at_twenty h hS hm4 he4 hb hCore hc hcD hCount hG)
      · exact (hFarWeight fun c hc hcD => hNear ⟨c, hc, hcD⟩).trans (by decide)
    have hmHi := hNumerical (logCap := 16010) (cap := 4630) (by omega) (by decide +kernel)
    omega
  · intro hAbsent heLoWindow
    have hSmall := hFarWeight hAbsent
    have hmHi := hNumerical (logCap := 15858) (cap := 4586) (by omega) (by decide +kernel)
    omega

/-- The earlier bounds follow from the sharper supplier analysis. -/
theorem core45_seven_large_two_nonseeds_binary_caps_at_low_eleven {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 7 → N.card = 2 →
      (e < 4634 → m ≤ 33658) ∧
      ((∀ c ∈ closePrimes, ¬ c ∣ n) → e < 4590 → m ≤ 33222) := by
  intro P T G m e N hCount hG hTwo
  obtain ⟨hNear, hFar⟩ := core45_seven_large_two_nonseeds_refined_binary_caps_at_low_eleven
    h hS hm4 he4 hb hCore hCount hG hTwo
  exact ⟨fun he => (hNear he).trans (by decide), fun hAbsent he => (hFar hAbsent he).trans (by decide)⟩

/-- The two largest nonseeds obey the two-prime weight bound even when other
nonseeds are present below them. -/
theorem core45_two_nonseed_suffix_weight_le_of_eleven_seed_bound {n b ell : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    let Y := (1 + 11 ^ e) / 122
    let w (p : ℕ) := padicValNat 2 (p + 1)
    ∀ F : Finset ℕ, F ⊆ N → F.card = 2 → (∀ p ∈ F, ∀ q ∈ N, p < q → q ∈ F) →
      Y < 2 ^ (ell + 1) → (∑ p ∈ F, w p) ≤ max (m / 2 + 9) (m / 4 + 5 + ell) := by
  intro P T G m e N Y w F hFN hFCard hUp hYCap
  change m % 4 = 2 at hm4
  change e % 4 = 2 at he4
  have hNonempty : F.Nonempty := Finset.card_pos.mp (by omega)
  let r := F.max' hNonempty
  have hrF : r ∈ F := Finset.max'_mem _ _
  have hrN := hFN hrF
  obtain ⟨q, hqG, hAfter, hLink⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hrN
  change q ∈ G at hqG
  have hqNotN : q ∉ N := by
    intro hqN
    have hqF := hUp r hrF q hqN (by omega)
    have hqLe : q ≤ r := Finset.le_max' _ _ hqF
    omega
  have hPrime (p : ℕ) (hp : p ∈ G) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1))
  have hBig (p : ℕ) (hp : p ∈ G) : 122 < p :=
    (by decide : (122 : ℕ) ≤ 10 ^ 45).trans_lt (Finset.mem_filter.mp hp).2
  have hqPrime := hPrime q hqG
  let E := G.filter (fun p => p ∣ Y)
  by_cases hqBinary : q ∣ 2 ^ m + 1
  · have hmLo : 5006 ≤ m := by
      have hHalf : 2657 ≤ m / 2 := core45_binary_half_ge_2657 h hS hm4 he4 hb hCore
      omega
    have hrPos := (hPrime r (Finset.mem_filter.mp hrN).1).pos
    have hrWeight : w r ≤ m / 4 + 5 :=
      successor_weight_le_of_binary_supplier hm4 hmLo hrPos hqPrime hLink hqBinary
    have hOtherCard : (F.erase r).card = 1 := by rw [Finset.card_erase_of_mem hrF, hFCard]
    obtain ⟨p, hOther⟩ := Finset.card_eq_one.mp hOtherCard
    have hpErase : p ∈ F.erase r := hOther.symm ▸ Finset.mem_singleton_self p
    have hpF := Finset.mem_of_mem_erase hpErase
    have hpN := hFN hpF
    have hpG := (Finset.mem_filter.mp hpN).1
    have hpPrime := hPrime p hpG
    have hSum : (∑ z ∈ F, w z) = w r + w p := by
      rw [← Finset.sum_erase_add F w hrF, hOther, Finset.sum_singleton, Nat.add_comm]
    rw [hSum]
    obtain ⟨a, haG, haAfter, haLink⟩ := core45_large_nonseed_has_successor_supplier h hS hb hCore hpN
    change a ∈ G at haG
    have haPrime := hPrime a haG
    by_cases haBinary : a ∣ 2 ^ m + 1
    · have hpWeight : w p ≤ m / 4 + 5 :=
        successor_weight_le_of_binary_supplier hm4 hmLo hpPrime.pos haPrime haLink haBinary
      exact (show w r + w p ≤ m / 2 + 9 by omega).trans (le_max_left _ _)
    by_cases haN : a ∈ N
    · have haF := hUp p hpF a haN (by omega)
      have haEq : a = r := by
        by_contra haDifferent
        have haErase := Finset.mem_erase.mpr ⟨haDifferent, haF⟩
        have haP := Finset.mem_singleton.mp (hOther ▸ haErase)
        omega
      have hPowerCoprime : Nat.Coprime ((2 : ℕ) ^ w r) p := by
        have hpNeTwo : p ≠ 2 := by have hFloor := hBig p hpG; omega
        exact Nat.Coprime.pow_left _ ((Nat.coprime_primes (by decide) hpPrime).mpr hpNeTwo.symm)
      have hDvd : (2 : ℕ) ^ w r * p ∣ r + 1 :=
        hPowerCoprime.mul_dvd_of_dvd_of_dvd pow_padicValNat_dvd (haEq ▸ haLink)
      have hrCap : r + 1 ≤ (2 : ℕ) ^ (m / 2 + 1) :=
        hAfter.trans (binary_seed_prime_lt_sophie_bound hm4 (by omega) hqPrime hqBinary).le
      have hpPower : (2 : ℕ) ^ w p ≤ 2 * p :=
        (Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd).trans (by have hPos := hpPrime.pos; omega)
      have hCombined : (2 : ℕ) ^ (w r + w p) ≤ 2 ^ (m / 2 + 2) := calc
        _ = (2 : ℕ) ^ w r * 2 ^ w p := pow_add _ _ _
        _ ≤ (2 : ℕ) ^ w r * (2 * p) := Nat.mul_le_mul_left _ hpPower
        _ = ((2 : ℕ) ^ w r * p) * 2 := by ac_rfl
        _ ≤ (r + 1) * 2 := Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.succ_pos r) hDvd)
        _ ≤ 2 ^ (m / 2 + 1) * 2 := Nat.mul_le_mul_right _ hrCap
        _ = _ := (pow_succ (2 : ℕ) (m / 2 + 1)).symm
      have hCombinedWeight := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hCombined
      exact (show w r + w p ≤ m / 2 + 9 by omega).trans (le_max_left _ _)
    · have haRaw : a ∣ 1 + 11 ^ e := by
        by_contra haNoEleven
        exact haN (Finset.mem_filter.mpr ⟨haG, haBinary, haNoEleven⟩)
      have haY : a ∣ Y := (eleven_normalized_dvd_iff he4 haPrime (hBig a haG)).mpr haRaw
      have hpPow : (2 : ℕ) ^ w p ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos _) pow_padicValNat_dvd
      have hpLt := hpPow.trans_lt (haAfter.trans_lt ((Nat.le_of_dvd (eleven_seed_positive he4) haY).trans_lt hYCap))
      have hpWeight : w p ≤ ell := by
        by_contra! hpHeavy
        exact hpLt.not_ge (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
      exact (show w r + w p ≤ m / 4 + 5 + ell by omega).trans (le_max_right _ _)
  · have hqRaw : q ∣ 1 + 11 ^ e := by
      by_contra hqNoEleven
      exact hqNotN (Finset.mem_filter.mpr ⟨hqG, hqBinary, hqNoEleven⟩)
    have hqE : q ∈ E := Finset.mem_filter.mpr ⟨hqG, (eleven_normalized_dvd_iff he4 hqPrime (hBig q hqG)).mpr hqRaw⟩
    have hWeights := two_nonseed_weight_le_of_eleven_terminal h hS hm4 he4 hb hCore
      hFN hFCard hUp hrF hqE hAfter hLink hYCap
    change (∑ p ∈ F, w p) ≤ ell + (m / 4 + 5) ∨ (∑ p ∈ F, w p) ≤ ell + 3 at hWeights
    exact (show (∑ p ∈ F, w p) ≤ m / 4 + 5 + ell by omega).trans (le_max_right _ _)

#print axioms core45_two_nonseeds_terminal_supplier_with_pair_at_twenty
#print axioms core45_seven_large_two_nonseeds_terminal_supplier_with_pair_at_twenty
#print axioms core45_seven_large_two_nonseeds_terminal_supplier_at_twenty
#print axioms core45_seven_large_two_nonseeds_refined_binary_caps_at_low_eleven
#print axioms core45_seven_large_two_nonseeds_binary_caps_at_low_eleven
#print axioms core45_two_nonseed_suffix_weight_le_of_eleven_seed_bound

end OMA.Erdos1052Z11SevenLargeTwoNonseedsLowEleven
