import Erdos1052Z11ShortElevenNonseedCases
import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ShortElevenLargeComplement

open scoped BigOperators
open private squarePower squarePower_ne_one from Erdos1052PrimeIndexCertificates
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11Core45SeedSmallOrders (five_dvd_binary_seed)
open OMA.Erdos1052Z11FiveLargeBinarySupport
  (core45_binary_support_at_eighteen prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ShortElevenNonseedCases (core45_three_large_nonseeds_short_eleven)

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 512

private theorem short_eleven_normalized_not_prime {e : ℕ} (he : e = 382 ∨ e = 386) :
    ¬ ((1 + (11 : ℕ) ^ e) / 122).Prime := by
  let Y := (1 + (11 : ℕ) ^ e) / 122
  have hNumerics : 2 < Y ∧ Y - 1 < 2 ^ 1330 ∧
      squarePower Y 2 1330 (Y - 1) % Y ≠ 1 % Y := by
    dsimp only [Y]
    rcases he with rfl | rfl <;> decide +kernel
  intro hPrime
  let hPrimeFact : Fact Y.Prime := ⟨hPrime⟩
  have hTwo : (2 : ZMod Y) ≠ 0 := fun hZero =>
    hNumerics.1.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 Y).mp hZero))
  exact (squarePower_ne_one (f := 1330) hNumerics.2.1 hNumerics.2.2)
    (ZMod.pow_card_sub_one_eq_one hTwo)

/-- The short eleven seed has a normalized large prime factor and at least
one small prime factor when there are at most six large exteriors. -/
theorem core45_short_eleven_large_complement {n b y : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let G := T.filter (fun p => 10 ^ 45 < p)
    let Y := (1 + 11 ^ n.factorization 11) / 122
    T.card ≤ 18 → G.card ≤ 6 → y ∈ G → y ∣ 1 + 11 ^ n.factorization 11 →
      y ∣ Y ∧ ∃ p ∈ S, p ∣ Y := by
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  let T := P \ coreWith2179742219647188991 b
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let X := (2 ^ padicValNat 2 n + 1) / 5
  let Y := (1 + 11 ^ n.factorization 11) / 122
  let Q := G.filter (fun p => p ∣ X)
  let R := T.filter (fun p => p ∣ Y)
  change T.card ≤ 18 → G.card ≤ 6 → y ∈ G → y ∣ 1 + 11 ^ n.factorization 11 →
    y ∣ Y ∧ ∃ p ∈ S, p ∣ Y
  intro hCount hG hy hyE
  have hPrime (p : ℕ) (hp : p ∈ T) : p.Prime := Nat.prime_of_mem_primeFactors
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_filter _ (Finset.mem_sdiff.mp hp).1))
  have h122 : 122 ∣ 1 + 11 ^ n.factorization 11 := by
    rcases heShort with he | he <;> rw [he] <;> decide +kernel
  have hyProd : y ∣ 122 * Y := by
    dsimp only [Y]
    rwa [Nat.mul_div_cancel' h122]
  have hyNo122 : ¬ y ∣ 122 := fun hd =>
    (Finset.mem_filter.mp hy).2.not_ge
      ((Nat.le_of_dvd (by decide) hd).trans (by decide +kernel))
  have hyNorm : y ∣ Y := ((hPrime y (Finset.mem_filter.mp hy).1).dvd_mul.mp hyProd).resolve_left hyNo122
  have hyR : y ∈ R := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, hyNorm⟩
  obtain ⟨hXY, hCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ p ∈ T, p at hXY
  change X.Coprime Y at hCoprime
  have hY : Y ∣ ∏ p ∈ T, p := (dvd_mul_left Y X).trans hXY
  have hProd : (∏ p ∈ R, p) = Y := prime_divisor_filter_product_eq hPrime hY
  obtain ⟨N, hNS, hNCard, hNInfo⟩ := core45_three_large_nonseeds_short_eleven
    h hS hm4 he4 hb hCore heShort hCount
  have hNinG : N ⊆ G := fun p hp => Finset.mem_filter.mpr ⟨hNS hp, (hNInfo p hp).1⟩
  have hQinG : Q ⊆ G := Finset.filter_subset _ _
  have hQCard : 2 ≤ Q.card := by
    have hTwo := (core45_binary_support_at_eighteen h hS hm4 he4 hb hCore hCount).2
    simpa only [Q, G, T, P, X, Finset.filter_comm] using hTwo
  have hNQDisj : Disjoint N Q := Finset.disjoint_left.mpr fun p hpN hpQ =>
    (hNInfo p hpN).2.1 ((Finset.mem_filter.mp hpQ).2.trans
      (Nat.div_dvd_of_dvd (five_dvd_binary_seed hm4)))
  let F := N ∪ Q
  have hFinG : F ⊆ G := Finset.union_subset hNinG hQinG
  have hFCard : 5 ≤ F.card := by
    rw [show F = N ∪ Q from rfl, Finset.card_union_of_disjoint hNQDisj, hNCard]
    omega
  have hRFDisj : Disjoint R F := Finset.disjoint_left.mpr fun p hpR hpF => by
    have hpY := (Finset.mem_filter.mp hpR).2
    rcases Finset.mem_union.mp hpF with hpN | hpQ
    · exact (hNInfo p hpN).2.2 (hpY.trans (Nat.div_dvd_of_dvd h122))
    · have hpX := (Finset.mem_filter.mp hpQ).2
      have hpOne := Nat.dvd_gcd hpX hpY
      exact (hPrime p (Finset.mem_filter.mp hpR).1).not_dvd_one
        (by rwa [hCoprime.gcd_eq_one] at hpOne)
  have hRest : R.erase y ⊆ S := by
    intro p hp
    obtain ⟨hpy, hpR⟩ := Finset.mem_erase.mp hp
    have hpT := (Finset.mem_filter.mp hpR).1
    refine Finset.mem_filter.mpr ⟨hpT, ?_⟩
    by_contra! hpBig
    have hpG : p ∈ G := Finset.mem_filter.mpr ⟨hpT, hpBig⟩
    have hPairR : ({y, p} : Finset ℕ) ⊆ R :=
      Finset.insert_subset hyR (Finset.singleton_subset_iff.mpr hpR)
    have hPairF : Disjoint ({y, p} : Finset ℕ) F :=
      Finset.disjoint_left.mpr fun q hqPair hqF => Finset.disjoint_left.mp hRFDisj (hPairR hqPair) hqF
    have hSub : ({y, p} : Finset ℕ) ∪ F ⊆ G :=
      Finset.union_subset (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hpG)) hFinG
    have hSize := Finset.card_le_card hSub
    rw [Finset.card_union_of_disjoint hPairF, Finset.card_pair hpy.symm] at hSize
    omega
  have hOther : (R.erase y).Nonempty := by
    by_contra hEmpty
    have hSingleton : R = {y} := calc
      R = insert y (R.erase y) := (Finset.insert_erase hyR).symm
      _ = {y} := by simp [Finset.not_nonempty_iff_eq_empty.mp hEmpty]
    have hyEq : y = Y := by simpa only [hSingleton, Finset.prod_singleton] using hProd
    have hyPrime : Y.Prime := by
      rw [← hyEq]
      exact hPrime y (Finset.mem_filter.mp hy).1
    exact short_eleven_normalized_not_prime heShort hyPrime
  obtain ⟨p, hp⟩ := hOther
  exact ⟨hyNorm, p, hRest hp, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2⟩

#print axioms short_eleven_normalized_not_prime
#print axioms core45_short_eleven_large_complement

end OMA.Erdos1052Z11ShortElevenLargeComplement
