import Erdos1052Z11SmallSeedPrimePacking
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieBlockPairs

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open private two_le_support_card disjoint_support_of_coprime from Erdos1052Z11SmallSeedPrimePacking

set_option exponentiation.threshold 1024

private theorem pairs_with_small_first {A D : Finset ℕ} {a d x : ℕ}
    (hxA : x ∈ A) (hxSmall : x ≤ 10 ^ 45)
    (hDisjoint : Disjoint A D) (hACard : A.card = 2) (hDCard : D.card = 2)
    (hAProd : (∏ p ∈ A, p) = a) (hDProd : (∏ p ∈ D, p) = d)
    (hA : 10 ^ 799 < a) (hD : 10 ^ 799 < d)
    (hOther : ∀ p ∈ A ∪ D, p ≠ x → 10 ^ 45 < p) :
    ∃ u v z : ℕ, 10 ^ 754 < u ∧ 10 ^ 45 < v ∧ v < z ∧ 10 ^ 399 < z ∧
      A ∪ D = {x, u, v, z} ∧ a = x * u ∧ d = v * z := by
  have hErase : (A.erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hxA, hACard]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hErase
  have huErase : u ∈ A.erase x := hu ▸ Finset.mem_singleton_self u
  have hxu : x ≠ u := (Finset.mem_erase.mp huErase).1.symm
  have hAPair : A = {x, u} := by
    calc
      A = insert x (A.erase x) := (Finset.insert_erase hxA).symm
      _ = _ := by rw [hu]
  obtain ⟨f, g, hfg, hDPair⟩ := Finset.card_eq_two.mp hDCard
  obtain ⟨v, z, hvz, hDOrdered⟩ : ∃ v z, v < z ∧ D = {v, z} := by
    rcases lt_or_gt_of_ne hfg with hLt | hGt
    · exact ⟨f, g, hLt, hDPair⟩
    · exact ⟨g, f, hGt, hDPair.trans (Finset.pair_comm f g)⟩
  have hvD : v ∈ D := hDOrdered ▸ Finset.mem_insert_self _ _
  have hvx : v ≠ x := fun h => (Finset.disjoint_left.mp hDisjoint hxA) (h ▸ hvD)
  have hvBig : 10 ^ 45 < v := hOther v (Finset.mem_union_right _ hvD) hvx
  have hAEq : a = x * u := by rw [← hAProd, hAPair, Finset.prod_pair hxu]
  have hDEq : d = v * z := by rw [← hDProd, hDOrdered, Finset.prod_pair hvz.ne]
  have huBig : 10 ^ 754 < u := by
    by_contra! huLe
    have hBound := (Nat.mul_le_mul hxSmall huLe).trans
      (by decide +kernel : (10 : ℕ) ^ 45 * 10 ^ 754 ≤ 10 ^ 799)
    exact hA.not_ge (hAEq.symm ▸ hBound)
  have hzBig : 10 ^ 399 < z := by
    by_contra! hzLe
    have hBound := (Nat.mul_le_mul (hvz.le.trans hzLe) hzLe).trans
      (by decide +kernel : (10 : ℕ) ^ 399 * 10 ^ 399 ≤ 10 ^ 799)
    exact hD.not_ge (hDEq.symm ▸ hBound)
  refine ⟨u, v, z, huBig, hvBig, hvz, hzBig, ?_, hAEq, hDEq⟩
  rw [hAPair, hDOrdered]
  ext p
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]

/-- Two composite factors with a total of four prime divisors pair the
unique small divisor with one large prime. The remaining primes form
the other factor. -/
theorem sophie_block_pairs_of_one_small {T : Finset ℕ} {X a d : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDvd : X ∣ ∏ p ∈ T, p) (hProd : a * d = X)
    (hANonprime : ¬ a.Prime) (hDNonprime : ¬ d.Prime)
    (hA : 10 ^ 799 < a) (hD : 10 ^ 799 < d)
    (hSupport : (T.filter (fun p => p ∣ X)).card = 4)
    (hSmall : ((T.filter (fun p => p ≤ 10 ^ 45)).filter (fun p => p ∣ X)).card = 1) :
    ∃ x ∈ T, ∃ u ∈ T, ∃ v ∈ T, ∃ z ∈ T, x ≤ 10 ^ 45 ∧ x ∣ X ∧
      10 ^ 754 < u ∧ 10 ^ 45 < v ∧ v < z ∧ 10 ^ 399 < z ∧
      ({x, u, v, z} : Finset ℕ).card = 4 ∧ T.filter (fun p => p ∣ X) = {x, u, v, z} ∧
      ((a = x * u ∧ d = v * z) ∨ (d = x * u ∧ a = v * z)) := by
  let support (k : ℕ) := T.filter (fun p => p ∣ k)
  let S := (support X).filter (fun p => p ≤ 10 ^ 45)
  have hAD : a * d ∣ ∏ p ∈ T, p := hProd.symm ▸ hDvd
  have hADvd : a ∣ ∏ p ∈ T, p := (dvd_mul_right a d).trans hAD
  have hDDvd : d ∣ ∏ p ∈ T, p := (dvd_mul_left d a).trans hAD
  have hOne : (1 : ℕ) < 10 ^ 799 := by decide +kernel
  have hACard : 2 ≤ (support a).card :=
    two_le_support_card hPrime hADvd (hOne.trans hA) hANonprime
  have hDCard : 2 ≤ (support d).card :=
    two_le_support_card hPrime hDDvd (hOne.trans hD) hDNonprime
  have hDisjoint : Disjoint (support a) (support d) :=
    disjoint_support_of_coprime hPrime (coprime_of_mul_dvd_prime_product hPrime hAD)
  have hCover : support X = support a ∪ support d := by
    ext p
    simp only [support, Finset.mem_union, Finset.mem_filter, ← hProd]
    constructor
    · rintro ⟨hp, hDvd⟩
      exact ((hPrime p hp).dvd_mul.mp hDvd).imp (fun ha => ⟨hp, ha⟩) (fun hd => ⟨hp, hd⟩)
    · rintro (⟨hp, ha⟩ | ⟨hp, hd⟩)
      · exact ⟨hp, ha.trans (dvd_mul_right a d)⟩
      · exact ⟨hp, hd.trans (dvd_mul_left d a)⟩
  have hCardSum : (support a).card + (support d).card = 4 := by
    rw [← Finset.card_union_of_disjoint hDisjoint, ← hCover]
    exact hSupport
  have hFirstCard : (support a).card = 2 := by omega
  have hSecondCard : (support d).card = 2 := by omega
  have hFirstProd : (∏ p ∈ support a, p) = a := prime_divisor_filter_product_eq hPrime hADvd
  have hSecondProd : (∏ p ∈ support d, p) = d := prime_divisor_filter_product_eq hPrime hDDvd
  have hSmallCard : S.card = 1 := by
    change ((T.filter (fun p => p ∣ X)).filter (fun p => p ≤ 10 ^ 45)).card = 1
    rw [Finset.filter_comm]
    exact hSmall
  obtain ⟨x, hS⟩ := Finset.card_eq_one.mp hSmallCard
  have hxS : x ∈ S := hS ▸ Finset.mem_singleton_self x
  obtain ⟨hxSupport, hxSmall⟩ := Finset.mem_filter.mp hxS
  obtain ⟨hxT, hxDvd⟩ := Finset.mem_filter.mp hxSupport
  have hOther (p : ℕ) (hp : p ∈ support X) (hpx : p ≠ x) : 10 ^ 45 < p := by
    by_contra! hpSmall
    have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hp, hpSmall⟩
    rw [hS, Finset.mem_singleton] at hpS
    exact hpx hpS
  have hPair : ∃ u v z : ℕ, 10 ^ 754 < u ∧ 10 ^ 45 < v ∧ v < z ∧ 10 ^ 399 < z ∧
      support X = {x, u, v, z} ∧ ((a = x * u ∧ d = v * z) ∨ (d = x * u ∧ a = v * z)) := by
    rw [hCover] at hxSupport
    rcases Finset.mem_union.mp hxSupport with hxA | hxD
    · obtain ⟨u, v, z, hu, hv, hvz, hz, hSet, ha, hd⟩ :=
        pairs_with_small_first hxA hxSmall hDisjoint hFirstCard hSecondCard hFirstProd hSecondProd
          hA hD (fun p hp => hOther p (hCover ▸ hp))
      exact ⟨u, v, z, hu, hv, hvz, hz, hCover.trans hSet, Or.inl ⟨ha, hd⟩⟩
    · have hCover' : support X = support d ∪ support a := hCover.trans (Finset.union_comm _ _)
      obtain ⟨u, v, z, hu, hv, hvz, hz, hSet, hd, ha⟩ :=
        pairs_with_small_first hxD hxSmall hDisjoint.symm hSecondCard hFirstCard hSecondProd hFirstProd
          hD hA (fun p hp => hOther p (hCover' ▸ hp))
      exact ⟨u, v, z, hu, hv, hvz, hz, hCover'.trans hSet, Or.inr ⟨hd, ha⟩⟩
  obtain ⟨u, v, z, hu, hv, hvz, hz, hSet, hFactors⟩ := hPair
  have hMemT {p : ℕ} (hp : p ∈ ({x, u, v, z} : Finset ℕ)) : p ∈ T :=
    (Finset.mem_filter.mp (hSet ▸ hp)).1
  have hCard : ({x, u, v, z} : Finset ℕ).card = 4 := by
    rw [← hSet]
    exact hSupport
  exact ⟨x, hxT, u, hMemT (by simp), v, hMemT (by simp), z, hMemT (by simp),
    hxSmall, hxDvd, hu, hv, hvz, hz, hCard, hSet, hFactors⟩

#print axioms sophie_block_pairs_of_one_small

end OMA.Erdos1052Z11SophieBlockPairs
