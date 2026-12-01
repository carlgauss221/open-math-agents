import Erdos1052Z11FiveLargeBinarySupport
import Erdos1052Z11ExteriorSeedQuotients

namespace OMA.Erdos1052Z11SmallSeedPrimePacking

open scoped BigOperators
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)

private theorem two_le_support_card {T : Finset ℕ} {x : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDvd : x ∣ ∏ p ∈ T, p)
    (hx : 1 < x) (hComposite : ¬ x.Prime) :
    2 ≤ (T.filter (fun p => p ∣ x)).card := by
  let D := T.filter (fun p => p ∣ x)
  change 2 ≤ D.card
  have hProduct : (∏ p ∈ D, p) = x := prime_divisor_filter_product_eq hPrime hDvd
  by_contra! hFew
  have hNonempty : 0 < D.card := by
    by_contra! hEmpty
    have hD : D = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hD, Finset.prod_empty] at hProduct
    omega
  obtain ⟨p, hD⟩ := Finset.card_eq_one.mp (by omega : D.card = 1)
  have hpD : p ∈ D := hD ▸ Finset.mem_singleton_self p
  have hpPrime := hPrime p (Finset.mem_filter.mp hpD).1
  rw [hD, Finset.prod_singleton] at hProduct
  exact hComposite (hProduct ▸ hpPrime)

private theorem disjoint_support_of_coprime {T : Finset ℕ} {x y : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hCoprime : x.Coprime y) :
    Disjoint (T.filter (fun p => p ∣ x)) (T.filter (fun p => p ∣ y)) := by
  refine Finset.disjoint_left.mpr ?_
  intro p hpX hpY
  obtain ⟨hpT, hpDivX⟩ := Finset.mem_filter.mp hpX
  have hpDvd := Nat.dvd_gcd hpDivX (Finset.mem_filter.mp hpY).2
  rw [hCoprime.gcd_eq_one] at hpDvd
  exact (hPrime p hpT).not_dvd_one hpDvd

/-- Three composite seed factors use at least six distinct primes.
With room for at most six large primes, every large prime outside the seed
requires at least one small seed prime. -/
theorem small_seed_count_ge_large_nonseed_count {T : Finset ℕ} {A B Y : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hDvd : A * B * Y ∣ ∏ p ∈ T, p)
    (hA : 1 < A) (hB : 1 < B) (hY : 1 < Y)
    (hNA : ¬ A.Prime) (hNB : ¬ B.Prime) (hNY : ¬ Y.Prime)
    (hG : (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6) :
    let G := T.filter (fun p => 10 ^ 45 < p)
    let S := T.filter (fun p => p ≤ 10 ^ 45)
    let N := G.filter (fun p => ¬ p ∣ A * B * Y)
    N.card ≤ (S.filter (fun p => p ∣ A * B * Y)).card := by
  dsimp only
  let X := A * B * Y
  let support := fun x : ℕ => T.filter (fun p => p ∣ x)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let N := G.filter (fun p => ¬ p ∣ X)
  change N.card ≤ (S.filter (fun p => p ∣ X)).card
  change G.card ≤ 6 at hG
  have hAB : A * B ∣ X := dvd_mul_right (A * B) Y
  have hAY : A * Y ∣ X := by
    change A * Y ∣ A * B * Y
    rw [Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left A (dvd_mul_left Y B)
  have hBY : B * Y ∣ X := by
    change B * Y ∣ A * B * Y
    rw [Nat.mul_assoc]
    exact dvd_mul_left (B * Y) A
  have hDA : A ∣ X := (dvd_mul_right A B).trans hAB
  have hDB : B ∣ X := (dvd_mul_left B A).trans hAB
  have hDY : Y ∣ X := dvd_mul_left Y (A * B)
  have hCardA : 2 ≤ (support A).card := two_le_support_card hPrime (hDA.trans hDvd) hA hNA
  have hCardB : 2 ≤ (support B).card := two_le_support_card hPrime (hDB.trans hDvd) hB hNB
  have hCardY : 2 ≤ (support Y).card := two_le_support_card hPrime (hDY.trans hDvd) hY hNY
  have hDisjointAB : Disjoint (support A) (support B) :=
    disjoint_support_of_coprime hPrime (coprime_of_mul_dvd_prime_product hPrime (hAB.trans hDvd))
  have hDisjointAY : Disjoint (support A) (support Y) :=
    disjoint_support_of_coprime hPrime (coprime_of_mul_dvd_prime_product hPrime (hAY.trans hDvd))
  have hDisjointBY : Disjoint (support B) (support Y) :=
    disjoint_support_of_coprime hPrime (coprime_of_mul_dvd_prime_product hPrime (hBY.trans hDvd))
  have hSub {c : ℕ} (hc : c ∣ X) : support c ⊆ support X :=
    Finset.monotone_filter_right T (fun _ _ h => h.trans hc)
  have hUnion : support A ∪ support B ∪ support Y ⊆ support X :=
    Finset.union_subset (Finset.union_subset (hSub hDA) (hSub hDB)) (hSub hDY)
  have hSix : 6 ≤ (support X).card := by
    have hUnionCard := Finset.card_le_card hUnion
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hDisjointAY, hDisjointBY⟩),
      Finset.card_union_of_disjoint hDisjointAB] at hUnionCard
    omega
  have hLargeSmall : (G.filter (fun p => p ∣ X)).card +
      (S.filter (fun p => p ∣ X)).card = (support X).card := by
    change ((T.filter (fun p => 10 ^ 45 < p)).filter (fun p => p ∣ X)).card +
      ((T.filter (fun p => p ≤ 10 ^ 45)).filter (fun p => p ∣ X)).card = (support X).card
    rw [Finset.filter_comm (fun p => 10 ^ 45 < p) (fun p => p ∣ X) T,
      Finset.filter_comm (fun p => p ≤ 10 ^ 45) (fun p => p ∣ X) T]
    simpa only [support, not_lt] using
      Finset.card_filter_add_card_filter_not (s := support X) (fun p => 10 ^ 45 < p)
  have hLargePartition : (G.filter (fun p => p ∣ X)).card + N.card = G.card :=
    Finset.card_filter_add_card_filter_not (s := G) (fun p => p ∣ X)
  omega

#print axioms small_seed_count_ge_large_nonseed_count

end OMA.Erdos1052Z11SmallSeedPrimePacking
