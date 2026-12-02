import Erdos1052Z11SmallSeedPrimePacking
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ThreeLargeBinaryBlockSplit

open scoped BigOperators
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open private disjoint_support_of_coprime two_le_support_card from Erdos1052Z11SmallSeedPrimePacking

set_option exponentiation.threshold 640 in
/-- Three large factors of two composite blocks split between the blocks as one and two.
If there is only one small factor, it is in the block with one large factor. -/
theorem three_large_binary_block_split {T S G : Finset ℕ} {A B : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hSG : Disjoint S G) (hT : S ∪ G = T)
    (hSmall : ∀ p ∈ S, p ≤ 10 ^ 45) (hCardS : S.card ≤ 14)
    (hA : 10 ^ 630 < A) (hB : 10 ^ 630 < B)
    (hCompA : ¬ A.Prime) (hCompB : ¬ B.Prime)
    (hProd : A * B ∣ ∏ p ∈ T, p) (hCard : (G.filter (fun p => p ∣ A * B)).card = 3) :
    ∃ a b p q r s t : ℕ, ((a = A ∧ b = B) ∨ (a = B ∧ b = A)) ∧
      G.filter (fun p => p ∣ A * B) = {p, q, r} ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
      a = p * s ∧ b = q * r * t ∧ s ≤ 10 ^ (45 * (S.filter (fun p => p ∣ A * B)).card) ∧
      0 < t ∧ ((S.filter (fun p => p ∣ A * B)).card = 1 → t = 1) := by
  let small (x : ℕ) := S.filter (fun p => p ∣ x)
  let large (x : ℕ) := G.filter (fun p => p ∣ x)
  have hST : S ⊆ T := hT ▸ Finset.subset_union_left
  have hGT : G ⊆ T := hT ▸ Finset.subset_union_right
  have hSPrime (p : ℕ) (hp : p ∈ S) : p.Prime := hPrime p (hST hp)
  have hGPrime (p : ℕ) (hp : p ∈ G) : p.Prime := hPrime p (hGT hp)
  have hPartition (x : ℕ) : T.filter (fun p => p ∣ x) = large x ∪ small x := by
    change T.filter (fun p => p ∣ x) = G.filter (fun p => p ∣ x) ∪ S.filter (fun p => p ∣ x)
    rw [← hT, Finset.filter_union, Finset.union_comm]
  have hSeparated (x : ℕ) : Disjoint (large x) (small x) :=
    hSG.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hFactors {x : ℕ} (hx : x ∣ ∏ p ∈ T, p) :
      x = (∏ p ∈ large x, p) * ∏ p ∈ small x, p := calc
    x = ∏ p ∈ T.filter (fun p => p ∣ x), p := (prime_divisor_filter_product_eq hPrime hx).symm
    _ = ∏ p ∈ large x ∪ small x, p := by rw [hPartition]
    _ = _ := Finset.prod_union (hSeparated x)
  have hSmallProduct (x : ℕ) : (∏ p ∈ small x, p) ≤ 10 ^ (45 * (small x).card) := by
    rw [pow_mul]
    exact Finset.prod_le_pow_card (small x) id (10 ^ 45) fun p hp =>
      hSmall p (Finset.mem_filter.mp hp).1
  have hLargePos {x : ℕ} (hx : x ∣ ∏ p ∈ T, p) (hxBig : 10 ^ 630 < x) :
      0 < (large x).card := by
    by_contra! hZero
    have hEmpty : large x = ∅ := Finset.card_eq_zero.mp (by omega)
    have hEq := hFactors hx
    rw [hEmpty, Finset.prod_empty, one_mul] at hEq
    have hCardCap : (small x).card ≤ 14 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hCardS
    have hExponent : 45 * (small x).card ≤ 630 := Nat.mul_le_mul_left 45 hCardCap
    rw [hEq] at hxBig
    exact hxBig.not_ge ((hSmallProduct x).trans (Nat.pow_le_pow_right (by decide) hExponent))
  have hLargeUnion (x y : ℕ) : large (x * y) = large x ∪ large y := by
    ext p
    simp only [large, Finset.mem_filter, Finset.mem_union]
    by_cases hp : p ∈ G
    · simp only [hp, true_and]
      exact (hGPrime p hp).dvd_mul
    · simp [hp]
  have hPosA := hLargePos ((dvd_mul_right A B).trans hProd) hA
  have hPosB := hLargePos ((dvd_mul_left B A).trans hProd) hB
  have hCopAB := coprime_of_mul_dvd_prime_product hPrime hProd
  have hLargeDisAB : Disjoint (large A) (large B) := disjoint_support_of_coprime hGPrime hCopAB
  change (large (A * B)).card = 3 at hCard
  rw [hLargeUnion, Finset.card_union_of_disjoint hLargeDisAB] at hCard
  obtain ⟨a, b, hOrder, haCard, hbCard⟩ : ∃ a b,
      ((a = A ∧ b = B) ∨ (a = B ∧ b = A)) ∧ (large a).card = 1 ∧ (large b).card = 2 := by
    by_cases hSingle : (large A).card = 1
    · exact ⟨A, B, Or.inl ⟨rfl, rfl⟩, hSingle, by omega⟩
    · exact ⟨B, A, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
  have hAB : a * b = A * B := by
    rcases hOrder with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, Nat.mul_comm B A]
  have haComp : ¬ a.Prime := by
    rcases hOrder with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hCompA
    · exact hCompB
  have haBig : 1 < a := by
    have hPower : 1 ≤ (10 : ℕ) ^ 630 := Nat.succ_le_of_lt (Nat.pow_pos (by decide))
    rcases hOrder with ⟨ha, _⟩ | ⟨ha, _⟩
    · exact ha.symm ▸ hPower.trans_lt hA
    · exact ha.symm ▸ hPower.trans_lt hB
  have hABProd : a * b ∣ ∏ p ∈ T, p := hAB.symm ▸ hProd
  have haProd : a ∣ ∏ p ∈ T, p := (dvd_mul_right a b).trans hABProd
  have hbProd : b ∣ ∏ p ∈ T, p := (dvd_mul_left b a).trans hABProd
  have hCop := coprime_of_mul_dvd_prime_product hPrime hABProd
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp haCard
  obtain ⟨q, r, hqr, hqrSet⟩ := Finset.card_eq_two.mp hbCard
  have hLargeSet : large (A * B) = {p, q, r} := by
    rw [← hAB, hLargeUnion, hp, hqrSet, Finset.singleton_union]
  have hLargeDis : Disjoint (large a) (large b) := disjoint_support_of_coprime hGPrime hCop
  rw [hp, hqrSet] at hLargeDis
  obtain ⟨hpq, hpr⟩ : p ≠ q ∧ p ≠ r := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
      Finset.disjoint_singleton_left.mp hLargeDis
  let s := ∏ u ∈ small a, u
  let t := ∏ u ∈ small b, u
  have haEq : a = p * s := by
    simpa only [hp, Finset.prod_singleton, s] using hFactors haProd
  have hbEq : b = q * r * t := by
    simpa only [hqrSet, Finset.prod_pair hqr, t] using hFactors hbProd
  have hSmallSub {x : ℕ} (hx : x ∣ a * b) : small x ⊆ small (A * B) :=
    Finset.monotone_filter_right S fun _ _ hd => hd.trans (hAB ▸ hx)
  have haSub := hSmallSub (dvd_mul_right a b)
  have hbSub := hSmallSub (dvd_mul_left b a)
  have hsCap : s ≤ 10 ^ (45 * (small (A * B)).card) :=
    (hSmallProduct a).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left 45 (Finset.card_le_card haSub)))
  have htPos : 0 < t := Finset.prod_pos fun u hu => (hSPrime u (Finset.mem_filter.mp hu).1).pos
  refine ⟨a, b, p, q, r, s, t, hOrder, hLargeSet, hpq, hpr, hqr, haEq, hbEq, hsCap, htPos, ?_⟩
  intro hOne
  change (small (A * B)).card = 1 at hOne
  have haCount := two_le_support_card hPrime haProd haBig haComp
  rw [hPartition, Finset.card_union_of_disjoint (hSeparated a), haCard] at haCount
  have hSmallDis : Disjoint (small a) (small b) := disjoint_support_of_coprime hSPrime hCop
  have hSmallCount := Finset.card_le_card (Finset.union_subset haSub hbSub)
  rw [Finset.card_union_of_disjoint hSmallDis, hOne] at hSmallCount
  have hEmpty : small b = ∅ := Finset.card_eq_zero.mp (by omega)
  simp [t, hEmpty]

#print axioms three_large_binary_block_split

end OMA.Erdos1052Z11ThreeLargeBinaryBlockSplit
