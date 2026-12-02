import Erdos1052Z11ExteriorSeedQuotients
import Erdos1052Z11FiveLargeBinarySupport

namespace OMA.Erdos1052Z11TwoBinaryBlockCofactor

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

/-- Each block has a large factor. When their total large support consists of
two designated primes, the cofactor at the second prime uses small factors. -/
theorem two_binary_block_cofactor {T S G : Finset ℕ} {A D p q : ℕ}
    (hPrime : ∀ x ∈ T, x.Prime) (hT : S ∪ G = T)
    (hA : (∏ x ∈ S, x) < A) (hD : (∏ x ∈ S, x) < D)
    (hProd : A * D ∣ ∏ x ∈ T, x)
    (hPair : G.filter (fun x => x ∣ A * D) = {p, q}) :
    ∃ a b d : ℕ, ((a = A ∧ b = D) ∨ (a = D ∧ b = A)) ∧
      p ∣ a ∧ b = q * d ∧ d ∣ ∏ x ∈ S.filter (fun x => x ∣ A * D), x := by
  have hST : S ⊆ T := hT ▸ Finset.subset_union_left
  have hGT : G ⊆ T := hT ▸ Finset.subset_union_right
  have small_support {x : ℕ} (hNoLarge : ∀ z ∈ G, ¬ z ∣ x) :
      T.filter (fun z => z ∣ x) ⊆ S := by
    intro z hz
    obtain ⟨hzT, hzDvd⟩ := Finset.mem_filter.mp hz
    have hzUnion : z ∈ S ∪ G := hT.symm ▸ hzT
    exact (Finset.mem_union.mp hzUnion).elim id (fun hzG => (hNoLarge z hzG hzDvd).elim)
  have hp : p ∈ G.filter (fun x => x ∣ A * D) := hPair.symm ▸ Finset.mem_insert_self _ _
  obtain ⟨hpG, hpDvd⟩ := Finset.mem_filter.mp hp
  have hpPrime := hPrime p (hGT hpG)
  have oriented {a b : ℕ} (hAB : a * b = A * D)
      (hb : (∏ x ∈ S, x) < b) (hpA : p ∣ a) :
      ∃ d : ℕ, b = q * d ∧ d ∣ ∏ x ∈ S.filter (fun x => x ∣ A * D), x := by
    have hABProd : a * b ∣ ∏ x ∈ T, x := hAB.symm ▸ hProd
    have hbSeed : b ∣ A * D := hAB ▸ dvd_mul_left b a
    have hbProd : b ∣ ∏ x ∈ T, x := hbSeed.trans hProd
    have hCop := coprime_of_mul_dvd_prime_product hPrime hABProd
    have p_not_dvd_b (hpB : p ∣ b) : False := by
      have hOne := Nat.dvd_gcd hpA hpB
      rw [hCop.gcd_eq_one] at hOne
      exact hpPrime.ne_one (Nat.dvd_one.mp hOne)
    have in_pair {x : ℕ} (hxG : x ∈ G) (hxB : x ∣ b) : x ∈ ({p, q} : Finset ℕ) :=
      hPair ▸ Finset.mem_filter.mpr ⟨hxG, hxB.trans hbSeed⟩
    obtain ⟨x, hxG, hxB⟩ : ∃ x ∈ G, x ∣ b := by
      by_contra! hNo
      have hFact := prime_divisor_filter_product_eq hPrime hbProd
      exact hb.not_ge (hFact ▸ Finset.prod_le_prod_of_subset_of_one_le' (small_support hNo)
        (fun z hz _ => (hPrime z (hST hz)).pos))
    have hqB : q ∣ b := by
      rcases Finset.mem_insert.mp (in_pair hxG hxB) with hx | hx
      · exact (p_not_dvd_b (hx ▸ hxB)).elim
      · exact Finset.mem_singleton.mp hx ▸ hxB
    obtain ⟨d, hd⟩ := hqB
    have hdB : d ∣ b := hd.symm ▸ dvd_mul_left d q
    have hqD : Nat.Coprime q d := coprime_of_mul_dvd_prime_product hPrime (hd ▸ hbProd)
    have hNoLarge : ∀ z ∈ G, ¬ z ∣ d := by
      intro z hzG hzD
      have hzB := hzD.trans hdB
      rcases Finset.mem_insert.mp (in_pair hzG hzB) with hz | hz
      · exact p_not_dvd_b (hz ▸ hzB)
      · have hzPrime := hPrime z (hGT hzG)
        have hzEq : z = q := Finset.mem_singleton.mp hz
        have hOne := Nat.dvd_gcd (hzEq.symm ▸ dvd_refl q : z ∣ q) hzD
        rw [hqD.gcd_eq_one] at hOne
        exact hzPrime.ne_one (Nat.dvd_one.mp hOne)
    have hSubset : T.filter (fun x => x ∣ d) ⊆ S.filter (fun x => x ∣ A * D) := by
      intro z hz
      exact Finset.mem_filter.mpr ⟨small_support hNoLarge hz,
        (Finset.mem_filter.mp hz).2.trans (hdB.trans hbSeed)⟩
    refine ⟨d, hd, ?_⟩
    rw [← prime_divisor_filter_product_eq hPrime (hdB.trans hbProd)]
    exact Finset.prod_dvd_prod_of_subset _ _ id hSubset
  rcases hpPrime.dvd_mul.mp hpDvd with hpa | hpd
  · obtain ⟨d, hd, hDvd⟩ := oriented rfl hD hpa
    exact ⟨A, D, d, Or.inl ⟨rfl, rfl⟩, hpa, hd, hDvd⟩
  · obtain ⟨d, hd, hDvd⟩ := oriented (mul_comm D A) hA hpd
    exact ⟨D, A, d, Or.inr ⟨rfl, rfl⟩, hpd, hd, hDvd⟩

#print axioms two_binary_block_cofactor

end OMA.Erdos1052Z11TwoBinaryBlockCofactor
