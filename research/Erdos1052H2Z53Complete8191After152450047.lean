import Erdos1052H2Z53Complete8191SourceChain

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)

/-- The cutoff after the smallest extra and one further small source. -/
def floorAfter152450047AndSource (p : ℕ) : ℕ :=
  if p = 1462302223 then 2429711256 else if p = 1778058367 then 1876125204 else 1587901256

private theorem source_floor_product :
    ∀ p ∈ ({1462302223, 1778058367, 2147477503} : Finset ℕ),
      (2 : ℚ) ≤ (1 + 1 / ((floorAfter152450047AndSource p - 1 : ℕ) : ℚ)) *
        (∏ x ∈ insert p (insert 152450047 complete8191SourceChainCore), (1 + 1 / (x : ℚ))) := by
  decide +kernel

/-- With the extra 152450047 and a small source present, every remaining
simple prime satisfies the respective enlarged cutoff. -/
theorem additional_prime_floor_after_152450047_and_source {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ r ∈ P, (r + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ r ∈ P, r)
    (hCore : complete8191SourceChainCore ⊆ P) (h152 : 152450047 ∈ P)
    (hp : p ∈ P) (hpS : p ∈ ({1462302223, 1778058367, 2147477503} : Finset ℕ)) :
    ∀ q ∈ P, q ∉ insert p (insert 152450047 complete8191SourceChainCore) →
      floorAfter152450047AndSource p ≤ q := by
  intro q hq hn
  have hS := Finset.insert_subset hp (Finset.insert_subset h152 hCore)
  have h := lower_prod_cutoff hP (by norm_num : Nat.Prime 53) E hS (source_floor_product p hpS) q hq hn
  omega

end OMA.Erdos1052Z53With421.Branch8191
