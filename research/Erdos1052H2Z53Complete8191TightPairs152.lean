import Erdos1052H2Z53Complete8191Next152Cases

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)

/-- The three pairs with the strongest remaining-prime cutoffs. -/
def tightPairsAfter152450047 : Finset (ℕ × ℕ) :=
  {(1462302223, 2944909171), (1778058367, 2147477503), (1778058367, 2147483647)}

/-- The cutoff for each tight pair with one of the three further small suppliers. -/
def floorAfterTightPairAndSource (a b r : ℕ) : ℕ :=
  if a = 1462302223 then
    if r = 23556639487 then 33839098062 else if r = 28451979781 then 27132953523 else 21655555172
  else if b = 2147477503 then
    if r = 23556639487 then 40160689564 else if r = 28451979781 then 31052131397 else 24081365991
  else
    if r = 23556639487 then 40158540884 else if r = 28451979781 then 31050846828 else 24080593415

private theorem tight_pair_source_product :
    ∀ ab ∈ tightPairsAfter152450047, ∀ r ∈ ({23556639487, 28451979781, 38722222303} : Finset ℕ),
      (2 : ℚ) ≤ (1 + 1 / ((floorAfterTightPairAndSource ab.1 ab.2 r - 1 : ℕ) : ℚ)) *
        (∏ p ∈ insert r (insert ab.1 (insert ab.2 coreAfter152450047)), (1 + 1 / (p : ℚ))) := by
  decide +kernel

/-- Any further prime has the conditional cutoff for the given tight pair and supplier. -/
theorem additional_prime_floor_after_tight_pair_and_source {m e a b r : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hCore : coreAfter152450047 ⊆ P)
    (ha : a ∈ P) (hb : b ∈ P) (hr : r ∈ P)
    (hab : (a, b) ∈ tightPairsAfter152450047)
    (hrS : r ∈ ({23556639487, 28451979781, 38722222303} : Finset ℕ)) :
    ∀ p ∈ P, p ∉ insert r (insert a (insert b coreAfter152450047)) →
      floorAfterTightPairAndSource a b r ≤ p := by
  intro p hp hpC
  have hS := Finset.insert_subset hr (Finset.insert_subset ha (Finset.insert_subset hb hCore))
  have hl := lower_prod_cutoff hP (by norm_num : Nat.Prime 53) E hS
    (tight_pair_source_product (a,b) hab r hrS) p hp hpC
  change floorAfterTightPairAndSource a b r - 1 < p at hl
  omega

/-- The two smallest candidates supplying 1048573 cannot both occur. -/
theorem not_mem_28451979781_of_mem_2147477503 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (h104 : 1048573 ∈ P) (h2147 : 2147477503 ∈ P) : 28451979781 ∉ P := by
  intro h2845
  have hz : Nat.Prime 53 := by norm_num
  have hK : ∀ a : ℕ, a.Prime → a ∣ 53 ^ e → a ∈ ({53} : Finset ℕ) := fun a ha hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq ha hz).mp (ha.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  exact (by decide : (2147477503 : ℕ) ≠ 28451979781)
    (F3 1048573 (hP _ h104).1 (by decide) (by decide) _ h2147 _ h2845 (by decide) (by decide))

end OMA.Erdos1052Z53With421.Branch8191
