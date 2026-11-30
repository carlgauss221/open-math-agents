import Erdos1052Z11SaturatedBlockOutsideFactors

namespace OMA.Erdos1052Z11ThreeSeedBlockTail

open scoped BigOperators
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open private exists_factor_outside_prefix from Erdos1052Z11SeparateListFactorsOutsidePrefix

/-- Exterior representatives of the three blocks determine the tail
and leave their three cofactors in the prefix product. -/
theorem three_seed_blocks_and_nonseed_partition_of_representatives {T U : Finset ℕ} {r a b y : ℕ}
    (hU : U ⊆ T) (hPrime : ∀ p ∈ T, p.Prime) (hTail : (T \ U).card ≤ 4)
    (hr : r ∈ T \ U) (hrNo : ¬ r ∣ a * b * y) (hDvd : a * b * y ∣ ∏ p ∈ T, p)
    (ha : ∃ p ∈ T \ U, p ∣ a) (hb : ∃ p ∈ T \ U, p ∣ b) (hy : ∃ p ∈ T \ U, p ∣ y) :
    ∃ u ∈ T \ U, ∃ v ∈ T \ U, ∃ c ∈ T \ U, ∃ da db dy : ℕ,
      a = u * da ∧ b = v * db ∧ y = c * dy ∧
      da ∣ (∏ p ∈ U, p) ∧ db ∣ (∏ p ∈ U, p) ∧ dy ∣ (∏ p ∈ U, p) ∧
      T \ U = {r, u, v, c} ∧
      (∀ w : ℕ → ℕ, (∑ p ∈ T \ U, w p) = w r + w u + w v + w c) ∧
      da * db * dy ∣ ∏ p ∈ U, p := by
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨v, hv, hvb⟩ := hb
  obtain ⟨c, hc, hcy⟩ := hy
  have exterior_prime {p : ℕ} (hp : p ∈ T \ U) : p.Prime :=
    hPrime p (Finset.mem_sdiff.mp hp).1
  have distinct {p q A B : ℕ} (hp : p ∈ T \ U) (hpA : p ∣ A) (hqB : q ∣ B)
      (hAB : A * B ∣ ∏ p ∈ T, p) : p ≠ q := by
    rintro rfl
    have hCoprime := coprime_of_mul_dvd_prime_product hPrime hAB
    exact ((exterior_prime hp).coprime_iff_not_dvd.mp (hCoprime.coprime_dvd_left hpA)) hqB
  have hAB : a * b ∣ a * b * y := dvd_mul_right _ _
  have hA : a ∣ a * b * y := (dvd_mul_right a b).trans hAB
  have hB : b ∣ a * b * y := (dvd_mul_left b a).trans hAB
  have hY : y ∣ a * b * y := dvd_mul_left _ _
  have huv : u ≠ v := distinct hu hua hvb (hAB.trans hDvd)
  have huc : u ≠ c := distinct hu hua hcy ((show a * y ∣ a * b * y from ⟨b, by ac_rfl⟩).trans hDvd)
  have hvc : v ≠ c := distinct hv hvb hcy ((show b * y ∣ a * b * y from ⟨a, by ac_rfl⟩).trans hDvd)
  have r_ne {p : ℕ} (hp : p ∣ a * b * y) : r ≠ p := by
    rintro rfl
    exact hrNo hp
  have hRNotMem : r ∉ ({u, v, c} : Finset ℕ) :=
    by simp [r_ne (hua.trans hA), r_ne (hvb.trans hB), r_ne (hcy.trans hY)]
  have hUNotMem : u ∉ ({v, c} : Finset ℕ) := by simp [huv, huc]
  have hVNotMem : v ∉ ({c} : Finset ℕ) := by simp [hvc]
  have hCover : T \ U = {r, u, v, c} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.insert_subset hr
        (Finset.insert_subset hu (Finset.insert_subset hv (Finset.singleton_subset_iff.mpr hc)))
    · rw [Finset.card_insert_of_notMem hRNotMem, Finset.card_insert_of_notMem hUNotMem,
        Finset.card_insert_of_notMem hVNotMem, Finset.card_singleton]
      exact hTail
  have hProdT : (∏ p ∈ T, p) = r * ((u * v * c) * ∏ p ∈ U, p) := by
    rw [← Finset.prod_sdiff (f := fun p : ℕ => p) hU, hCover,
      Finset.prod_insert hRNotMem, Finset.prod_insert hUNotMem,
      Finset.prod_insert hVNotMem, Finset.prod_singleton]
    ac_rfl
  have hDvdRest : a * b * y ∣ (u * v * c) * ∏ p ∈ U, p :=
    ((exterior_prime hr).coprime_iff_not_dvd.mpr hrNo).symm.dvd_of_dvd_mul_left (hProdT ▸ hDvd)
  obtain ⟨da, hAEq⟩ := hua
  obtain ⟨db, hBEq⟩ := hvb
  obtain ⟨dy, hYEq⟩ := hcy
  have hBlocks : a * b * y = (u * v * c) * (da * db * dy) := by
    rw [hAEq, hBEq, hYEq]
    ac_rfl
  have hRepPos : 0 < u * v * c :=
    Nat.mul_pos (Nat.mul_pos (exterior_prime hu).pos (exterior_prime hv).pos) (exterior_prime hc).pos
  have hAll : da * db * dy ∣ ∏ p ∈ U, p :=
    Nat.dvd_of_mul_dvd_mul_left hRepPos (hBlocks ▸ hDvdRest)
  have hda := ((dvd_mul_right da db).trans (dvd_mul_right (da * db) dy)).trans hAll
  have hdb := ((dvd_mul_left db da).trans (dvd_mul_right (da * db) dy)).trans hAll
  have hdy := (dvd_mul_left dy (da * db)).trans hAll
  refine ⟨u, hu, v, hv, c, hc, da, db, dy, hAEq, hBEq, hYEq, hda, hdb, hdy, hCover, ?_, hAll⟩
  intro w
  simp only [hCover, Finset.sum_insert hRNotMem, Finset.sum_insert hUNotMem,
    Finset.sum_insert hVNotMem, Finset.sum_singleton, add_assoc]

/-- Three blocks above the prefix product occupy one exterior prime each,
and the product of their cofactors divides the prefix product. -/
theorem three_seed_blocks_and_nonseed_partition_with_cofactor_product {T U : Finset ℕ} {r a b y : ℕ}
    (hU : U ⊆ T) (hPrime : ∀ p ∈ T, p.Prime) (hTail : (T \ U).card ≤ 4)
    (hr : r ∈ T \ U) (hrNo : ¬ r ∣ a * b * y) (hDvd : a * b * y ∣ ∏ p ∈ T, p)
    (ha : (∏ p ∈ U, p) < a) (hb : (∏ p ∈ U, p) < b) (hy : (∏ p ∈ U, p) < y) :
    ∃ u ∈ T \ U, ∃ v ∈ T \ U, ∃ c ∈ T \ U, ∃ da db dy : ℕ,
      a = u * da ∧ b = v * db ∧ y = c * dy ∧
      da ∣ (∏ p ∈ U, p) ∧ db ∣ (∏ p ∈ U, p) ∧ dy ∣ (∏ p ∈ U, p) ∧
      T \ U = {r, u, v, c} ∧
      (∀ w : ℕ → ℕ, (∑ p ∈ T \ U, w p) = w r + w u + w v + w c) ∧
      da * db * dy ∣ ∏ p ∈ U, p := by
  have hAB : a * b ∣ a * b * y := dvd_mul_right _ _
  have hA := (dvd_mul_right a b).trans (hAB.trans hDvd)
  have hB := (dvd_mul_left b a).trans (hAB.trans hDvd)
  have hY := (dvd_mul_left y (a * b)).trans hDvd
  exact three_seed_blocks_and_nonseed_partition_of_representatives hU hPrime hTail hr hrNo hDvd
    (exists_factor_outside_prefix hU hPrime hA ha)
    (exists_factor_outside_prefix hU hPrime hB hb)
    (exists_factor_outside_prefix hU hPrime hY hy)

/-- Three blocks exceeding the prefix product occupy exactly the three
available exterior primes besides the prime dividing none of the blocks. -/
theorem three_seed_blocks_and_nonseed_partition {T U : Finset ℕ} {r a b y : ℕ}
    (hU : U ⊆ T) (hPrime : ∀ p ∈ T, p.Prime) (hTail : (T \ U).card ≤ 4)
    (hr : r ∈ T \ U) (hrNo : ¬ r ∣ a * b * y) (hDvd : a * b * y ∣ ∏ p ∈ T, p)
    (ha : (∏ p ∈ U, p) < a) (hb : (∏ p ∈ U, p) < b) (hy : (∏ p ∈ U, p) < y) :
    ∃ u ∈ T \ U, ∃ v ∈ T \ U, ∃ c ∈ T \ U, ∃ da db dy : ℕ,
      a = u * da ∧ b = v * db ∧ y = c * dy ∧
      da ∣ (∏ p ∈ U, p) ∧ db ∣ (∏ p ∈ U, p) ∧ dy ∣ (∏ p ∈ U, p) ∧
      T \ U = {r, u, v, c} ∧
      ∀ w : ℕ → ℕ, (∑ p ∈ T \ U, w p) = w r + w u + w v + w c := by
  obtain ⟨u, hu, v, hv, c, hc, da, db, dy, hAEq, hBEq, hYEq, hda, hdb, hdy, hCover, hSum, _⟩ :=
    three_seed_blocks_and_nonseed_partition_with_cofactor_product hU hPrime hTail hr hrNo hDvd ha hb hy
  exact ⟨u, hu, v, hv, c, hc, da, db, dy, hAEq, hBEq, hYEq, hda, hdb, hdy, hCover, hSum⟩

#print axioms three_seed_blocks_and_nonseed_partition_of_representatives
#print axioms three_seed_blocks_and_nonseed_partition_with_cofactor_product
#print axioms three_seed_blocks_and_nonseed_partition

end OMA.Erdos1052Z11ThreeSeedBlockTail
