import Erdos1052Z11Core45SeedCoreOrders
import Erdos1052Z11NearSecondCandidates
import Erdos1052Z11NearSecondChecks

namespace OMA.Erdos1052Z11NearPrefixSeedCandidates

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearMinimumCandidates (nearMinimumCandidates)
open OMA.Erdos1052Z11NearSecondCandidates (nearSecondCandidates)
open OMA.Erdos1052Z11NearSecondChecks (near_second_checks)
open OMA.Erdos1052Z11NearSecondData (closeSecondLimit)
open OMA.Erdos1052Z11NearEightCandidates (nearEightCoreCandidates nearEightSourcePairs)
open private no_seed_divisor_of_order from Erdos1052Z11Core45SeedCoreOrders
open private no_even_seed_of_mod_four from Erdos1052Z11UniqueSource46137211

/-- The close prime and the candidate first and second minima after it. -/
def nearPrefixCandidates (b c : ℕ) : Finset ℕ :=
  insert c (nearMinimumCandidates b c ∪
    (nearMinimumCandidates b c).biUnion (nearSecondCandidates b c))

private def candidatesOneModFour : Finset ℕ :=
  {13479447061990845223993, 107835577906855462346497, 456295952696918576534533,
   842465452428012702013, 891203123142730227457, 1360574061077725959937,
   1149339649797187947661, 10884592478940280645777, 17383762203182467708417}

/-- A superset of the second minima obtained by dropping the abundance and source-reuse tests. -/
private def rawSecondCandidates (b c : ℕ) : Finset ℕ :=
  nearEightCoreCandidates b c 3 ∪
    ((nearEightSourcePairs b c 3).filter fun row =>
      row.1 ∈ nearMinimumCandidates b c).image Prod.snd

private theorem close_first_residue_cases :
    ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ p ∈ insert c (nearMinimumCandidates b c),
      p % 4 = 3 ∨ p ∈ candidatesOneModFour := by
  decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
private theorem raw_second_residue_cases :
    ∀ b ∈ partners, ∀ c ∈ closePrimes, ∀ p ∈ rawSecondCandidates b c,
      p % 4 = 3 ∨ p ∈ candidatesOneModFour ∨
        p = 53917788955420250865421 ∨ 531 * 10 ^ 21 ≤ p := by
  decide +kernel

set_option maxRecDepth 14000 in
private theorem extra_second_row_checked :
    ∀ b ∈ partners, ∀ c ∈ closePrimes,
      closeSecondLimit b c 222800780807521697791 ≤ 53917788955420250865421 ∧
      53917788955420250865421 ∉ nearEightCoreCandidates b c 3 ∧
      ∀ row ∈ nearEightSourcePairs b c 3,
        row.2 = 53917788955420250865421 → row.1 = 222800780807521697791 := by
  decide +kernel

private theorem second_residue_cases {b c q p : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hq : q ∈ nearMinimumCandidates b c)
    (hp : p ∈ nearSecondCandidates b c q) :
    p % 4 = 3 ∨ p ∈ candidatesOneModFour := by
  unfold nearSecondCandidates at hp
  obtain ⟨hRaw, _, _, hCut, _, _⟩ := Finset.mem_filter.mp hp
  have hShape : p ∈ nearEightCoreCandidates b c 3 ∨ (q, p) ∈ nearEightSourcePairs b c 3 := by
    rcases Finset.mem_union.mp hRaw with hCore | hSupplier
    · exact Or.inl hCore
    · obtain ⟨⟨d, x⟩, hPair, hEq⟩ := Finset.mem_image.mp hSupplier
      obtain ⟨hPair, hParent⟩ := Finset.mem_filter.mp hPair
      change d = q at hParent
      change x = p at hEq
      subst d
      subst x
      exact Or.inr hPair
  have hpRaw : p ∈ rawSecondCandidates b c := by
    unfold rawSecondCandidates
    rcases hShape with hCore | hPair
    · exact Finset.mem_union_left _ hCore
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(q, p), Finset.mem_filter.mpr ⟨hPair, hq⟩, rfl⟩)
  rcases raw_second_residue_cases b hb c hc p hpRaw with h3 | hOne | rfl | hLarge
  · exact Or.inl h3
  · exact Or.inr hOne
  · obtain ⟨hLimit, hNotCore, hParent⟩ := extra_second_row_checked b hb c hc
    rcases hShape with hCore | hSource
    · exact (hNotCore hCore).elim
    · have hqEq : q = 222800780807521697791 := hParent _ hSource rfl
      rw [hqEq] at hCut
      exact (not_lt_of_ge hLimit hCut).elim
  · have hLimit : closeSecondLimit b c q ≤ 531 * 10 ^ 21 :=
      (near_second_checks hb hc hq).2.1
    exact (not_lt_of_ge hLarge (hCut.trans_le hLimit)).elim

private theorem near_residue_cases {b c p : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hp : p ∈ nearPrefixCandidates b c) :
    p % 4 = 3 ∨ p ∈ candidatesOneModFour := by
  unfold nearPrefixCandidates at hp
  rcases Finset.mem_insert.mp hp with hEq | hUnion
  · subst p
    exact close_first_residue_cases b hb c hc c (Finset.mem_insert_self _ _)
  rcases Finset.mem_union.mp hUnion with hpFirst | hpSecond
  · exact close_first_residue_cases b hb c hc p (Finset.mem_insert.mpr (Or.inr hpFirst))
  · obtain ⟨q, hq, hpSecond⟩ := Finset.mem_biUnion.mp hpSecond
    exact second_residue_cases hb hc hq hpSecond

/-- The close prefix cannot contain a divisor of the binary seed under the index exclusions. -/
theorem near_candidate_not_dvd_binary {b c p m : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hpList : p ∈ nearPrefixCandidates b c)
    (hpPrime : p.Prime) (hmEven : m % 2 = 0)
    (hm3 : ¬ 3 ∣ m) (hm11 : ¬ 11 ∣ m) (hm31 : ¬ 31 ∣ m) :
    ¬ p ∣ 2 ^ m + 1 := by
  rcases near_residue_cases hb hc hpList with hp3 | hCases
  · exact no_even_seed_of_mod_four hpPrime hp3 hmEven
  simp only [candidatesOneModFour, Finset.mem_insert, Finset.mem_singleton] at hCases
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact no_seed_divisor_of_order (a := 2) hpPrime (by decide : Nat.Prime 11)
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hm11
  · exact no_seed_divisor_of_order (a := 2) hpPrime (by decide : Nat.Prime 11)
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hm11
  · exact no_seed_divisor_of_order (a := 2) hpPrime (by decide : Nat.Prime 31)
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hm31
  all_goals
    exact no_seed_divisor_of_order (a := 2) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) hm3

set_option maxRecDepth 4096 in
/-- Under the index exclusions, the only close-prefix divisor of the eleven seed is 842465452428012702013. -/
theorem near_candidate_dvd_eleven_eq {b c p e : ℕ}
    (hb : b ∈ partners) (hc : c ∈ closePrimes) (hpList : p ∈ nearPrefixCandidates b c)
    (hpPrime : p.Prime) (heEven : e % 2 = 0)
    (he3 : ¬ 3 ∣ e) (he5 : ¬ 5 ∣ e) (he439 : ¬ 439 ∣ e)
    (hd : p ∣ 1 + 11 ^ e) : p = 842465452428012702013 := by
  have hd' : p ∣ 11 ^ e + 1 := by simpa only [Nat.add_comm] using hd
  rcases near_residue_cases hb hc hpList with hp3 | hCases
  · exact (no_even_seed_of_mod_four hpPrime hp3 heEven hd').elim
  simp only [candidatesOneModFour, Finset.mem_insert, Finset.mem_singleton] at hCases
  rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he3 hd').elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he3 hd').elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he3 hd').elim
  · rfl
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he3 hd').elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he3 hd').elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_five
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he5 hd').elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime Nat.prime_three
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he3 hd').elim
  · exact (no_seed_divisor_of_order (a := 11) hpPrime (by decide : Nat.Prime 439)
      (by decide) (by decide) (by decide) (by
        reduce_mod_char
        decide +kernel) he439 hd').elim

end OMA.Erdos1052Z11NearPrefixSeedCandidates
