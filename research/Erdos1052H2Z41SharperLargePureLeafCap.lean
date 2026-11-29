import Erdos1052H2Z41LargePureLeafCap

namespace OMA.Erdos1052Z41With26407

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound B_nonneg)
open private ratio split_product shifted_fiber_bound from Erdos1052H2Z41With26407Cap

private def pureShift (j : ℕ) : ℕ := #[50, 46, 36, 36, 25, 24, 15, 11, 5].getD j 0

private def pureFiberCap (j : ℕ) : ℚ :=
  if j < 9 then
    let u : ℕ := 2 ^ pureShift j * 41 ^ j
    (u : ℚ) / ((u : ℚ) - 2)
  else (41 : ℚ) ^ 9 / ((41 : ℚ) ^ 9 - 3)

private def pureExceptions : Finset ℕ :=
  {1481512583167, 9728213485567, 38912853942271, 12464273528383}

private theorem small_pure_leaf_in_exceptions {k j : ℕ}
    (hj : j < 9) (hk : 1 ≤ k) (hks : k ≤ pureShift j)
    (hlo : 1000000000000 ≤ 2 ^ k * 41 ^ j - 1) (hp : (2 ^ k * 41 ^ j - 1).Prime) :
    2 ^ k * 41 ^ j - 1 ∈ pureExceptions := by
  interval_cases j <;> norm_num [pureShift] at hks
  all_goals interval_cases k <;> norm_num at hlo
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1099511627775) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 13367 ∣ 2199023255551) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4398046511103) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 431 ∣ 8796093022207) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 17592186044415) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 35184372088831) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 70368744177663) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 2351 ∣ 140737488355327) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 281474976710655) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 127 ∣ 562949953421311) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1125899906842623) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1408749273087) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 2817498546175) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5634997092351) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 11269994184703) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 22539988369407) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 45079976738815) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 90159953477631) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 83 ∣ 180319906955263) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 360639813910527) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 721279627821055) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1442559255642111) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7057 ∣ 2885118511284223) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1804960006143) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 113 ∣ 3609920012287) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 7219840024575) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 14439680049151) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 28879360098303) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 17 ∣ 57758720196607) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 115517440393215) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1156302503935) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2312605007871) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 4625210015743) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 9250420031487) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 18500840062975) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 37001680125951) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 37 ∣ 74003360251903) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 148006720503807) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 296013441007615) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 592026882015231) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 1999 ∣ 1184053764030463) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2368107528060927) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 4736215056121855) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 2963025166335) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 5926050332671) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 11852100665343) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 263399 ∣ 23704201330687) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 47408402661375) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 73 ∣ 94816805322751) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 1898187997183) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 3796375994367) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 7592751988735) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 15185503977471) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 251 ∣ 30371007954943) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 60742015909887) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 121484031819775) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 242968063639551) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 277 ∣ 485936127279103) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 971872254558207) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 1943744509116415) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1216026685695) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 2432053371391) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 4864106742783) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 19456426971135) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 77825707884543) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 155651415769087) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 1558034191047) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 3116068382095) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 6232136764191) (by decide) (by decide) hp).elim
  · decide
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 24928547056767) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 5 ∣ 49857094113535) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 99714188227071) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 631 ∣ 199428376454143) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 398856752908287) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 47 ∣ 15969850458241) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 31939700916483) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 7 ∣ 63879401832967) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 127758803665935) (by decide) (by decide) hp).elim
  · exact (Nat.not_prime_of_dvd_of_lt (by decide : 73 ∣ 255517607331871) (by decide) (by decide) hp).elim
private theorem pure_fiber_cap_large {T : Finset ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hLarge : ∀ p ∈ T, 1000000000000 ≤ p)
    (hExc : ∀ p ∈ T, p ∉ pureExceptions)
    (hform : ∀ p ∈ T, ∃ k j, 1 ≤ k ∧ p + 1 = 2 ^ k * 41 ^ j) :
    ∏ p ∈ T, ratio p ≤ ∏ j ∈ Finset.range 10, pureFiberCap j := by
  classical
  choose! K J hKJ using hform
  let g := fun p => min (J p) 9
  let D := fun j => T.filter (fun p => g p = j)
  have hmap : ∀ p ∈ T, g p ∈ Finset.range 10 := by
    intro p _
    exact Finset.mem_range.mpr (by dsimp [g]; omega)
  have hsplit : ∏ p ∈ T, ratio p = ∏ j ∈ Finset.range 10, ∏ p ∈ D j, ratio p :=
    (Finset.prod_fiberwise_of_maps_to hmap ratio).symm
  rw [hsplit]
  apply Finset.prod_le_prod
  · intro j _
    apply Finset.prod_nonneg
    intro p hp
    have hpT := (Finset.mem_filter.mp hp).1
    exact B_nonneg (hPrime p hpT).one_lt.le
  intro j hj
  have hjlt := Finset.mem_range.mp hj
  by_cases hj9 : j = 9
  · subst j
    simp only [pureFiberCap, if_neg (by decide : ¬ 9 < 9)]
    apply zleaf_bound (z := 41) (by decide) 9 (by decide)
    intro p hp
    obtain ⟨hpT, hpj⟩ := Finset.mem_filter.mp hp
    have hjval : min (J p) 9 = 9 := hpj
    exact ⟨K p, J p, (hKJ p hpT).1, (by omega), (hKJ p hpT).2⟩
  have hjSmall : j < 9 := by omega
  have hpos : 3 ≤ 2 ^ pureShift j * 41 ^ j := by
    interval_cases j <;> decide
  simp only [pureFiberCap, if_pos hjSmall]
  refine shifted_fiber_bound hpos ?_
  intro p hp
  obtain ⟨hpT, hpj⟩ := Finset.mem_filter.mp hp
  change min (J p) 9 = j at hpj
  have hJ : J p = j := by omega
  obtain ⟨hk, heq⟩ := hKJ p hpT
  rw [hJ] at heq
  refine ⟨K p, ?_, heq⟩
  by_contra! hks
  have hpEq : p = 2 ^ K p * 41 ^ j - 1 := by omega
  have hExcP := small_pure_leaf_in_exceptions hjSmall hk hks (hpEq ▸ hLarge p hpT)
    (hpEq ▸ hPrime p hpT)
  exact hExc p hpT (hpEq.symm ▸ hExcP)

set_option maxHeartbeats 2000000 in
/-- A pure leaf has p + 1 of the form 2^i * 41^j. The total ratio weight
of pure leaves above 10^12 is at most one plus 19 / 10^13. -/
theorem sharper_large_pure_leaf_product_bound {T : Finset ℕ}
    (hPrime : ∀ p ∈ T, p.Prime) (hLarge : ∀ p ∈ T, 1000000000000 ≤ p)
    (hform : ∀ p ∈ T, ∃ k j, 1 ≤ k ∧ p + 1 = 2 ^ k * 41 ^ j) :
    ∏ p ∈ T, ((p : ℚ) + 1) / ((p : ℚ) - 1) ≤ 1 + 19 / (10 : ℚ) ^ 13 := by
  classical
  change ∏ p ∈ T, ratio p ≤ _
  let R := T.filter (fun p => p ∉ pureExceptions)
  have hR (p : ℕ) (hp : p ∈ R) : p ∈ T := (Finset.mem_filter.mp hp).1
  have hweight : ∀ p ∈ T, 1 ≤ ratio p ∧ ratio p ≤ ratio p := by
    intro p hp
    constructor
    · unfold ratio
      have hlt : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by have := hLarge p hp; omega)
      rw [le_div_iff₀ (sub_pos.mpr hlt)]
      linarith
    · rfl
  have hExc : ∀ p ∈ pureExceptions, 1 ≤ ratio p := by
    intro p hp
    simp only [pureExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> norm_num [ratio]
  have hsplit := split_product ratio hweight hExc
  have htail := pure_fiber_cap_large (T := R) (fun p hp => hPrime p (hR p hp))
    (fun p hp => hLarge p (hR p hp)) (fun _ hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => hform p (hR p hp))
  have hExc0 : 0 ≤ ∏ p ∈ pureExceptions, ratio p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (hExc p hp)
  refine hsplit.trans ((mul_le_mul_of_nonneg_left htail hExc0).trans ?_)
  norm_num [ratio, pureFiberCap, pureShift, pureExceptions, Finset.prod_range_succ,
    Finset.prod_insert, Finset.prod_singleton]

end OMA.Erdos1052Z41With26407
