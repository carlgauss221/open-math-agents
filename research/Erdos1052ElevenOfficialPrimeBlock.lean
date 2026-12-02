import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring

-- Primality theorems and witnesses from CataP97's Erdős #1052 development.

/-! A partial-factorization primality certificate for the repeated-11 branch. -/

namespace Erdos1052Pocklington

private theorem full_multiplicity_of_order {m o q : ℕ} (hm : m ≠ 0) (hq : q.Prime)
    (hD : o ∣ m) (hO : ¬ o ∣ m/q) :
    m.factorization q = o.factorization q := by
  obtain ⟨t, rfl⟩ := hD
  have ho : o ≠ 0 := fun hz => hm (by rw [hz, zero_mul])
  have ht : t ≠ 0 := fun hz => hm (by rw [hz, mul_zero])
  rw [Nat.factorization_mul ho ht, Finsupp.coe_add, Pi.add_apply]
  have hNo : ¬ q ∣ t := by
    intro hqt
    obtain ⟨v, hv⟩ := hqt
    apply hO
    refine ⟨v, ?_⟩
    rw [hv, Nat.mul_left_comm o q]
    exact Nat.mul_div_cancel_left _ hq.pos
  rw [Nat.factorization_eq_zero_of_not_dvd hNo, add_zero]

/-- Pocklington's criterion. Only a divisor of n-1 greater than the square
root is needed. Each witnessing power minus one is a unit modulo n. -/
theorem prime_of_large_factor {n F : ℕ} (hn : 2 ≤ n) (hF : F ∣ n-1)
    (hBig : n < F^2)
    (hCert : ∀ q, q.Prime → q ∣ F → ∃ a : ZMod n,
      a^(n-1) = 1 ∧ IsUnit (a^((n-1)/q)-1)) :
    n.Prime := by
  by_contra hComposite
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let _ : Fact p.Prime := ⟨hp⟩
  let f : ZMod n →+* ZMod p := ZMod.castHom (Nat.minFac_dvd n) (ZMod p)
  have hSq : p^2 ≤ n := Nat.minFac_sq_le_self (by omega) hComposite
  have hm : n-1 ≠ 0 := by omega
  have hp0 : p-1 ≠ 0 := by have := hp.two_le; omega
  have hF0 : F ≠ 0 := fun hz => hm (by simpa [hz] using hF)
  have hFV := (Nat.factorization_le_iff_dvd hF0 hm).mpr hF
  have hFD : F ∣ p-1 := by
    apply (Nat.factorization_le_iff_dvd hF0 hp0).mp
    intro q
    by_cases hz : F.factorization q = 0
    · omega
    have hq : q.Prime := by
      by_contra hNot
      exact hz (Nat.factorization_eq_zero_of_not_prime _ hNot)
    obtain ⟨a, hOne, hUnit⟩ := hCert q hq (Nat.dvd_of_factorization_pos hz)
    have hOne' : (f a)^(n-1) = 1 := by simpa only [map_pow, map_one] using congrArg f hOne
    have hNe : f a ≠ 0 := by
      intro hZero
      rw [hZero, zero_pow hm] at hOne'
      exact zero_ne_one hOne'
    have hNotOne : (f a)^((n-1)/q) ≠ 1 := by
      intro he
      apply (hUnit.map f).ne_zero
      simp only [map_sub, map_pow, map_one, he, sub_self]
    let o := orderOf (f a)
    have hoD : o ∣ n-1 := orderOf_dvd_iff_pow_eq_one.mpr hOne'
    have hoN : ¬ o ∣ (n-1)/q := fun hd =>
      hNotOne (orderOf_dvd_iff_pow_eq_one.mp hd)
    have hoP : o ∣ p-1 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hNe)
    have hoNZ : o ≠ 0 := fun hZero => hm (by simpa [hZero] using hoD)
    have hEq := full_multiplicity_of_order hm hq hoD hoN
    have hPV := (Nat.factorization_le_iff_dvd hoNZ hp0).mpr hoP
    change F.factorization q ≤ (p-1).factorization q
    exact (hFV q).trans (hEq ▸ hPV q)
  have hSize := (Nat.le_of_dvd (Nat.pos_of_ne_zero hp0) hFD).trans (Nat.sub_le p 1)
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left hSize 2).trans hSq)) hBig

/-- List form of a partial certificate, with one base for all certified factors. -/
theorem prime_from_partial_factor_list {n : ℕ} (a : ZMod n) (fac : List (ℕ × ℕ))
    (hn : 2 ≤ n)
    (hD : (fac.map (fun q => q.1 ^ q.2)).prod ∣ n-1)
    (hSquare : n < ((fac.map (fun q => q.1 ^ q.2)).prod)^2)
    (hPrime : ∀ q ∈ fac, q.1.Prime)
    (hOne : a^(n-1) = 1)
    (hUnit : ∀ q ∈ fac, IsUnit (a^((n-1)/q.1)-1)) : n.Prime := by
  refine prime_of_large_factor hn hD hSquare ?_
  intro q hq hDiv
  obtain ⟨z, hz, hDvd⟩ := (Prime.dvd_prod_iff hq.prime).mp hDiv
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hz
  have hEq := (Nat.prime_dvd_prime_iff_eq hq (hPrime r hr)).mp (hq.dvd_of_dvd_pow hDvd)
  exact ⟨a, hOne, hEq.symm ▸ hUnit r hr⟩

/-- Witness unit test expressed through an ordinary integer residue. -/
theorem unit_of_coprime_residue {n a k r : ℕ}
    (hCast : (a : ZMod n)^k = (r : ZMod n))
    (hr : 0 < r) (hR : (r-1).Coprime n) :
    IsUnit ((a : ZMod n)^k-1) := by
  rw [hCast]
  simpa only [Nat.cast_sub (show 1 ≤ r from hr), Nat.cast_one] using
    (ZMod.isUnit_iff_coprime _ _).mpr hR



/- The candidate divisors come from FactorDB. Every primality and
   modular computation below is checked by the Lean kernel. -/

set_option maxRecDepth 4096 in
private theorem prime_307 : Nat.Prime 307 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_373 : Nat.Prime 373 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_463 : Nat.Prime 463 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_1117 : Nat.Prime 1117 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_1193 : Nat.Prime 1193 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_1613 : Nat.Prime 1613 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_4327 : Nat.Prime 4327 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_5059 : Nat.Prime 5059 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_6977 : Nat.Prime 6977 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_29683 : Nat.Prime 29683 := by norm_num
set_option maxRecDepth 4096 in
private theorem prime_37123 : Nat.Prime 37123 := by norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_11754469 : Nat.Prime 11754469 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 11754469) [(29683, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_29683
  · rw [show (11754469 - 1 : ℕ) = 11754468 by decide]
    have h := show (((2 : ℕ) : ZMod 11754469) ^ 11754468) =
      ((1 : ℕ) : ZMod 11754469) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 11754469) ^ ((11754469 - 1) / 29683) - 1)
      rw [show (11754469 - 1 : ℕ) / 29683 = 396 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 11754469) ^ 396) =
          ((615361 : ℕ) : ZMod 11754469) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_67810837 : Nat.Prime 67810837 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 67810837) [(5059, 1), (1117, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_5059
    · exact prime_1117
  · rw [show (67810837 - 1 : ℕ) = 67810836 by decide]
    have h := show (((2 : ℕ) : ZMod 67810837) ^ 67810836) =
      ((1 : ℕ) : ZMod 67810837) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 67810837) ^ ((67810837 - 1) / 5059) - 1)
      rw [show (67810837 - 1 : ℕ) / 5059 = 13404 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 67810837) ^ 13404) =
          ((33248321 : ℕ) : ZMod 67810837) from by
            reduce_mod_char)
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 67810837) ^ ((67810837 - 1) / 1117) - 1)
      rw [show (67810837 - 1 : ℕ) / 1117 = 60708 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 67810837) ^ 60708) =
          ((6889621 : ℕ) : ZMod 67810837) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_92987231 : Nat.Prime 92987231 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 92987231) [(4327, 1), (307, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_4327
    · exact prime_307
  · rw [show (92987231 - 1 : ℕ) = 92987230 by decide]
    have h := show (((2 : ℕ) : ZMod 92987231) ^ 92987230) =
      ((1 : ℕ) : ZMod 92987231) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 92987231) ^ ((92987231 - 1) / 4327) - 1)
      rw [show (92987231 - 1 : ℕ) / 4327 = 21490 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 92987231) ^ 21490) =
          ((13824779 : ℕ) : ZMod 92987231) from by
            reduce_mod_char)
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 92987231) ^ ((92987231 - 1) / 307) - 1)
      rw [show (92987231 - 1 : ℕ) / 307 = 302890 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 92987231) ^ 302890) =
          ((11210602 : ℕ) : ZMod 92987231) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_11880396653 : Nat.Prime 11880396653 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 11880396653) [(1613, 1), (463, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_1613
    · exact prime_463
  · rw [show (11880396653 - 1 : ℕ) = 11880396652 by decide]
    have h := show (((2 : ℕ) : ZMod 11880396653) ^ 11880396652) =
      ((1 : ℕ) : ZMod 11880396653) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 11880396653) ^ ((11880396653 - 1) / 1613) - 1)
      rw [show (11880396653 - 1 : ℕ) / 1613 = 7365404 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 11880396653) ^ 7365404) =
          ((6909271115 : ℕ) : ZMod 11880396653) from by
            reduce_mod_char)
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 11880396653) ^ ((11880396653 - 1) / 463) - 1)
      rw [show (11880396653 - 1 : ℕ) / 463 = 25659604 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 11880396653) ^ 25659604) =
          ((4359867439 : ℕ) : ZMod 11880396653) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_23760793307 : Nat.Prime 23760793307 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 23760793307) [(11880396653, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_11880396653
  · rw [show (23760793307 - 1 : ℕ) = 23760793306 by decide]
    have h := show (((2 : ℕ) : ZMod 23760793307) ^ 23760793306) =
      ((1 : ℕ) : ZMod 23760793307) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 23760793307) ^ ((23760793307 - 1) / 11880396653) - 1)
      rw [show (23760793307 - 1 : ℕ) / 11880396653 = 2 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 23760793307) ^ 2) =
          ((4 : ℕ) : ZMod 23760793307) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_1507962899249 : Nat.Prime 1507962899249 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 1507962899249) [(6977, 1), (1193, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_6977
    · exact prime_1193
  · rw [show (1507962899249 - 1 : ℕ) = 1507962899248 by decide]
    have h := show (((2 : ℕ) : ZMod 1507962899249) ^ 1507962899248) =
      ((1 : ℕ) : ZMod 1507962899249) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 1507962899249) ^ ((1507962899249 - 1) / 6977) - 1)
      rw [show (1507962899249 - 1 : ℕ) / 6977 = 216133424 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 1507962899249) ^ 216133424) =
          ((705536886714 : ℕ) : ZMod 1507962899249) from by
            reduce_mod_char)
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 1507962899249) ^ ((1507962899249 - 1) / 1193) - 1)
      rw [show (1507962899249 - 1 : ℕ) / 1193 = 1264009136 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 1507962899249) ^ 1264009136) =
          ((1042222651801 : ℕ) : ZMod 1507962899249) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_11577087997483997 : Nat.Prime 11577087997483997 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 11577087997483997) [(11754469, 1), (373, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_11754469
    · exact prime_373
  · rw [show (11577087997483997 - 1 : ℕ) = 11577087997483996 by decide]
    have h := show (((2 : ℕ) : ZMod 11577087997483997) ^ 11577087997483996) =
      ((1 : ℕ) : ZMod 11577087997483997) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 11577087997483997) ^ ((11577087997483997 - 1) / 11754469) - 1)
      rw [show (11577087997483997 - 1 : ℕ) / 11754469 = 984909484 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 11577087997483997) ^ 984909484) =
          ((2609528428042575 : ℕ) : ZMod 11577087997483997) from by
            reduce_mod_char)
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 11577087997483997) ^ ((11577087997483997 - 1) / 373) - 1)
      rw [show (11577087997483997 - 1 : ℕ) / 373 = 31037769430252 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 11577087997483997) ^ 31037769430252) =
          ((10312829085873468 : ℕ) : ZMod 11577087997483997) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_13928006777524033 : Nat.Prime 13928006777524033 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 13928006777524033) [(23760793307, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_23760793307
  · rw [show (13928006777524033 - 1 : ℕ) = 13928006777524032 by decide]
    have h := show (((2 : ℕ) : ZMod 13928006777524033) ^ 13928006777524032) =
      ((1 : ℕ) : ZMod 13928006777524033) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 13928006777524033) ^ ((13928006777524033 - 1) / 23760793307) - 1)
      rw [show (13928006777524033 - 1 : ℕ) / 23760793307 = 586176 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 13928006777524033) ^ 586176) =
          ((10414895550444439 : ℕ) : ZMod 13928006777524033) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_60452299526829977341 : Nat.Prime 60452299526829977341 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 60452299526829977341) [(67810837, 1), (37123, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_67810837
    · exact prime_37123
  · rw [show (60452299526829977341 - 1 : ℕ) = 60452299526829977340 by decide]
    have h := show (((2 : ℕ) : ZMod 60452299526829977341) ^ 60452299526829977340) =
      ((1 : ℕ) : ZMod 60452299526829977341) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 60452299526829977341) ^ ((60452299526829977341 - 1) / 67810837) - 1)
      rw [show (60452299526829977341 - 1 : ℕ) / 67810837 = 891484343820 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 60452299526829977341) ^ 891484343820) =
          ((39446737231474163981 : ℕ) : ZMod 60452299526829977341) from by
            reduce_mod_char)
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 60452299526829977341) ^ ((60452299526829977341 - 1) / 37123) - 1)
      rw [show (60452299526829977341 - 1 : ℕ) / 37123 = 1628432495402580 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 60452299526829977341) ^ 1628432495402580) =
          ((5264223215357098349 : ℕ) : ZMod 60452299526829977341) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_21283620033217629539178799361 : Nat.Prime 21283620033217629539178799361 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 21283620033217629539178799361) [(60452299526829977341, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_60452299526829977341
  · rw [show (21283620033217629539178799361 - 1 : ℕ) = 21283620033217629539178799360 by decide]
    have h := show (((2 : ℕ) : ZMod 21283620033217629539178799361) ^ 21283620033217629539178799360) =
      ((1 : ℕ) : ZMod 21283620033217629539178799361) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 21283620033217629539178799361) ^ ((21283620033217629539178799361 - 1) / 60452299526829977341) - 1)
      rw [show (21283620033217629539178799361 - 1 : ℕ) / 60452299526829977341 = 352072960 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 21283620033217629539178799361) ^ 352072960) =
          ((19747354017883994057639617213 : ℕ) : ZMod 21283620033217629539178799361) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_3659233404740477018363752843393 : Nat.Prime 3659233404740477018363752843393 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 3659233404740477018363752843393) [(1507962899249, 1), (92987231, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact prime_1507962899249
    · exact prime_92987231
  · rw [show (3659233404740477018363752843393 - 1 : ℕ) = 3659233404740477018363752843392 by decide]
    have h := show (((2 : ℕ) : ZMod 3659233404740477018363752843393) ^ 3659233404740477018363752843392) =
      ((1 : ℕ) : ZMod 3659233404740477018363752843393) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 3659233404740477018363752843393) ^ ((3659233404740477018363752843393 - 1) / 1507962899249) - 1)
      rw [show (3659233404740477018363752843393 - 1 : ℕ) / 1507962899249 = 2426607051514900608 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 3659233404740477018363752843393) ^ 2426607051514900608) =
          ((777892406434970886684777043739 : ℕ) : ZMod 3659233404740477018363752843393) from by
            reduce_mod_char)
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 3659233404740477018363752843393) ^ ((3659233404740477018363752843393 - 1) / 92987231) - 1)
      rw [show (3659233404740477018363752843393 - 1 : ℕ) / 92987231 = 39351998821649792092032 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 3659233404740477018363752843393) ^ 39351998821649792092032) =
          ((972555100511196648815287242216 : ℕ) : ZMod 3659233404740477018363752843393) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_18827439198518071411905641432717 : Nat.Prime 18827439198518071411905641432717 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 18827439198518071411905641432717) [(11577087997483997, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_11577087997483997
  · rw [show (18827439198518071411905641432717 - 1 : ℕ) = 18827439198518071411905641432716 by decide]
    have h := show (((2 : ℕ) : ZMod 18827439198518071411905641432717) ^ 18827439198518071411905641432716) =
      ((1 : ℕ) : ZMod 18827439198518071411905641432717) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 18827439198518071411905641432717) ^ ((18827439198518071411905641432717 - 1) / 11577087997483997) - 1)
      rw [show (18827439198518071411905641432717 - 1 : ℕ) / 11577087997483997 = 1626267261906428 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 18827439198518071411905641432717) ^ 1626267261906428) =
          ((8203287830751782037356378236925 : ℕ) : ZMod 18827439198518071411905641432717) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem prime_18074341630577348555429415775408321 : Nat.Prime 18074341630577348555429415775408321 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 18074341630577348555429415775408321) [(18827439198518071411905641432717, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · exact prime_18827439198518071411905641432717
  · rw [show (18074341630577348555429415775408321 - 1 : ℕ) = 18074341630577348555429415775408320 by decide]
    have h := show (((2 : ℕ) : ZMod 18074341630577348555429415775408321) ^ 18074341630577348555429415775408320) =
      ((1 : ℕ) : ZMod 18074341630577348555429415775408321) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl
    · change IsUnit (((2 : ℕ) : ZMod 18074341630577348555429415775408321) ^ ((18074341630577348555429415775408321 - 1) / 18827439198518071411905641432717) - 1)
      rw [show (18074341630577348555429415775408321 - 1 : ℕ) / 18827439198518071411905641432717 = 960 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 18074341630577348555429415775408321) ^ 960) =
          ((9990835270153929091642664111360788 : ℕ) : ZMod 18074341630577348555429415775408321) from by
            reduce_mod_char)
        (by decide) (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem prime_eleven_r97_factor : Nat.Prime 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) [(18074341630577348555429415775408321, 1), (3659233404740477018363752843393, 1), (21283620033217629539178799361, 1), (13928006777524033, 1)]
  · decide
  · decide
  · decide
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact prime_18074341630577348555429415775408321
    · exact prime_3659233404740477018363752843393
    · exact prime_21283620033217629539178799361
    · exact prime_13928006777524033
  · rw [show (87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1 : ℕ) = 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447360 by decide]
    have h := show (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447360) =
      ((1 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) from by
        reduce_mod_char
    simpa only [Nat.cast_one] using h
  · intro pair hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ ((87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1) / 18074341630577348555429415775408321) - 1)
      rw [show (87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1 : ℕ) / 18074341630577348555429415775408321 = 4861369178754542698645756759355158225752389532189701341444590372565359004954967025854740313660860245652137864587016636367084588522479171573317935072367580184460396160 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ 4861369178754542698645756759355158225752389532189701341444590372565359004954967025854740313660860245652137864587016636367084588522479171573317935072367580184460396160) =
          ((42951978762726176240326187250563168584459383895487946612877359820903653436507319934134685086407332073224595426774656145659271890596449303161874683906204212946213983999259671046732547188518583725907741 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) from by
            reduce_mod_char)
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ ((87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1) / 3659233404740477018363752843393) - 1)
      rw [show (87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1 : ℕ) / 3659233404740477018363752843393 = 24012146154803850477006838819496810998485471955544660970328760716003642434903138183993173292671920866155994833078844408134132505333344994680673461818278023640034951931520 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ 24012146154803850477006838819496810998485471955544660970328760716003642434903138183993173292671920866155994833078844408134132505333344994680673461818278023640034951931520) =
          ((8497055563776079060178418477340042390575517842722121951964797503693948955242167220316245897029265273558565476425002302713930249261707717513733027863049186584349163826979516728120660596424454443371180 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) from by
            reduce_mod_char)
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ ((87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1) / 21283620033217629539178799361) - 1)
      rw [show (87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1 : ℕ) / 21283620033217629539178799361 = 4128341287433018237746309400298740444256622042635900681006456937822246849600278771707761708734918035461756103506204709272708476892623531009010428377291636217430640398853760 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ 4128341287433018237746309400298740444256622042635900681006456937822246849600278771707761708734918035461756103506204709272708476892623531009010428377291636217430640398853760) =
          ((10407898040148415666704204561544213951678656970594396717174875257417881509113914433527178679109818148744535244076988826802728258888780966737320101461625208196823083377842139733946185504114912033348753 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) from by
            reduce_mod_char)
        (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ ((87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1) / 13928006777524033) - 1)
      rw [show (87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361 - 1 : ℕ) / 13928006777524033 = 6308587347254917204378994576166583189498115302148987592821757758989298295796788363182601989693746362462636442462631092334581794518522275532658662438009936025693442098363356542401889920 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) ^ 6308587347254917204378994576166583189498115302148987592821757758989298295796788363182601989693746362462636442462631092334581794518522275532658662438009936025693442098363356542401889920) =
          ((9193794626386346271739438840903252660270884695426831538953244030851779260168830348777290020759571626156519746933811975728588064653484828915863234147872303325170244829822082175162657993097003499969553 : ℕ) : ZMod 87866047329168847122508566560656751008996328245600767712641399035484443518048657891083296197271851959363881767467079186139987944724167607171255918878563448212572368475814142074172455482352477420447361) from by
            reduce_mod_char)
        (by decide) (by decide)


end Erdos1052Pocklington

/-! Numerical certificates for additional repeated-11 residue exclusions. -/

namespace Erdos1052ElevenResidueData

open Erdos1052Pocklington

set_option maxRecDepth 8192 in
theorem prime_2013541 : Nat.Prime 2013541 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 2013541) [(907, 1), (37, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (2013541-1 : ℕ) = 2013540 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 2013541) ^ 2013540) =
        ((1 : ℕ) : ZMod 2013541) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 2013541)^((2013541-1)/907)-1)
      rw [show (2013541-1 : ℕ)/907 = 2220 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 2013541) ^ 2220) =
          ((1208196 : ℕ) : ZMod 2013541) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 2013541)^((2013541-1)/37)-1)
      rw [show (2013541-1 : ℕ)/37 = 54420 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 2013541) ^ 54420) =
          ((229405 : ℕ) : ZMod 2013541) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_2073997 : Nat.Prime 2073997 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 2073997) [(1087, 1), (53, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (2073997-1 : ℕ) = 2073996 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 2073997) ^ 2073996) =
        ((1 : ℕ) : ZMod 2073997) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 2073997)^((2073997-1)/1087)-1)
      rw [show (2073997-1 : ℕ)/1087 = 1908 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 2073997) ^ 1908) =
          ((124617 : ℕ) : ZMod 2073997) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 2073997)^((2073997-1)/53)-1)
      rw [show (2073997-1 : ℕ)/53 = 39132 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 2073997) ^ 39132) =
          ((1171006 : ℕ) : ZMod 2073997) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_2317453 : Nat.Prime 2317453 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 2317453) [(617, 1), (313, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (2317453-1 : ℕ) = 2317452 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 2317453) ^ 2317452) =
        ((1 : ℕ) : ZMod 2317453) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 2317453)^((2317453-1)/617)-1)
      rw [show (2317453-1 : ℕ)/617 = 3756 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 2317453) ^ 3756) =
          ((2095402 : ℕ) : ZMod 2317453) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 2317453)^((2317453-1)/313)-1)
      rw [show (2317453-1 : ℕ)/313 = 7404 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 2317453) ^ 7404) =
          ((952260 : ℕ) : ZMod 2317453) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_3567601 : Nat.Prime 3567601 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 3567601) [(991, 1), (5, 2)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (3567601-1 : ℕ) = 3567600 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 3567601) ^ 3567600) =
        ((1 : ℕ) : ZMod 3567601) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 3567601)^((3567601-1)/991)-1)
      rw [show (3567601-1 : ℕ)/991 = 3600 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 3567601) ^ 3600) =
          ((2728066 : ℕ) : ZMod 3567601) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 3567601)^((3567601-1)/5)-1)
      rw [show (3567601-1 : ℕ)/5 = 713520 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 3567601) ^ 713520) =
          ((627301 : ℕ) : ZMod 3567601) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_4624381 : Nat.Prime 4624381 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 4624381) [(1117, 1), (23, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (4624381-1 : ℕ) = 4624380 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 4624381) ^ 4624380) =
        ((1 : ℕ) : ZMod 4624381) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 4624381)^((4624381-1)/1117)-1)
      rw [show (4624381-1 : ℕ)/1117 = 4140 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 4624381) ^ 4140) =
          ((476654 : ℕ) : ZMod 4624381) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 4624381)^((4624381-1)/23)-1)
      rw [show (4624381-1 : ℕ)/23 = 201060 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 4624381) ^ 201060) =
          ((2119518 : ℕ) : ZMod 4624381) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_5215669 : Nat.Prime 5215669 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 5215669) [(691, 1), (37, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (5215669-1 : ℕ) = 5215668 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 5215669) ^ 5215668) =
        ((1 : ℕ) : ZMod 5215669) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 5215669)^((5215669-1)/691)-1)
      rw [show (5215669-1 : ℕ)/691 = 7548 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 5215669) ^ 7548) =
          ((4065439 : ℕ) : ZMod 5215669) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 5215669)^((5215669-1)/37)-1)
      rw [show (5215669-1 : ℕ)/37 = 140964 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 5215669) ^ 140964) =
          ((3844558 : ℕ) : ZMod 5215669) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_5630533 : Nat.Prime 5630533 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 5630533) [(773, 1), (607, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (5630533-1 : ℕ) = 5630532 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 5630533) ^ 5630532) =
        ((1 : ℕ) : ZMod 5630533) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 5630533)^((5630533-1)/773)-1)
      rw [show (5630533-1 : ℕ)/773 = 7284 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 5630533) ^ 7284) =
          ((3978318 : ℕ) : ZMod 5630533) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 5630533)^((5630533-1)/607)-1)
      rw [show (5630533-1 : ℕ)/607 = 9276 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 5630533) ^ 9276) =
          ((2281254 : ℕ) : ZMod 5630533) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_9248761 : Nat.Prime 9248761 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 9248761) [(1117, 1), (23, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (9248761-1 : ℕ) = 9248760 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 9248761) ^ 9248760) =
        ((1 : ℕ) : ZMod 9248761) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 9248761)^((9248761-1)/1117)-1)
      rw [show (9248761-1 : ℕ)/1117 = 8280 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 9248761) ^ 8280) =
          ((7600168 : ℕ) : ZMod 9248761) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 9248761)^((9248761-1)/23)-1)
      rw [show (9248761-1 : ℕ)/23 = 402120 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 9248761) ^ 402120) =
          ((8472696 : ℕ) : ZMod 9248761) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_11027293 : Nat.Prime 11027293 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 11027293) [(1153, 1), (797, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (11027293-1 : ℕ) = 11027292 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 11027293) ^ 11027292) =
        ((1 : ℕ) : ZMod 11027293) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 11027293)^((11027293-1)/1153)-1)
      rw [show (11027293-1 : ℕ)/1153 = 9564 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 11027293) ^ 9564) =
          ((1198882 : ℕ) : ZMod 11027293) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 11027293)^((11027293-1)/797)-1)
      rw [show (11027293-1 : ℕ)/797 = 13836 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 11027293) ^ 13836) =
          ((6431695 : ℕ) : ZMod 11027293) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_12352297 : Nat.Prime 12352297 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 12352297) [(659, 1), (71, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (12352297-1 : ℕ) = 12352296 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 12352297) ^ 12352296) =
        ((1 : ℕ) : ZMod 12352297) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 12352297)^((12352297-1)/659)-1)
      rw [show (12352297-1 : ℕ)/659 = 18744 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 12352297) ^ 18744) =
          ((11076960 : ℕ) : ZMod 12352297) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 12352297)^((12352297-1)/71)-1)
      rw [show (12352297-1 : ℕ)/71 = 173976 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 12352297) ^ 173976) =
          ((2132392 : ℕ) : ZMod 12352297) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_12983281 : Nat.Prime 12983281 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 12983281) [(1151, 1), (47, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (12983281-1 : ℕ) = 12983280 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 12983281) ^ 12983280) =
        ((1 : ℕ) : ZMod 12983281) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 12983281)^((12983281-1)/1151)-1)
      rw [show (12983281-1 : ℕ)/1151 = 11280 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 12983281) ^ 11280) =
          ((4789236 : ℕ) : ZMod 12983281) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 12983281)^((12983281-1)/47)-1)
      rw [show (12983281-1 : ℕ)/47 = 276240 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 12983281) ^ 276240) =
          ((7697576 : ℕ) : ZMod 12983281) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_16854757 : Nat.Prime 16854757 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 16854757) [(1499, 1), (937, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (16854757-1 : ℕ) = 16854756 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 16854757) ^ 16854756) =
        ((1 : ℕ) : ZMod 16854757) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 16854757)^((16854757-1)/1499)-1)
      rw [show (16854757-1 : ℕ)/1499 = 11244 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 16854757) ^ 11244) =
          ((14549297 : ℕ) : ZMod 16854757) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 16854757)^((16854757-1)/937)-1)
      rw [show (16854757-1 : ℕ)/937 = 17988 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 16854757) ^ 17988) =
          ((10344109 : ℕ) : ZMod 16854757) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_21903109 : Nat.Prime 21903109 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 21903109) [(5869, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · norm_num
  · rw [show (21903109-1 : ℕ) = 21903108 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 21903109) ^ 21903108) =
        ((1 : ℕ) : ZMod 21903109) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · change IsUnit (((2 : ℕ) : ZMod 21903109)^((21903109-1)/5869)-1)
      rw [show (21903109-1 : ℕ)/5869 = 3732 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 21903109) ^ 3732) =
          ((340191 : ℕ) : ZMod 21903109) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_73016679391 : Nat.Prime 73016679391 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 73016679391) [(659, 1), (439, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (73016679391-1 : ℕ) = 73016679390 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 73016679391) ^ 73016679390) =
        ((1 : ℕ) : ZMod 73016679391) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 73016679391)^((73016679391-1)/659)-1)
      rw [show (73016679391-1 : ℕ)/659 = 110799210 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 73016679391) ^ 110799210) =
          ((26453598941 : ℕ) : ZMod 73016679391) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 73016679391)^((73016679391-1)/439)-1)
      rw [show (73016679391-1 : ℕ)/439 = 166325010 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 73016679391) ^ 166325010) =
          ((71443572550 : ℕ) : ZMod 73016679391) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_146033358781 : Nat.Prime 146033358781 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 146033358781) [(659, 1), (439, 1), (179, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · rw [show (146033358781-1 : ℕ) = 146033358780 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 146033358781) ^ 146033358780) =
        ((1 : ℕ) : ZMod 146033358781) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 146033358781)^((146033358781-1)/659)-1)
      rw [show (146033358781-1 : ℕ)/659 = 221598420 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 146033358781) ^ 221598420) =
          ((138425178565 : ℕ) : ZMod 146033358781) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 146033358781)^((146033358781-1)/439)-1)
      rw [show (146033358781-1 : ℕ)/439 = 332650020 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 146033358781) ^ 332650020) =
          ((98062761175 : ℕ) : ZMod 146033358781) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 146033358781)^((146033358781-1)/179)-1)
      rw [show (146033358781-1 : ℕ)/179 = 815828820 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 146033358781) ^ 815828820) =
          ((78809970549 : ℕ) : ZMod 146033358781) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_9553874627449 : Nat.Prime 9553874627449 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 9553874627449) [(24919, 1), (397, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · norm_num
    · norm_num
  · rw [show (9553874627449-1 : ℕ) = 9553874627448 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 9553874627449) ^ 9553874627448) =
        ((1 : ℕ) : ZMod 9553874627449) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl | rfl
    · change IsUnit (((2 : ℕ) : ZMod 9553874627449)^((9553874627449-1)/24919)-1)
      rw [show (9553874627449-1 : ℕ)/24919 = 383397192 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 9553874627449) ^ 383397192) =
          ((1965550355829 : ℕ) : ZMod 9553874627449) from by
            reduce_mod_char) (by decide) (by decide)
    · change IsUnit (((2 : ℕ) : ZMod 9553874627449)^((9553874627449-1)/397)-1)
      rw [show (9553874627449-1 : ℕ)/397 = 24065175384 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 9553874627449) ^ 24065175384) =
          ((3010881621242 : ℕ) : ZMod 9553874627449) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_1643228707 : Nat.Prime 1643228707 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 1643228707) [(663127, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · norm_num
  · rw [show (1643228707-1 : ℕ) = 1643228706 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 1643228707) ^ 1643228706) =
        ((1 : ℕ) : ZMod 1643228707) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · change IsUnit (((2 : ℕ) : ZMod 1643228707)^((1643228707-1)/663127)-1)
      rw [show (1643228707-1 : ℕ)/663127 = 2478 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 1643228707) ^ 2478) =
          ((774532216 : ℕ) : ZMod 1643228707) from by
            reduce_mod_char) (by decide) (by decide)

set_option maxRecDepth 8192 in
theorem prime_6044564215380877 : Nat.Prime 6044564215380877 := by
  apply prime_from_partial_factor_list ((2 : ℕ) : ZMod 6044564215380877) [(1643228707, 1)]
  · decide
  · decide
  · decide
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · exact prime_1643228707
  · rw [show (6044564215380877-1 : ℕ) = 6044564215380876 by decide]
    simpa only [Nat.cast_one] using
      (show (((2 : ℕ) : ZMod 6044564215380877) ^ 6044564215380876) =
        ((1 : ℕ) : ZMod 6044564215380877) from by
          reduce_mod_char)
  · intro pair hPair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hPair
    rcases hPair with rfl
    · change IsUnit (((2 : ℕ) : ZMod 6044564215380877)^((6044564215380877-1)/1643228707)-1)
      rw [show (6044564215380877-1 : ℕ)/1643228707 = 3678468 by decide]
      exact unit_of_coprime_residue
        (show (((2 : ℕ) : ZMod 6044564215380877) ^ 3678468) =
          ((2557830935426236 : ℕ) : ZMod 6044564215380877) from by
            reduce_mod_char) (by decide) (by decide)

end Erdos1052ElevenResidueData
