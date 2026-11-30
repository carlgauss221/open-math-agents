import Erdos1052Z11Core45SeedCoreOrders
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FarSeedIndex842465452428012702013

open private no_seed_divisor_of_order from Erdos1052Z11Core45SeedCoreOrders

set_option maxRecDepth 4096

private theorem prime_1647379 : Nat.Prime 1647379 := by
  refine lucas_primality 1647379 (2 : ZMod 1647379) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 1647379 - 1 = [2 ^ 1, 3 ^ 4, 10169 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem prime_1959017 : Nat.Prime 1959017 := by
  refine lucas_primality 1959017 (3 : ZMod 1959017) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 1959017 - 1 = [2 ^ 3, 244877 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem prime_1923437106000029 : Nat.Prime 1923437106000029 := by
  refine lucas_primality 1923437106000029 (2 : ZMod 1923437106000029) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 1923437106000029 - 1 = [2 ^ 2, 149 ^ 1, 1647379 ^ 1, 1959017 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact prime_1647379 | exact prime_1959017 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

private theorem prime_70205454369001058501 : Nat.Prime 70205454369001058501 := by
  refine lucas_primality 70205454369001058501 (2 : ZMod 70205454369001058501) (by reduce_mod_char) ?_
  intro q hq hd
  have hfactor : 70205454369001058501 - 1 = [2 ^ 2, 5 ^ 3, 73 ^ 1, 1923437106000029 ^ 1].prod := by norm_num
  rw [hfactor] at hd
  obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;>
    rw [(Nat.prime_dvd_prime_iff_eq hq (by first | exact prime_1923437106000029 | norm_num)).mp (hq.dvd_of_dvd_pow hqx)] <;>
    (reduce_mod_char; decide)

/-- The first candidate for the eleven seed forces a prime divisor of the exponent. -/
theorem eleven_early_candidate_forces_index {e : ℕ}
    (hp : Nat.Prime 842465452428012702013)
    (he : 842465452428012702013 ∣ 1 + 11 ^ e) :
    70205454369001058501 ∣ e := by
  by_contra hNo
  have hpm : 842465452428012702013 - 1 = 12 * 70205454369001058501 := by decide
  have hqDvd : 70205454369001058501 ∣ 842465452428012702013 - 1 := by
    rw [hpm]
    exact dvd_mul_left _ _
  have hDvd : 842465452428012702013 ∣ 11 ^ e + 1 := by
    simpa only [Nat.add_comm] using he
  exact (no_seed_divisor_of_order (a := 11) hp prime_70205454369001058501
    (by decide) hqDvd (by decide +kernel) (by
      rw [show (842465452428012702013 - 1) / 70205454369001058501 = 12 by decide]
      reduce_mod_char
      decide +kernel) hNo) hDvd

end OMA.Erdos1052Z11FarSeedIndex842465452428012702013
