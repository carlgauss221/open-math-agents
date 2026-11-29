import Erdos1052H2Z23With16927And524287

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.Erdos1052Z23Suppliers (has_supplier_of_mod_four_three supplier_1685503_sharp)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)

/-- The prime 1685503 is supplied by a unique simple prime in this branch. -/
theorem unique_supplier_of_1685503 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : extendedCore ⊆ P) (h168 : 1685503 ∈ P) :
    ∃! p : ℕ, p ∈ P ∧ 1685503 ∣ p + 1 ∧ 862977535 ≤ p := by
  have hm' : 2 ∣ m := by omega
  obtain ⟨p, hp, hd⟩ := has_supplier_of_mod_four_three hP E hm' he h168 (by decide)
  have hB : largeCasePrimes ⊆ P := (by decide : largeCasePrimes ⊆ extendedCore).trans hC
  have hlo := supplier_1685503_sharp hP E hm hB hp hd
  refine ⟨p, ⟨hp, hd, hlo⟩, ?_⟩
  have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
    fun r hr hrdiv => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrdiv))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  intro q hq
  exact F3 1685503 (hP _ h168).1 (by decide) (by decide) q hq.1 p hp hq.2.1 hd

end OMA.Erdos1052Z23With16927And524287
