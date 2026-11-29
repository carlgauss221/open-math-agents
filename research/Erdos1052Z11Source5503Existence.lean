import Erdos1052Z11Source5503At862117

namespace OMA.Erdos1052Z11Source5503Existence

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.Erdos1052Z11Source5503At862117 (source5503_cases_of_balance)

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

private theorem no_square_minus_one :
    (List.range 5503).all (fun r => decide ((r ^ 2 + 1) % 5503 ≠ 0)) = true := by
  decide +kernel

private theorem no_seed5503 (b : ℕ) {t : ℕ} (ht : t % 4 = 2) :
    ¬ 5503 ∣ b ^ t + 1 := by
  intro hd
  have he : t = (t / 2) * 2 := by omega
  have hd' : 5503 ∣ (b ^ (t / 2)) ^ 2 + 1 := by rwa [← pow_mul, ← he]
  let x := b ^ (t / 2)
  let r := x % 5503
  have hr : r < 5503 := Nat.mod_lt _ (by norm_num)
  have hxpow : x ^ 2 % 5503 = r ^ 2 % 5503 := Nat.pow_mod _ _ _
  have hmod : (x ^ 2 + 1) % 5503 = (r ^ 2 + 1) % 5503 := calc
    _ = (x ^ 2 % 5503 + 1 % 5503) % 5503 := Nat.add_mod _ _ _
    _ = (r ^ 2 % 5503 + 1 % 5503) % 5503 := by rw [hxpow]
    _ = _ := (Nat.add_mod _ _ _).symm
  have htest := List.all_eq_true.mp no_square_minus_one r (List.mem_range.mpr hr)
  exact of_decide_eq_true htest (hmod ▸ Nat.mod_eq_zero_of_dvd hd')

/-- The bounds describe the unique actual simple source of 5503. -/
theorem unique_source5503 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : n.factorization 11 % 4 = 2) (hm : padicValNat 2 n % 4 = 2)
    (h223 : 223 ∣ n) (h5503 : 5503 ∣ n) (h862117 : 862117 ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧ 5503 ∣ p + 1 ∧
      ((p = 1397761 ∧ 127 ∣ p + 1) ∨ 3874111 ≤ p) := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hz : Nat.Prime 11 := by decide
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
  have hmem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hppf {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hK : ∀ c : ℕ, c.Prime → c ∣ 11 ^ n.factorization 11 → c ∈ ({11} : Finset ℕ) :=
    fun _ hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hpr : Nat.Prime 5503 := by norm_num
  have h5503P := hmem hpr (by decide) (by decide) h5503
  have hd : 5503 ∣ ∏ p ∈ P, (p + 1) := by
    have hd' : 5503 ∣ (2 ^ padicValNat 2 n + 1) * (1 + 11 ^ n.factorization 11) *
        ∏ p ∈ P, (p + 1) := by
      rw [E]
      exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) h5503P).mul_left _
    rcases hpr.dvd_mul.mp hd' with hseed | ht
    · rcases hpr.dvd_mul.mp hseed with hseed2 | hseed11
      · exact (no_seed5503 2 hm hseed2).elim
      · exact (no_seed5503 11 he (by simpa [Nat.add_comm] using hseed11)).elim
    · exact ht
  obtain ⟨p, hp, hsupply⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hd
  have hp11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hp).2
  have ha := source5503_cases_of_balance hP hm he
    (hmem (by norm_num) (by decide) (by decide) h223) h5503P
    (hmem (by norm_num) (by decide) (by decide) h862117) E hp hsupply
  have ha' : (p = 1397761 ∧ 127 ∣ p + 1) ∨ 3874111 ≤ p := by
    rcases ha with rfl | hlo
    · exact Or.inl ⟨rfl, by norm_num⟩
    · exact Or.inr hlo
  refine ⟨p, ⟨(hP p hp).1, Nat.dvd_of_mem_primeFactors (hppf hp),
    hs p (hppf hp) (hP p hp).2 hp11, hsupply, ha'⟩, ?_⟩
  intro q hq
  have hq2 : q ≠ 2 := fun hq2 => (by decide : ¬ 5503 ∣ (2 + 1 : ℕ))
    (hq2 ▸ hq.2.2.2.1)
  have hq11 : q ≠ 11 := fun hq11 => (by decide : ¬ 5503 ∣ (11 + 1 : ℕ))
    (hq11 ▸ hq.2.2.2.1)
  exact F3 5503 hpr (by decide) (by decide) q (hmem hq.1 hq2 hq11 hq.2.1) p hp hq.2.2.2.1 hsupply

end OMA.Erdos1052Z11Source5503Existence
