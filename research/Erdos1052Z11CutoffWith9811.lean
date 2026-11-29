import Batteries.Tactic.OpenPrivate
import Erdos1052Z11Require8191Without1783
import Erdos1052Z11Require5323Without1783

namespace OMA.Erdos1052Z11CutoffWith9811

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 lower_kill)
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

open scoped BigOperators

def core : Finset ℕ :=
  {3, 5, 7, 31, 43, 61, 127, 223, 241, 967, 1933, 5323, 5503, 9811, 8191}

private def W (p : ℕ) : ℚ := (1 : ℚ) + 1 / p

/-- The additional-prime bound from exact abundance in the 9811 core. -/
theorem additional_ge_92300_of_balance {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) {p : ℕ} (hp : p ∈ P) (hout : p ∉ core) : 92300 ≤ p := by
  by_contra! hSmall
  apply lower_kill hP (by decide : Nat.Prime 11) E (Finset.insert_subset hp hC)
  rw [Finset.prod_insert hout]
  have hpPos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hP p hp).1.pos
  have hpLe : (p : ℚ) ≤ 92299 := by exact_mod_cast (show p ≤ 92299 by omega)
  have hcrit : (2 : ℚ) ≤ W 92299 * ∏ q ∈ core, W q := by decide +kernel
  have hW : W 92299 ≤ W p := by
    unfold W
    exact add_le_add_right (one_div_le_one_div_of_le hpPos hpLe) 1
  exact hcrit.trans (mul_le_mul_of_nonneg_right hW
    (Finset.prod_nonneg fun q _ => by unfold W; positivity))

/-- With 1783 absent and 9811 present, every simple prime outside the
core is at least 92300. -/
theorem additional_ge_92300 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n) (h1933 : 1933 ∣ n)
    (h1783 : ¬ 1783 ∣ n) (h9811 : 9811 ∣ n) :
    ∀ p, p.Prime → p ∣ n → p ≠ 2 → p ≠ 11 → p ∉ core → 92300 ≤ p := by
  have h8191 := OMA.Erdos1052Z11Require8191Without1783.required_8191
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h1783
  have h5323 := OMA.Erdos1052Z11Require5323Without1783.required_5323
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h1783
  have h5503 := OMA.Erdos1052Z11Required5503Without1783.required_5503
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h1783
  obtain ⟨hz, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ n.factorization 11 → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp
      (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, F7, _⟩ := facts hP hK E
  obtain ⟨h3, h5, _, _⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have h61 : 61 ∈ P := F7 61 (by decide) (by decide) (by decide)
    (sixty_one_dvd_eleven_pow_add_one he4)
  have h223P : 223 ∈ P := memP (by norm_num) (by decide) (by decide) h223
  have h1933P : 1933 ∈ P := memP (by norm_num) (by decide) (by decide) h1933
  have h5503P : 5503 ∈ P := memP (by norm_num) (by decide) (by decide) h5503
  have hC : core ⊆ P := by
    intro p hp
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact h3
    · exact h5
    · exact F1 7 (by decide) (by decide) (by decide) 223 h223P (by decide)
    · exact F1 31 (by decide) (by decide) (by decide) 61 h61 (by decide)
    · exact F1 43 (by decide) (by decide) (by decide) 5503 h5503P (by decide)
    · exact h61
    · exact memP (by norm_num) (by decide) (by decide) h127
    · exact h223P
    · exact memP (by norm_num) (by decide) (by decide) h241
    · exact F1 967 (by decide) (by decide) (by decide) 1933 h1933P (by decide)
    · exact h1933P
    · exact memP (by norm_num) (by decide) (by decide) h5323
    · exact h5503P
    · exact memP (by norm_num) (by decide) (by decide) h9811
    · exact memP (by norm_num) (by decide) (by decide) h8191
  intro p hp hpd hp2 hp11 hout
  exact additional_ge_92300_of_balance hP E hC (memP hp hp2 hp11 hpd) hout

end OMA.Erdos1052Z11CutoffWith9811
