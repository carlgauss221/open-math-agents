import Erdos1052Z11Exclude676147With9811

namespace OMA.Erdos1052Z11SixMinimaWith9811

open OMA.Erdos1052Z11Exclude676147With9811 (impossible_of_minimum)
open OMA.Erdos1052Z11CutoffWith9811 (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- With 1783 absent and 9811 present, the least additional simple prime
outside the fifteen-prime core belongs to the six cases below. -/
theorem least_extra_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n) (h1933 : 1933 ∣ n)
    (h1783 : ¬ 1783 ∣ n) (h9811 : 9811 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∉ core ∧
      (p = 117127 ∨ p = 131071 ∨ p = 234211 ∨ p = 262111 ∨ p = 493567 ∨ p = 524287) ∧
      ∀ q, q.Prime → q ∣ n → q ≠ 2 → q ≠ 11 → q ∉ core → p ≤ q := by
  obtain ⟨p, hp, hpd, hp2, hp11, hpout, hcases, hmin⟩ :=
    OMA.Erdos1052Z11SevenMinimaWith9811.least_extra_cases
      h hS he he4 hm hm4 hm28 h13 h127 h223 h241 h1933 h1783 h9811
  refine ⟨p, hp, hpd, hp2, hp11, hpout, ?_, hmin⟩
  rcases hcases with h1 | h2 | h3 | h4 | h5 | h6 | h6large
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))
  · exfalso
    subst p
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
    obtain ⟨F1, _, F3, _, _, _, F7, _⟩ := facts hP hK E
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
    have dvd_of_mem {p : ℕ} (hp : p ∈ P) : p ∣ n :=
      Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
    have no166 := OMA.Erdos1052Z11Close166237.no166237_without1783
      h hS he he4 hm hm4 hm28 h13 h223 h1933 h1783
    have no862 := OMA.Erdos1052Z11Exclude862117.excludes_862117
      h hS he he4 hm hm4 hm28 h13 h127 h223 h1933
    have h11P : 11 ∉ P := by
      intro hm11
      exact (Finset.mem_filter.mp hm11).2 (by decide)
    have hcut (q : ℕ) (hq : q ∈ P) (hqout : q ∉ core) : 676147 ≤ q := by
      have hq11 : q ≠ 11 := by simpa using (Finset.mem_filter.mp hq).2
      exact hmin q (hP q hq).1 (dvd_of_mem hq) (hP q hq).2 hq11 hqout
    exact impossible_of_minimum hP hm he hm4 hm28 he4
      (fun hp => h13 (dvd_of_mem hp)) (fun hp => h1783 (dvd_of_mem hp))
      h223P h1933P (fun hp => no166 (dvd_of_mem hp)) (fun hp => no862 (dvd_of_mem hp))
      h5503P hC h11P (memP hp hp2 hp11 hpd) hcut E

end OMA.Erdos1052Z11SixMinimaWith9811
