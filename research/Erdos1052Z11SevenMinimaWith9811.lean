import Erdos1052Z11ExcludeTwoLargestWith9811
import Erdos1052Z11LeastExtraWith9811
import Erdos1052Z11ExtraWith9811
import Erdos1052Z11LargeSource1933Without1783
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SevenMinimaWith9811

open OMA.Erdos1052Z11CutoffWith9811 (core)
open OMA.Erdos1052Z11LeastExtraWith9811 (exists_least_additional_cases)
open OMA.Erdos1052Z11ExtraWith9811 (extra_below_million)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- With 1783 absent and 9811 present, the least additional simple prime
outside the fifteen-prime core belongs to the specified list. -/
theorem least_extra_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n) (h1933 : 1933 ∣ n)
    (h1783 : ¬ 1783 ∣ n) (h9811 : 9811 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 11 ∧ p ∉ core ∧
      (p = 117127 ∨ p = 131071 ∨ p = 234211 ∨ p = 262111 ∨ p = 493567 ∨ p = 524287 ∨
        p = 676147) ∧
      ∀ q, q.Prime → q ∣ n → q ≠ 2 → q ≠ 11 → q ∉ core → p ≤ q := by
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
  have hpd {p : ℕ} (hp : p ∈ P) : p ∣ n :=
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  obtain ⟨r, hr, _⟩ := OMA.Erdos1052Z11LargeSource1933Without1783.source_large
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h1783
  have hr2 : r ≠ 2 := fun h => (by decide : ¬ 3726823 ≤ 2) (h ▸ hr.2.2.2.2)
  have hr11 : r ≠ 11 := fun h => (by decide : ¬ 3726823 ≤ 11) (h ▸ hr.2.2.2.2)
  have hrP := memP hr.1 hr2 hr11 hr.2.1
  have hsource1933 (q : ℕ) (hq : q ∈ P) (hd : 1933 ∣ q + 1) : 3726823 ≤ q := by
    have eq := F3 1933 (by decide) (by decide) (by decide) q hq r hrP hd hr.2.2.2.1
    exact eq.symm ▸ hr.2.2.2.2
  obtain ⟨q, hq, hqd, hq2, hq11, hqout, hqbound⟩ := extra_below_million
    h hS he he4 hm hm4 hm28 h13 h127 h223 h241 h1933 h1783 h9811
  obtain ⟨p, hp, hpout, alternatives, hmin⟩ := exists_least_additional_cases
    hP E hm4 he4 hC hsource1933 ⟨q, memP hq hq2 hq11 hqd, hqout, hqbound⟩
  have no166 := OMA.Erdos1052Z11Close166237.no166237_without1783
    h hS he he4 hm hm4 hm28 h13 h223 h1933 h1783
  have no862 := OMA.Erdos1052Z11Exclude862117.excludes_862117
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933
  have h11 : 11 ∉ P := by
    intro hp11
    exact (Finset.mem_filter.mp hp11).2 (by decide)
  have noLarge (hbig : p = 933151 ∨ p = 979423) : False :=
    OMA.Erdos1052Z11ExcludeTwoLargestWith9811.impossible_of_minimum
      hP hm he hm4 hm28 he4 (fun hp => h13 (hpd hp)) (fun hp => h1783 (hpd hp))
      h223P h1933P (fun hp => no166 (hpd hp)) (fun hp => no862 (hpd hp))
      h5503P hC h11 hbig hp hmin E
  have refined : p = 117127 ∨ p = 131071 ∨ p = 234211 ∨ p = 262111 ∨
      p = 493567 ∨ p = 524287 ∨ p = 676147 := by
    rcases alternatives with h1 | h2 | h3 | h4 | h5 | h6 | h7 | hbig
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h7)))))
    · exact (noLarge hbig).elim
  exact ⟨p, (hP p hp).1, hpd hp, (hP p hp).2, by simpa using (Finset.mem_filter.mp hp).2,
    hpout, refined, fun q hq hqd hq2 hq11 hqout => hmin q (memP hq hq2 hq11 hqd) hqout⟩

end OMA.Erdos1052Z11SevenMinimaWith9811
