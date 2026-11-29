import Erdos1052Z11ExtraBelow676147
import Erdos1052Z11FirstAfter234211
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11After234211Cases

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11ForceAt862117 (forced_862117)
open OMA.Erdos1052Z11Force58321With862117 (forced_58321)
open OMA.Erdos1052Z11NextAfter58321 (forced_117127_or_131071)
open OMA.Erdos1052Z11Force234211Without131071 (forced_234211)
open OMA.Erdos1052Z11ExtraBelow676147 (core exists_additional_below_of_balance)
open private coreList from Erdos1052Z11ExtraBelow676147
open private prime862117 from Erdos1052Z11UniqueSource862117
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 1100000

/-- In the 862117 branch of H1 of PR 48191 with 131071 absent, the least
additional simple divisor beyond the 19-prime core is one of three primes. -/
theorem least_additional_cases {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h1933 : 1933 ∣ n)
    (h862117 : 862117 ∣ n) (hno131 : ¬ 131071 ∣ n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ n.factorization p = 1 ∧
      p ∉ core ∧ (p = 466567 ∨ p = 468421 ∨ p = 524287) ∧
      ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ n → q ∉ core → p ≤ q := by
  have h58321 := forced_58321 h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117
  have h234211 := forced_234211 h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117 hno131
  have h117127 := (forced_117127_or_131071 h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117).resolve_right hno131
  obtain ⟨h5503, h16381, h5323, h8191⟩ := forced_862117
    h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117
  obtain ⟨hz, hsimple⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzP : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, hz, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzP (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({11} : Finset ℕ))
  have memP {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp11 : p ≠ 11) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using hp11⟩
  have memN {p : ℕ} (hp : p ∈ P) : p ∈ n.primeFactors :=
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have dividesN {p : ℕ} (hp : p ∈ P) : p ∣ n := Nat.dvd_of_mem_primeFactors (memN hp)
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ n.factorization 11 → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp
      (hq.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, _, _, _, _, F7, _⟩ := facts hP hK E
  obtain ⟨h3P, h5P, _, _⟩ := setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4
  have h61P := F7 61 (by decide) (by decide) (by decide) (sixty_one_dvd_eleven_pow_add_one he4)
  have h223P := memP (by norm_num : Nat.Prime 223) (by decide) (by decide) h223
  have h1933P := memP (by norm_num : Nat.Prime 1933) (by decide) (by decide) h1933
  have h5503P := memP (by norm_num : Nat.Prime 5503) (by decide) (by decide) h5503
  have h58321P := memP (by norm_num : Nat.Prime 58321) (by decide) (by decide) h58321
  have hC : core ⊆ P := by
    intro p hp
    simp only [core, coreList, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h3P
    · exact h5P
    · exact F1 7 (by decide) (by decide) (by decide) 223 h223P (by decide)
    · exact F1 31 (by decide) (by decide) (by decide) 61 h61P (by decide)
    · exact F1 43 (by decide) (by decide) (by decide) 5503 h5503P (by decide)
    · exact h61P
    · exact memP (by norm_num) (by decide) (by decide) h127
    · exact h223P
    · exact F1 241 (by decide) (by decide) (by decide) 58321 h58321P (by decide)
    · exact F1 967 (by decide) (by decide) (by decide) 1933 h1933P (by decide)
    · exact h1933P
    · exact memP (by norm_num) (by decide) (by decide) h5323
    · exact h5503P
    · exact memP (by norm_num) (by decide) (by decide) h8191
    · exact memP (by norm_num) (by decide) (by decide) h16381
    · exact h58321P
    · exact memP prime862117 (by decide) (by decide) h862117
    · exact memP (by norm_num) (by decide) (by decide) h117127
    · exact memP (by norm_num) (by decide) (by decide) h234211
  have h13P : 13 ∉ P := fun hp => h13 (dividesN hp)
  have h131P : 131071 ∉ P := fun hp => hno131 (dividesN hp)
  obtain ⟨q, hq, hqout, hqlt⟩ :=
    exists_additional_below_of_balance hP hm he hm4 hm28 he4 h13P h131P hC E
  let R := P.filter (fun p => p ∉ core)
  have hr : R.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, hqout⟩⟩
  let p := R.min' hr
  obtain ⟨hp, hpout⟩ := Finset.mem_filter.mp (Finset.min'_mem R hr)
  have hmin (q : ℕ) (hq : q ∈ P) (hout : q ∉ core) : p ≤ q :=
    Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hq, hout⟩)
  have hcores : core = OMA.Erdos1052Z11FirstAfter234211.core := by decide +kernel
  have hcases := OMA.Erdos1052Z11FirstAfter234211.least_additional_below_676147_of_balance
    hP E hm4 he4 (hcores ▸ hC) h131P hp (hcores ▸ hpout)
    (fun q hq hqout => hmin q hq (hcores.symm ▸ hqout))
    (lt_of_le_of_lt (hmin q hq hqout) hqlt)
  have hp11 : p ≠ 11 := by simpa using (Finset.mem_filter.mp hp).2
  refine ⟨p, (hP p hp).1, dividesN hp,
    hsimple p (memN hp) (hP p hp).2 hp11, hpout, hcases, ?_⟩
  intro q hq hq2 hq11 hqd hqout
  exact hmin q (memP hq hq2 hq11 hqd) hqout

end OMA.Erdos1052Z11After234211Cases
