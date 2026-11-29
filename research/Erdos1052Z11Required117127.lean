import Erdos1052Z11CloseWithout131071
import Erdos1052Z11CloseWithout117127
import Erdos1052Z11AllSmallWith131071
import Erdos1052Z11Force117127Or234211
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Required117127

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11ForceAt862117 (forced_862117)
open OMA.Erdos1052Z11Force58321With862117 (forced_58321)
open OMA.Erdos1052Z11AllSmallWith131071 (core)
open private prime862117 from Erdos1052Z11UniqueSource862117
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 1100000

/-- In H1 of PR 48191, the presence of 862117 forces 117127 as well as 131071. -/
theorem required_117127 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h1933 : 1933 ∣ n)
    (h862117 : 862117 ∣ n) : 117127 ∣ n := by
  by_contra hno117
  have h131071 := OMA.Erdos1052Z11CloseWithout131071.required_131071
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933 h862117

  have h58321 := forced_58321 h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117
  have h234211 := (OMA.Erdos1052Z11Force117127Or234211.required_117127_or_234211
    h hS he he4 hm hm4 hm28 h13 h223 h1933 h862117).resolve_left hno117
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
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hp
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
    · exact memP (by norm_num) (by decide) (by decide) h131071
    · exact memP (by norm_num) (by decide) (by decide) h234211
  have h13P : 13 ∉ P := fun hp => h13 (dividesN hp)
  have h117P : 117127 ∉ P := fun hp => hno117 (dividesN hp)
  have hEq : OMA.Erdos1052Z11CloseWithout117127.core = core := by decide +kernel
  have hcut (p : ℕ) (hp : p ∈ P) (hout : p ∉ OMA.Erdos1052Z11CloseWithout117127.core)
      (h466 : p ≠ 466567) (h468 : p ≠ 468421) (h524 : p ≠ 524287) : 676147 ≤ p := by
    by_contra! hlo
    rcases OMA.Erdos1052Z11AllSmallWith131071.additional_below_676147_of_balance
      hP E hm4 he4 hC h117P hp (hEq ▸ hout) hlo with eq | eq | eq
    · exact h466 eq
    · exact h468 eq
    · exact h524 eq
  exact OMA.Erdos1052Z11CloseWithout117127.impossible_of_balance_with_cutoff
    hP hm he hm4 hm28 he4 h13P h117P (hEq.symm ▸ hC) E hcut

end OMA.Erdos1052Z11Required117127
