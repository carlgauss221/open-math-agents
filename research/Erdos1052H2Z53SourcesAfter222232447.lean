import Erdos1052H2Z53Complete8191SourceClosure
import Erdos1052H2Z53Complete8191Requires1048573
import Erdos1052H2OddModFourSources
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch8191

open scoped BigOperators
open OMA.Erdos1052H2OddModFourSources (existsUnique_simple_source_of_three_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private short_source_cofactor_after_chain from Erdos1052H2Z53Complete8191SourceClosure
open private mem_prime_filter_of_dvd from Erdos1052H2Z53Without6781

/-- The first new divisor and its two low source candidates. -/
def sourceAfter222Targets : Finset ℕ := {222232447, 7111438303, 79904120783743}

/-- The surviving small simple sources in each of the three cases. -/
def sourceAfter222Cases (q : ℕ) : Finset ℕ :=
  if q = 222232447 then {7111438303, 79904120783743}
  else if q = 7111438303 then {56891506423, 6030499680943, 14564225644543, 233027610312703}
  else if q = 79904120783743 then {34689894613537320991}
  else ∅

private def sourceAfter222Certificates (q : ℕ) : List (ℕ × ℕ) :=
  if q = 222232447 then [
    (2, 1013), (4, 3), (8, 5), (16, 3), (64, 3),
    (106, 3), (128, 5), (212, 17), (256, 3), (424, 3),
    (512, 13), (848, 5), (1024, 3), (1696, 3), (2048, 5),
    (3392, 1277), (4096, 3), (5618, 5), (6784, 3), (8192, 181),
    (11236, 3), (13568, 5), (16384, 3), (22472, 229), (27134, 797),
    (27136, 3), (32768, 5), (44944, 3), (54268, 3), (54272, 17),
    (65536, 3), (89888, 5), (108536, 17), (108544, 3), (131072, 11),
    (179776, 3), (217072, 3), (217088, 5), (262144, 3), (297754, 3),
    (434144, 11), (434176, 3), (524288, 5), (595508, 5), (719104, 3),
    (861566, 271), (868288, 3), (868352, 23), (1048576, 3), (1191016, 3),
    (1438102, 3), (1438208, 5)
  ]
  else if q = 7111438303 then [
    (2, 5), (4, 3), (16, 3), (32, 5), (64, 3),
    (106, 3), (128, 7), (212, 5), (256, 3), (424, 3),
    (512, 5), (1024, 3), (1696, 3), (3392, 5), (4096, 3),
    (5618, 1051), (6784, 3), (8192, 5), (11236, 3), (13568, 7),
    (16384, 3), (22472, 5), (27134, 7), (27136, 3), (44944, 3),
    (54268, 3), (54272, 5), (65536, 3), (89888, 31), (108536, 8089),
    (108544, 3), (131072, 5), (179776, 3), (217072, 3), (217088, 59),
    (262144, 3), (297754, 3), (359552, 5), (434144, 430981), (434176, 3),
    (524288, 7), (595508, 2889979), (719104, 3), (861566, 17), (868288, 3),
    (868352, 5), (1048576, 3), (1191016, 3), (1438102, 3), (1438208, 7)
  ]
  else if q = 79904120783743 then [
    (2, 5), (4, 3), (8, 19), (16, 3), (32, 5),
    (64, 3), (106, 3), (128, 7), (212, 5), (256, 3),
    (424, 3), (512, 5), (848, 13), (1024, 3), (1696, 3),
    (2048, 1543), (3392, 5), (4096, 3), (5618, 59), (6784, 3),
    (8192, 5), (11236, 3), (13568, 7), (16384, 3), (22472, 5),
    (27134, 7), (27136, 3), (32768, 79), (44944, 3), (54268, 3),
    (54272, 5), (65536, 3), (89888, 41), (108536, 19), (108544, 3),
    (131072, 5), (179776, 3), (217072, 3), (217088, 347), (262144, 3),
    (297754, 3), (359552, 5), (434176, 3), (524288, 7), (595508, 657049),
    (719104, 3), (861566, 901113349), (868288, 3), (868352, 5), (1048576, 3),
    (1191016, 3), (1438102, 3), (1438208, 7)
  ]
  else []

private def SourceAfter222Check (q r : ℕ) : Prop :=
  ∀ i : Fin 21, ∀ j : Fin 4, 0 < (i : ℕ) →
    let k := 2 ^ (i : ℕ) * 53 ^ (j : ℕ) * r
    let p := q * k - 1
    k < 1500000 →
      p ∈ sourceAfter222Cases q ∨
      let f := ((sourceAfter222Certificates q).find? fun t => t.1 == k).getD (0, 1) |>.2
      1 < f ∧ f < p ∧ f ∣ p

set_option maxHeartbeats 9000000 in
private theorem checked_source_after_222 :
    ∀ q ∈ sourceAfter222Targets, ∀ r ∈ ({1, 13567, 430783} : Finset ℕ),
      SourceAfter222Check q r := by
  intro q hq r hr
  simp only [sourceAfter222Targets, Finset.mem_insert, Finset.mem_singleton] at hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hq with rfl | rfl | rfl <;>
    (rcases hr with rfl | rfl | rfl) <;> unfold SourceAfter222Check <;> decide +kernel

private theorem sourceAfter222_target_properties :
    ∀ q ∈ sourceAfter222Targets, q ≠ 53 ∧ q % 4 = 3 := by
  decide +kernel

private theorem no_source_in_old_core :
    ∀ q ∈ sourceAfter222Targets, ∀ p ∈ complete8191SourceChainCore, ¬ q ∣ p + 1 := by
  decide +kernel

/-- Short cofactors in the complete chain give these explicit small source
cases for 222232447 and its two smaller possible sources. -/
theorem supplier_cases_after_222232447 {m e q p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (h3div : 3 ∣ m / 2)
    (hCore : complete8191SourceChainCore ⊆ P)
    (hcut : ∀ r ∈ P, r ∉ complete8191SourceChainCore → 130634420 ≤ r)
    (hqT : q ∈ sourceAfter222Targets) (hq : q ∈ P) (hp : p ∈ P) (hd : q ∣ p + 1) :
    p ∈ sourceAfter222Cases q ∨ q * 1500000 - 1 ≤ p := by
  by_cases hfar : q * 1500000 - 1 ≤ p
  · exact Or.inr hfar
  left
  have hpC : p ∉ complete8191SourceChainCore := fun h => no_source_in_old_core q hqT p h hd
  obtain ⟨k, hk⟩ := hd
  have hlim : k < 1500000 := by
    by_contra! hL
    have hh := Nat.mul_le_mul_left q hL
    omega
  obtain ⟨_, i, j, r, hi0, hi, hj, hr, hform⟩ :=
    short_source_cofactor_after_chain hP E hm4 h3div hCore hcut hp hpC hq
      (sourceAfter222_target_properties q hqT).1 hk hlim
  have hEq : p = q * (2 ^ i * 53 ^ j * r) - 1 := by
    rw [← hform, ← hk, Nat.add_sub_cancel]
  rcases checked_source_after_222 q hqT r hr ⟨i,hi⟩ ⟨j,hj⟩ hi0 (hform ▸ hlim) with hin | hf
  · exact hEq.symm ▸ hin
  · exact (Nat.not_prime_of_dvd_of_lt hf.2.2 hf.1 hf.2.1 (hEq ▸ (hP p hp).1)).elim

set_option maxHeartbeats 800000 in
/-- Whenever one of the three target primes divides n in the complete
8191 branch, its unique simple source satisfies the corresponding sieve. -/
theorem unique_supplier_cases_after_222232447_on_n {n q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (h3 : 3 ∣ padicValNat 2 n / 2)
    (hd3391 : 3391 ∣ n) (hd8191 : 8191 ∣ n) (hd13567 : 13567 ∣ n)
    (hd16381 : 16381 ∣ n) (hd524287 : 524287 ∣ n)
    (hqT : q ∈ sourceAfter222Targets) (hq : q.Prime) (hqd : q ∣ n) :
    ∃! p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 ∧ p ∣ n ∧ q ∣ p + 1 ∧
      (p ∈ sourceAfter222Cases q ∨ q * 1500000 - 1 ≤ p) := by
  have hn : n ≠ 0 := h.2.ne'
  have hz : Nat.Prime 53 := by norm_num
  have h53square : (53 : ℕ) ^ 2 ∣ n := ((hS 53).mpr rfl).2.2
  have he2 : 2 ≤ n.factorization 53 :=
    (Nat.Prime.pow_dvd_iff_le_factorization (k := 2) hz hn).mp h53square
  have he32 : 32 ∣ n.factorization 53 := Nat.dvd_of_mod_eq_zero he
  have he5 : 5 ≤ n.factorization 53 := (by decide : 5 ≤ 32).trans
    (Nat.le_of_dvd ((by decide : 0 < 2).trans_le he2) he32)
  obtain ⟨hq53, hq4⟩ := sourceAfter222_target_properties q hqT
  obtain ⟨p, hp, hUnique⟩ := existsUnique_simple_source_of_three_mod_four
    h hS he32 h4 hq hq53 hqd hq4
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun hp => (Finset.mem_filter.mp hp).2 (Finset.mem_singleton_self 53)
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hd : p ∣ n) : p ∈ P :=
    mem_prime_filter_of_dvd hn hp hp2 hp53 hd
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53With421.divisors_of_large_h2 h hS he h4 ha).1
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h8191 := mem_of_dvd 8191 (by norm_num) (by decide) (by decide) hd8191
  have h13567 := mem_of_dvd 13567 (by norm_num) (by decide) (by decide) hd13567
  have h16381 := mem_of_dvd 16381 (by norm_num) (by decide) (by decide) hd16381
  have h524287 := mem_of_dvd 524287 (by norm_num) (by decide) (by decide) hd524287
  have hm := Nat.succ_le_of_lt ha
  have h1048573 := mem_1048573_of_complete_8191_524287 hP hzP E h4 hm he5
    h3 h127 h421 h3391 h8191 h13567 h16381 h524287
  have hCore := complete8191SourceChainCore_subset hP hzP E h4 hm he5 h3
    h127 h421 h3391 h8191 h13567 h16381 h524287 h1048573
  have hCut := (additional_prime_ge_130634420_of_complete_8191_1048573 hP hzP E h4 hm he5 h3
    h127 h421 h3391 h8191 h13567 h16381 h524287 h1048573).1
  have hq2 : q ≠ 2 := by
    intro hEq
    rw [hEq] at hq4
    exact (by decide : ¬ (2 : ℕ) % 4 = 3) hq4
  have hqP := mem_of_dvd q hq hq2 hq53 hqd
  obtain ⟨hpp, hp2, hp53, hpn, hpd⟩ := hp
  have hpP := mem_of_dvd p hpp hp2 hp53 hpn
  have hCases := supplier_cases_after_222232447 hP E h4 h3 hCore hCut hqT hqP hpP hpd
  exact ⟨p, ⟨hpp, hp2, hp53, hpn, hpd, hCases⟩, fun r hr =>
    hUnique r ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1⟩⟩

end OMA.Erdos1052Z53With421.Branch8191
