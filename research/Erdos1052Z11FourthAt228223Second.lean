import Erdos1052Z11Required524287At228223Second
import Erdos1052Z11Required1048573At240283
import Erdos1052Z11SmallPrimesAfter228223And524287
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthAt228223Second

open scoped BigOperators
open OMA.Erdos1052Z11SourceCutsAt30271Minimum
  (core assigned_source30271_cases assigned_source1331923_ge)
open OMA.Erdos1052Z11Required1048573At240283 (assigned_source_524287)
open OMA.Erdos1052Z11AssignedSourcesAt240283 (assigned_source_228223)
open OMA.Erdos1052Z11Assigned1783And1933 (assigned_source1933_ge)
open OMA.Erdos1052Z11FineLeavesFirstLayer (fineRemainder)
open OMA.Erdos1052Z11RequiredExponents (valuation_lower_bounds_of_balance)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen one_add_le_B B_anti two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private W B weight_one from Erdos1052Z11Without240283
open private factorization_le_of_lt_power sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support
open private mersenne_product_with524287 from Erdos1052Z11ExcludeOnly524287

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

/-- The known simple primes when 30271, 228223 and 524287 are the first three extras. -/
def coreWith524287 : Finset ℕ := insert 524287 (insert 228223 core)

private def weight1331923 : ℚ := W 1331923 * B 681944575
private def weight30271 : ℚ := W 30271 * weight1331923

private def weight228223 : ℚ := W 228223 * B 29212543
private def weight1783 : ℚ := W 1783 * weight228223

private def weight (p : ℕ) : ℚ :=
  if p = 3 then 8 / 5
  else if p = 5 then W 5
  else if p = 31 then 64 / 61
  else if p = 61 then W 61
  else if p = 7 then W 7 * (W 223 * weight1783)
  else if p = 223 then W 223 * weight1783
  else if p = 1783 then weight1783
  else if p = 43 then W 43 * weight30271
  else if p = 127 then W 127 * B 2100000
  else if p = 241 then W 241 * B 1283083
  else if p = 967 then W 967 * (W 1933 * B 7472977)
  else if p = 1933 then W 1933 * B 7472977
  else if p = 30271 then weight30271
  else if p = 1331923 then weight1331923
  else if p = 228223 then weight228223
  else if p = 524287 then W 524287 * B 16777183
  else B p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) :
    W p ≤ weight p ∧ weight p ≤ B p := by
  by_cases hp3 : p = 3
  · subst p
    decide +kernel
  by_cases hp5 : p = 5
  · subst p
    decide +kernel
  by_cases hp31 : p = 31
  · subst p
    decide +kernel
  by_cases hp61 : p = 61
  · subst p
    decide +kernel
  by_cases hp7 : p = 7
  · subst p
    decide +kernel
  by_cases hp223 : p = 223
  · subst p
    decide +kernel
  by_cases hp1783 : p = 1783
  · subst p
    decide +kernel
  by_cases hp43 : p = 43
  · subst p
    decide +kernel
  by_cases hp127 : p = 127
  · subst p
    decide +kernel
  by_cases hp241 : p = 241
  · subst p
    decide +kernel
  by_cases hp967 : p = 967
  · subst p
    decide +kernel
  by_cases hp1933 : p = 1933
  · subst p
    decide +kernel
  by_cases hp30271 : p = 30271
  · subst p
    decide +kernel
  by_cases hp228223 : p = 228223
  · subst p
    decide +kernel
  by_cases hp524287 : p = 524287
  · subst p
    decide +kernel
  by_cases hp1331923 : p = 1331923
  · subst p
    decide +kernel
  simp only [weight, hp3, hp5, hp31, hp61, hp7, hp223, hp1783, hp43, hp127, hp241,
    hp967, hp1933, hp30271, hp1331923, hp228223, hp524287, if_false]
  exact ⟨one_add_le_B hp, le_rfl⟩

private theorem far {c p N : ℕ} (hN : 2 ≤ N) (hp : N ≤ p)
    (hcap : W c * B N ≤ weight c) : W c * weight p ≤ weight c := by
  have hp' := (weight_bounds (hN.trans hp)).2.trans (B_anti hN hp)
  exact (mul_le_mul_of_nonneg_left hp' (zero_le_one.trans (weight_one c))).trans hcap

private def omitted : Finset ℕ := {8191, 5323, 117127, 131071}

private def leafWeight (p : ℕ) : ℚ :=
  if p ∈ omitted then 1 else weight p

private theorem leafWeight_one {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ leafWeight p := by
  unfold leafWeight
  split_ifs
  · exact le_rfl
  · exact (weight_one p).trans (weight_bounds hp).1

private def leafCap : ℚ :=
  let β := leafWeight
  ((β 3 * β 7 * β 31 * β 127 * β 8191 * β 131071 * β 524287) *
    (1073741824 / 1073741822)) *
  ((β 43 * β 241 * β 967 * β 5323 * β 117127 * β 10307263) * fineRemainder)

private theorem seed_cap_lt_two :
    (1 + 1 / (2 : ℚ) ^ 66) * (1 + 1 / (11 : ℚ) ^ 10) * leafCap < 2 := by
  decide +kernel

private def cofactorEnvelope : ℕ := 2 ^ 13 * 11 ^ 3 * 241 * 1933

private def cofactorWitness : ℕ → ℕ
  | 5302 => 347
  | 5324 => 3
  | 5632 => 7
  | 7712 => 3
  | 7732 => 7
  | 7744 => 5
  | 8192 => 3
  | _ => 0

private def cofactorCell (k : ℕ) : Bool :=
  if 4129 ≤ k ∧ k ∣ cofactorEnvelope then
    let p := 254 * k - 1
    let d := cofactorWitness k
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem cofactorChecked : (List.range 8268).all cofactorCell = true := by
  decide +kernel

private theorem cofactor_dvd_envelope {k : ℕ} (hk : 0 < k) (hbound : k < 8268)
    (hsupport : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ k →
      q ∣ cofactorEnvelope ∧ ¬ q * q ∣ k) : k ∣ cofactorEnvelope := by
  have hD : cofactorEnvelope ≠ 0 := by decide
  apply (Nat.factorization_le_iff_dvd hk.ne' hD).mp
  intro q
  by_cases hz : k.factorization q = 0
  · simp [hz]
  have hq : q.Prime := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_prime k hn)
  have hd : q ∣ k := by
    by_contra hn
    exact hz (Nat.factorization_eq_zero_of_not_dvd hn)
  by_cases hq2 : q = 2
  · subst q
    exact (factorization_le_of_lt_power hk Nat.prime_two (by omega)).trans
      ((Nat.prime_two.pow_dvd_iff_le_factorization hD).mp (by decide : 2 ^ 13 ∣ cofactorEnvelope))
  by_cases hq11 : q = 11
  · subst q
    have hPrime11 : Nat.Prime 11 := by decide
    exact (factorization_le_of_lt_power hk hPrime11 (by omega)).trans
      ((hPrime11.pow_dvd_iff_le_factorization hD).mp (by decide : 11 ^ 3 ∣ cofactorEnvelope))
  obtain ⟨hDq, hSq⟩ := hsupport q hq hq2 hq11 hd
  have hOne : k.factorization q ≤ 1 := by
    by_contra! hBad
    exact hSq (by simpa only [pow_two] using
      ((hq.pow_dvd_iff_le_factorization hk.ne').mpr (show 2 ≤ k.factorization q by omega)))
  exact hOne.trans ((hq.dvd_iff_one_le_factorization hD).mp hDq)

private theorem assigned_source127_ge {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hC : core ⊆ P) (h228223 : 228223 ∈ P)
    (hCut : ∀ p ∈ P, p ∉ coreWith524287 → 1048574 ≤ p)
    {p : ℕ} (hp : p ∈ P) (hd : 127 ∣ p + 1)
    (hmin : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → 127 ≤ q) :
    2100000 ≤ p := by
  by_contra! hlt
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have hNoCore : ∀ q ∈ coreWith524287, ¬ 127 ∣ q + 1 := by decide
  have hpLo := hCut p hp (fun hpC => hNoCore p hpC hd)
  have hodd := Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have hd2 : 2 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 127) hd2 hd
  change p + 1 = 254 * k at hk
  have hkPos : 0 < k := by omega
  have hkLo : 4129 ≤ k := by omega
  have hkLt : k < 8268 := by omega
  have hkD : k ∣ p + 1 := ⟨254, by omega⟩
  have hD : k ∣ cofactorEnvelope := by
    refine cofactor_dvd_envelope hkPos hkLt ?_
    intro q hq hq2 hq11 hqk
    have hqd := hqk.trans hkD
    have hqP := F1 q hq hq2 (by simpa using hq11) p hp hqd
    have hqLo := hmin q hq hq2 (by simpa using hq11) hqd
    have hqSize := Nat.le_of_dvd hkPos hqk
    have hqC : q ∈ coreWith524287 := by
      by_contra hOut
      have := hCut q hqP hOut
      omega
    have hCases : q = 127 ∨ q = 223 ∨ q = 241 ∨ q = 967 ∨ q = 1783 ∨ q = 1933 := by
      simp only [coreWith524287, core, OMA.Erdos1052Z11Without240283.core,
        Finset.mem_insert, Finset.mem_singleton] at hqC
      omega
    refine ⟨?_, fun hs => F6 q hq hq2 (by simpa using hq11) p hp (hs.trans hkD)⟩
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl
    · obtain ⟨j, hj⟩ := hqk
      exact (F6 127 (by decide) (by decide) (by decide) p hp ⟨2 * j, by omega⟩).elim
    · have eq := F3 223 (by decide) (by decide) (by decide) p hp 1783 (hC (by decide)) hqd (by decide)
      exact ((by decide : ¬ 127 ∣ 1783 + 1) (eq ▸ hd)).elim
    · decide
    · have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 (hC (by decide)) hqd (by decide)
      exact ((by decide : ¬ 127 ∣ 1933 + 1) (eq ▸ hd)).elim
    · have eq := F3 1783 (by decide) (by decide) (by decide) p hp 228223 h228223 hqd (by decide)
      exact ((by decide : ¬ 127 ∣ 228223 + 1) (eq ▸ hd)).elim
    · decide
  have hrow := List.all_eq_true.mp cofactorChecked k (List.mem_range.mpr hkLt)
  have hEq : 254 * k - 1 = p := by omega
  have hfactor : 1 < cofactorWitness k ∧ cofactorWitness k < p ∧ cofactorWitness k ∣ p :=
    of_decide_eq_true (by simpa only [cofactorCell, if_pos (And.intro hkLo hD), hEq] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hfactor.2.2 hfactor.1 hfactor.2.1 (hP p hp).1

private theorem exclude_case {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : 66 ≤ m) (he : 10 ≤ e) (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : core ⊆ P) (h228223 : 228223 ∈ P) (h240283 : 240283 ∉ P)
    (hCut : ∀ p ∈ P, p ∉ coreWith524287 → 1048574 ≤ p) : False := by
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, F4, _, _, _, F8⟩ := facts hP hK E
  have h5 : 5 ∈ P := hC (by decide : 5 ∈ core)
  have h61 : 61 ∈ P := hC (by decide : 61 ∈ core)
  have h223 : 223 ∈ P := hC (by decide : 223 ∈ core)
  have h1783 : 1783 ∈ P := hC (by decide : 1783 ∈ core)
  have h1933 : 1933 ∈ P := hC (by decide : 1933 ∈ core)
  have h61d := sixty_one_dvd_eleven_pow_add_one he4
  have h5d : 5 ∣ 2 ^ m + 1 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
    apply Nat.dvd_of_mod_eq_zero
    rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
    norm_num
  have h30271 : 30271 ∈ P := hC (by decide : 30271 ∈ core)
  have source_ge (t p : ℕ) (hp : p ∈ P) (hd : t ∣ p + 1)
      (hCore : ∀ q ∈ coreWith524287, ¬ t ∣ q + 1) : 1048574 ≤ p := by
    apply hCut p hp
    intro hq
    exact hCore p hq hd
  have absent1048573 : 1048573 ∉ P := fun hp =>
    (by decide : ¬ 1048574 ≤ 1048573) (hCut 1048573 hp (by decide))
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({11} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      weight c ≠ B c → W c * weight p ≤ weight c := by
    intro p hp c _ hd hmin hne
    have hmin' (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
        c ≤ q := hmin q hq hq2 (by simpa using hq11) hqd
    by_cases hc3 : c = 3
    · subst c
      have eq := F3 3 (by decide) (by decide) (by decide) p hp 5 h5 hd (by decide)
      subst p
      decide +kernel
    by_cases hc5 : c = 5
    · subst c
      exact (F4 5 (by decide) (by decide) (by decide) h5d p hp hd).elim
    by_cases hc31 : c = 31
    · subst c
      have eq := F3 31 (by decide) (by decide) (by decide) p hp 61 h61 hd (by decide)
      subst p
      decide +kernel
    by_cases hc61 : c = 61
    · subst c
      exact (F8 61 (by decide) (by decide) (by decide) h61d p hp hd).elim
    by_cases hc7 : c = 7
    · subst c
      have eq := F3 7 (by decide) (by decide) (by decide) p hp 223 h223 hd (by decide)
      subst p
      decide +kernel
    by_cases hc223 : c = 223
    · subst c
      have eq := F3 223 (by decide) (by decide) (by decide) p hp 1783 h1783 hd (by decide)
      subst p
      decide +kernel
    by_cases hc1783 : c = 1783
    · subst c
      have eq := F3 1783 (by decide) (by decide) (by decide) p hp 228223 h228223 hd (by decide)
      rw [eq]
      decide +kernel
    by_cases hc43 : c = 43
    · subst c
      have eq := F3 43 (by decide) (by decide) (by decide) p hp 30271 h30271 hd (by decide)
      rw [eq]
      decide +kernel
    by_cases hc127 : c = 127
    · subst c
      exact far (by decide) (assigned_source127_ge hP E hC h228223 hCut hp hd hmin)
        (by decide +kernel)
    by_cases hc241 : c = 241
    · subst c
      have hge : 1283083 ≤ p := by
        by_contra! hlt
        have hlo := source_ge 241 p hp hd (by decide)
        have hout : p ∉ coreWith524287 := by
          intro hc
          exact (by decide : ∀ q ∈ coreWith524287, ¬ 241 ∣ q + 1) p hc hd
        have hMin (q : ℕ) (hq : q ∈ P) (hqout : q ∉ core) (hne228 : q ≠ 228223) :
            524287 ≤ q := by
          by_cases heq : q = 524287
          · exact heq ▸ le_rfl
          exact (by decide : 524287 ≤ 1048574).trans
            (hCut q hq (by simp [coreWith524287, hqout, hne228, heq]))
        have hc := OMA.Erdos1052Z11SmallPrimesAfter228223And524287.additional_below_1500000_of_minimum
          hP E hm4 he4 hC h240283 hMin hp hout (hlt.trans (by decide))
        exact (by decide : ∀ q ∈ OMA.Erdos1052Z11SmallPrimesAfter228223And524287.candidates,
          1048574 ≤ q → q < 1283083 → ¬ 241 ∣ q + 1) p hc hlo hlt hd
      exact far (by decide) hge (by decide +kernel)
    by_cases hc967 : c = 967
    · subst c
      have eq := F3 967 (by decide) (by decide) (by decide) p hp 1933 h1933 hd (by decide)
      rw [eq]
      decide +kernel
    by_cases hc1933 : c = 1933
    · subst c
      exact far (by decide) (assigned_source1933_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    by_cases hc30271 : c = 30271
    · subst c
      rcases assigned_source30271_cases (hP p hp).1 (hP p hp).2 hd hmin with rfl | hlo
      · decide +kernel
      · exact far (by decide) hlo (by decide +kernel)
    by_cases hc1331923 : c = 1331923
    · subst c
      exact far (by decide) (assigned_source1331923_ge (hP p hp).1 (hP p hp).2 hd hmin)
        (by decide +kernel)
    by_cases hc228223 : c = 228223
    · subst c
      exact far (by decide) (assigned_source_228223 (hP p hp).1 (hP p hp).2 hd hmin')
        (by decide +kernel)
    by_cases hc524287 : c = 524287
    · subst c
      rcases assigned_source_524287 (hP p hp).1 (hP p hp).2 hd hmin' with rfl | hlo
      · exact (absent1048573 hp).elim
      · exact far (by decide) hlo (by decide +kernel)
    exact (hne (by simp only [weight, hc3, hc5, hc31, hc61, hc7, hc223, hc1783, hc43, hc127, hc241,
      hc967, hc1933, hc30271, hc1331923, hc228223, hc524287, if_false])).elim
  obtain ⟨L, hLP, hLeaf, hmain⟩ :=
    master_gen hP hK (by positivity : 0 < 11 ^ e) E (weight)
      (fun p hp => weight_bounds (hP p hp).1.two_le) hstep
  have hOmitted : ∀ p ∈ omitted, p < 1048574 ∧ p ∉ coreWith524287 := by decide
  have hLeafEq (p : ℕ) (hp : p ∈ L) : leafWeight p = weight p := by
    have hnot : p ∉ omitted := by
      intro hmem
      obtain ⟨hsmall, hout⟩ := hOmitted p hmem
      exact (not_le_of_gt hsmall) (hCut p (hLP hp) hout)
    simp only [leafWeight, if_neg hnot]
  let M := L.filter (fun p => ¬ 11 ∣ p + 1)
  let Z := L.filter (fun p => 11 ∣ p + 1)
  have hLp : ∀ p ∈ L, p.Prime ∧ p ≠ 2 := fun p hp => hP p (hLP hp)
  have hβ (p : ℕ) (hp : p ∈ L) : 1 ≤ leafWeight p ∧ leafWeight p ≤ B p :=
    ⟨leafWeight_one (hLp p hp).1.two_le, by
      rw [hLeafEq p hp]
      exact (weight_bounds (hLp p hp).1.two_le).2⟩
  have hM := mersenne_product_with524287 (leafWeight) (L := M)
    (fun p hp => (hLp p (Finset.mem_filter.mp hp).1).1)
    (fun p hp => two_pow_of_no_odd_prime (fun q hq hq2 hqd => by
      obtain ⟨hpL, hpnd⟩ := Finset.mem_filter.mp hp
      have eq := Finset.mem_singleton.mp (hLeaf p hpL q hq hq2 hqd)
      exact hpnd (eq ▸ hqd)))
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (fun p hp => leafWeight_one (p := p) hp)
  have hZ := OMA.Erdos1052Z11FineLeavesFirstLayer.leaf_product (leafWeight) (L := Z)
    (fun p hp => hLp p (Finset.mem_filter.mp hp).1)
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2, fun q hq hq2 hqd =>
      Finset.mem_singleton.mp (hLeaf p (Finset.mem_filter.mp hp).1 q hq hq2 hqd)⟩)
    (fun p hp => hβ p (Finset.mem_filter.mp hp).1)
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
    (leafWeight_one (by decide)) (leafWeight_one (by decide))
  have hsplit : ∏ p ∈ L, leafWeight p = (∏ p ∈ M, leafWeight p) * ∏ p ∈ Z, leafWeight p := by
    symm
    simpa only [M, Z, not_not] using Finset.prod_filter_mul_prod_filter_not L
      (fun p => ¬ 11 ∣ p + 1) (leafWeight)
  have hconvert : ∏ p ∈ L, weight p = ∏ p ∈ L, leafWeight p :=
    Finset.prod_congr rfl (fun p hp => (hLeafEq p hp).symm)
  have htot : ∏ p ∈ L, weight p ≤ leafCap := by
    rw [hconvert, hsplit]
    exact mul_le_mul hM hZ
      (Finset.prod_nonneg fun p hp => zero_le_one.trans (hβ p (Finset.mem_filter.mp hp).1).1)
      (by decide +kernel)
  have hratio : ((1 + 11 ^ e : ℕ) : ℚ) / ((11 ^ e : ℕ) : ℚ) = 1 + 1 / (11 : ℚ) ^ e := by
    push_cast
    rw [add_div, div_self (by positivity : (11 : ℚ) ^ e ≠ 0)]
    exact add_comm _ _
  rw [hratio] at hmain
  have htwo : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 66 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have heleven : (1 : ℚ) / 11 ^ e ≤ 1 / 11 ^ 10 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) he)
  have hseeds : (1 + 1 / (2 : ℚ) ^ m) * (1 + 1 / (11 : ℚ) ^ e) ≤
      (1 + 1 / (2 : ℚ) ^ 66) * (1 + 1 / (11 : ℚ) ^ 10) :=
    mul_le_mul (add_le_add_right htwo 1) (add_le_add_right heleven 1) (by positivity) (by positivity)
  have hcap := mul_le_mul hseeds htot
    (Finset.prod_nonneg fun p hp => zero_le_one.trans ((weight_one p).trans
      (weight_bounds (hLp p hp).1.two_le).1)) (by positivity)
  exact (not_lt_of_ge (hmain.trans hcap)) (seed_cap_lt_two)

/-- With 30271, 228223 and 524287 in the simple-prime core,
there is a simple prime below 1048574 outside that core. -/
theorem fourth_exists_below {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (h13 : 13 ∉ P) (h240283 : 240283 ∉ P)
    (hC : core ⊆ P) (h228223 : 228223 ∈ P) (h524287 : 524287 ∈ P) :
    ∃ p ∈ P, p ∉ coreWith524287 ∧ p < 1048574 := by
  by_contra! hCut
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow hd))
  have h11 : 11 ∉ P := by
    intro hp
    have h3 := (setup5 hP (by decide : Nat.Prime 11) (by decide) E hm4).2.2.2
    exact (by decide : (11 : ℕ) ≠ 5) (h3 11 hp (by decide))
  have hLargeCore : coreWith524287 ⊆ P :=
    Finset.insert_subset h524287 (Finset.insert_subset h228223 hC)
  have hTwo : 2 ^ 66 ∣ ∏ q ∈ coreWith524287, (q + 1) := by decide +kernel
  have hEleven : 11 ^ 6 ∣ ∏ q ∈ coreWith524287, (q + 1) := by decide +kernel
  have hsubset := Finset.prod_dvd_prod_of_subset _ _ (fun q : ℕ => q + 1) hLargeCore
  obtain ⟨hm, he⟩ := valuation_lower_bounds_of_balance hP E h11
    (hTwo.trans hsubset) (hEleven.trans hsubset)
  have hm66 : 66 ≤ m := by omega
  have he10 : 10 ≤ e := by
    by_contra! ht
    have he6 : e = 6 := by omega
    obtain ⟨_, _, _, _, _, _, F7, _⟩ := facts hP hK E
    have hd : 13 ∣ 1 + 11 ^ e := he6.symm ▸ (by decide : 13 ∣ 1 + 11 ^ 6)
    exact h13 (F7 13 (by decide) (by decide) (by decide) hd)
  exact exclude_case hP E hm66 he10 hm4 he4 hC h228223 h240283 hCut

end OMA.Erdos1052Z11FourthAt228223Second
