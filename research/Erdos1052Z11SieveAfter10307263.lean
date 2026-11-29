import Erdos1052Z11DivisorsAt10307263
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SieveAfter10307263

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAt10307263 (coreWith103)
open OMA.Erdos1052Z11NextUpperAfter7496191 (coreWith749)
open OMA.Erdos1052Z11CompatibleDivisorsAfter7496191 (further_prime_ge_of_10307263)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
open private supported_eleven two_dvd_succ from Erdos1052Z11UniqueSource862117
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- Odd successor factors other than 11 that are still available in this core. -/
private def available : Finset ℕ :=
  {1933, 228223, 493567, 1048573, 1331923, 2704591, 7496191, 10307263}

private def multiplierList : List ℕ :=
  [1, 1933, 228223, 493567, 1048573, 1331923, 2704591, 7496191, 10307263, 441155059, 954065011]

private def multipliers : Finset ℕ := multiplierList.toFinset

/-- Candidates for the least simple prime outside the core, when 46137211 is absent. -/
def candidates : Finset ℕ :=
  {77948683, 87093247, 119002003, 252706303, 253755391, 348372991, 428717761,
    453519571, 738197503, 959512447, 1289301463, 1319329663, 1714871047}

private theorem core_cover : ∀ c ∈ coreWith103,
    c = 5 ∨ c = 61 ∨ c ∈ available ∨ ∃ q ∈ coreWith103, c ∣ q + 1 := by decide +kernel

private theorem multipliers_cover : ∀ T ∈ available.powerset,
    2 * (∏ c ∈ T, c) ≤ 2100000000 → (∏ c ∈ T, c) ∈ multipliers := by
  decide +kernel

private theorem five_dvd_seed {m : ℕ} (hm4 : m % 4 = 2) : 5 ∣ 2 ^ m + 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, m = 4 * j + 2 := ⟨m / 4, by omega⟩
  apply Nat.dvd_of_mod_eq_zero
  rw [pow_add, pow_mul, Nat.add_mod, Nat.mul_mod, Nat.pow_mod]
  norm_num

/-- When the other prime factors of the successor lie in the core, its odd
part away from 11 is a squarefree product of the unused factors. -/
private theorem successor_shape {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2)
    (hC : coreWith103 ⊆ P) (hp : p ∈ P) (hpOut : p ∉ coreWith103)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWith103) :
    ∃ a b : ℕ, 0 < a ∧ ∃ T ⊆ available,
      p + 1 = 2 ^ a * 11 ^ b * ∏ c ∈ T, c := by
  classical
  obtain ⟨_, _, F3, F4, _, F6, _, F8⟩ := facts hP (supported_eleven (e := e)) E
  have hAllowed (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ available := by
    have hc11' : c ∉ ({11} : Finset ℕ) := by simpa using hc11
    have hcC := hFactors c hc hc2 hc11 hcd
    rcases core_cover c hcC with rfl | rfl | hcFree | ⟨q, hq, hqd⟩
    · exact (F4 5 (by decide) (by decide) (by decide) (five_dvd_seed hm4) p hp hcd).elim
    · exact (F8 61 (by decide) (by decide) (by decide)
        (sixty_one_dvd_eleven_pow_add_one he4) p hp hcd).elim
    · exact hcFree
    · have hpEq := F3 c hc hc2 hc11' p hp q (hC hq) hcd hqd
      exact (hpOut (hpEq ▸ hq)).elim
  let S := insert 2 (insert 11 available)
  have hSupp : (p + 1).primeFactors ⊆ S := by
    intro c hc
    obtain ⟨hcPrime, hcd, _⟩ := Nat.mem_primeFactors.mp hc
    by_cases htwo : c = 2
    · exact Finset.mem_insert.mpr (Or.inl htwo)
    by_cases heleven : c = 11
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl heleven)))
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hAllowed c hcPrime htwo heleven hcd))
  have hAvailable : available ⊆ coreWith103 := by decide
  let T := available.filter (fun c => c ∣ p + 1)
  have hpow : (∏ c ∈ available, c ^ (p + 1).factorization c) = ∏ c ∈ T, c := by
    rw [show T = available.filter (fun c => c ∣ p + 1) by rfl, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro c hc
    split_ifs with hd
    · have hcp := (hP c (hC (hAvailable hc))).1
      have hc2 := (hP c (hC (hAvailable hc))).2
      have hc11 : c ∉ ({11} : Finset ℕ) := by
        have hn : ∀ r ∈ available, r ∉ ({11} : Finset ℕ) := by decide
        exact hn c hc
      have hlo := (hcp.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hd
      have hhi : (p + 1).factorization c < 2 := by
        by_contra! h
        have hdvd := (hcp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr h
        exact F6 c hcp hc2 hc11 p hp (by simpa only [pow_two] using hdvd)
      have heq := Nat.le_antisymm (Nat.le_of_lt_succ hhi) hlo
      rw [heq, pow_one]
    · rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]
  have hE : p + 1 = ∏ c ∈ S, c ^ (p + 1).factorization c := by
    calc
      p + 1 = ∏ c ∈ (p + 1).primeFactors, c ^ (p + 1).factorization c :=
        (Nat.prod_factorization_pow_eq_self (Nat.succ_ne_zero p)).symm
      _ = ∏ c ∈ S, c ^ (p + 1).factorization c := by
        apply Finset.prod_subset hSupp
        intro c _ hcNot
        have hzero := Finsupp.notMem_support_iff.mp
          (show c ∉ (p + 1).factorization.support by simpa only [Nat.support_factorization] using hcNot)
        rw [hzero, pow_zero]
  have hTwo : 2 ∣ p + 1 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  have ha : 0 < (p + 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (Nat.succ_ne_zero p)).mp hTwo
  refine ⟨(p + 1).factorization 2, (p + 1).factorization 11, ha, T, Finset.filter_subset _ _, ?_⟩
  calc
    p + 1 = ∏ c ∈ S, c ^ (p + 1).factorization c := hE
    _ = 2 ^ (p + 1).factorization 2 * 11 ^ (p + 1).factorization 11 * ∏ c ∈ T, c := by
      simp only [S, Finset.prod_insert (by decide : 2 ∉ insert 11 available),
        Finset.prod_insert (by decide : 11 ∉ available), hpow, mul_assoc]

private def witness : ℕ → ℕ
  | 31588287 => 3
  | 31670271 => 3
  | 31719423 => 3
  | 33554335 => 5
  | 33554431 => 31
  | 38974341 => 3
  | 40167247 => 139
  | 41165167 => 151
  | 41229051 => 3
  | 41229055 => 5
  | 42621535 => 5
  | 43273455 => 3
  | 43433895 => 3
  | 43546623 => 3
  | 43614207 => 3
  | 46137343 => 7
  | 55229965 => 5
  | 56602105 => 5
  | 56689951 => 17
  | 58425087 => 3
  | 58604611 => 13
  | 59501001 => 3
  | 59876607 => 3
  | 59969527 => 61
  | 59969535 => 3
  | 63176575 => 5
  | 63340543 => 7
  | 63438847 => 631
  | 67108671 => 3
  | 67108863 => 3
  | 80334495 => 3
  | 82330335 => 3
  | 82458103 => 7
  | 82458111 => 3
  | 85243071 => 3
  | 86546911 => 11
  | 86867791 => 19
  | 87228415 => 5
  | 92274423 => 3
  | 92274687 => 3
  | 110459931 => 3
  | 113204211 => 3
  | 113379903 => 3
  | 116850175 => 5
  | 117209223 => 3
  | 119443213 => 5501
  | 119753215 => 5
  | 119939055 => 3
  | 119939071 => 7
  | 126353151 => 3
  | 126681087 => 3
  | 126877695 => 3
  | 134217343 => 13
  | 134217727 => 7
  | 155897367 => 3
  | 160668991 => 7
  | 164660671 => 7
  | 164916201 => 3
  | 164916207 => 3
  | 164916223 => 43
  | 170486143 => 23
  | 173093823 => 3
  | 173735583 => 3
  | 174186495 => 3
  | 174456831 => 3
  | 184548847 => 7
  | 184549375 => 5
  | 220919863 => 1091
  | 226408423 => 29
  | 226759785 => 3
  | 226759807 => 41
  | 233700351 => 3
  | 234418447 => 19
  | 238004007 => 3
  | 238886427 => 3
  | 239506431 => 3
  | 239878111 => 11
  | 239878143 => 3
  | 253362175 => 5
  | 253754665 => 5
  | 268434687 => 3
  | 268435455 => 3
  | 311794735 => 5
  | 321337983 => 3
  | 322325365 => 5
  | 329321343 => 3
  | 329832403 => 43
  | 329832415 => 5
  | 329832447 => 3
  | 340972287 => 3
  | 346187647 => 13
  | 347471167 => 73
  | 348913663 => 7
  | 369097695 => 3
  | 369098751 => 3
  | 441839727 => 3
  | 452816847 => 3
  | 453519615 => 3
  | 467400703 => 7
  | 468836895 => 3
  | 476008015 => 5
  | 477772855 => 5
  | 479012863 => 7
  | 479756223 => 3
  | 479756287 => 23
  | 505412607 => 3
  | 506724351 => 3
  | 507509331 => 3
  | 507510783 => 3
  | 536869375 => 5
  | 536870911 => 233
  | 607529625 => 3
  | 622623165 => 3
  | 623589471 => 3
  | 642675967 => 59
  | 644650731 => 3
  | 654511021 => 223
  | 658642687 => 839
  | 659664807 => 3
  | 659664831 => 3
  | 659664895 => 5
  | 681944575 => 5
  | 692375295 => 3
  | 694942335 => 3
  | 696745983 => 3
  | 697827327 => 3
  | 738195391 => 19
  | 857435523 => 3
  | 882310117 => 13
  | 883679455 => 5
  | 905633695 => 5
  | 907039143 => 3
  | 907039231 => 7
  | 934801407 => 3
  | 937673791 => 29
  | 952016031 => 3
  | 955545711 => 3
  | 958025727 => 3
  | 959512575 => 3
  | 1010825215 => 5
  | 1013448703 => 29
  | 1015018663 => 197
  | 1015021567 => 7
  | 1073738751 => 3
  | 1073741823 => 3
  | 1215059251 => 7
  | 1245246331 => 7
  | 1247178943 => 19
  | 1285351935 => 3
  | 1309022043 => 3
  | 1313875353 => 3
  | 1317285375 => 3
  | 1319329615 => 5
  | 1319329791 => 3
  | 1363889151 => 3
  | 1384750591 => 7
  | 1389884671 => 7
  | 1393491967 => 7
  | 1395654655 => 5
  | 1476390783 => 3
  | 1476395007 => 3
  | 1764620235 => 3
  | 1767358911 => 3
  | 1811267391 => 3
  | 1814078221 => 18913
  | 1814078287 => 7
  | 1814078463 => 3
  | 1869602815 => 5
  | 1875347583 => 3
  | 1904032063 => 67
  | 1908130021 => 7
  | 1911091423 => 5471
  | 1916051455 => 5
  | 1919024895 => 3
  | 1919025151 => 281
  | 2021650431 => 3
  | 2026897407 => 3
  | 2030037327 => 3
  | 2030043135 => 3
  | _ => 0

private def cell (p : ℕ) : Bool :=
  if 30523381 ≤ p ∧ p < 2100000000 ∧ p ∉ insert 46137211 candidates then
    let d := witness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def row (a : ℕ) : Bool :=
  if 0 < a then
    (List.range 9).all fun b => multiplierList.all fun d => cell (2 ^ a * 11 ^ b * d - 1)
  else true

private theorem checked (a : Fin 31) : row a = true := by
  fin_cases a <;> decide +kernel

private theorem interval_cases {p a b d : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hd : d ∈ multipliers) (hform : p + 1 = 2 ^ a * 11 ^ b * d)
    (hlo : 30523381 ≤ p) (hhi : p < 2100000000) : p ∈ insert 46137211 candidates := by
  have hdPos : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hform)
  have ha31 : a < 31 := by
    by_contra! h
    have hle : 2 ^ a ≤ p + 1 := by
      rw [hform, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact (by decide : ¬ 2 ^ 31 ≤ 2100000000)
      ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h).trans (hle.trans (Nat.succ_le_of_lt hhi)))
  have hb9 : b < 9 := by
    by_contra! h
    have hle : 11 ^ b ≤ p + 1 := by
      rw [hform, mul_comm (2 ^ a)]
      exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_mul_of_pos_right _ hdPos)
    exact (by decide : ¬ 11 ^ 9 ≤ 2100000000)
      ((Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h).trans (hle.trans (Nat.succ_le_of_lt hhi)))
  have hrow := checked ⟨a, ha31⟩
  change row a = true at hrow
  simp only [row, if_pos ha] at hrow
  have hcol := List.all_eq_true.mp hrow b (List.mem_range.mpr hb9)
  have hcell := List.all_eq_true.mp hcol d (List.mem_toFinset.mp hd)
  rw [← hform, Nat.add_sub_cancel] at hcell
  by_contra hbad
  have hD : 1 < witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [cell, if_pos (show
      30523381 ≤ p ∧ p < 2100000000 ∧ p ∉ insert 46137211 candidates from ⟨hlo, hhi, hbad⟩)] using hcell)
  exact Nat.not_prime_of_dvd_of_lt hD.2.2 hD.1 hD.2.1 hp

private theorem supported_interval_cases {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ coreWith103)
    (hFactors : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 11 → q ∣ p + 1 → q ∈ coreWith103)
    (hLo : 30523381 ≤ p) (hHi : p < 2100000000) : p ∈ insert 46137211 candidates := by
  obtain ⟨a, b, ha, T, hT, hEq⟩ := successor_shape hP E hm4 he4 hC hp hpOut hFactors
  let d := ∏ c ∈ T, c
  have hTwo : 2 ≤ 2 ^ a * 11 ^ b :=
    (show 2 ^ 1 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide) ha).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hD : d ∈ multipliers := by
    apply multipliers_cover T (Finset.mem_powerset.mpr hT)
    exact (Nat.mul_le_mul_right d hTwo).trans (hEq ▸ Nat.succ_le_of_lt hHi)
  exact interval_cases (hP p hp).1 ha hD hEq hLo hHi

/-- If a prime below 2100000000 is least outside the core with 10307263
and 46137211 is absent, it belongs to the thirteen certified alternatives. -/
theorem least_mem_candidates_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hNo461 : 46137211 ∉ P) (hp : p ∈ P) (hpOut : p ∉ coreWith103)
    (hMin : ∀ q ∈ P, q ∉ coreWith103 → p ≤ q) (hHi : p < 2100000000) :
    p ∈ candidates := by
  have hC749 : coreWith749 ⊆ P := fun _ hc => hC (Finset.mem_insert_of_mem hc)
  have h103 : 10307263 ∈ P := hC (Finset.mem_insert_self _ _)
  have hLo := further_prime_ge_of_10307263 hP E hC749 h103 p hp hpOut
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    have hcP := (facts hP (supported_eleven (e := e)) E).1 c hc hc2
      (by simpa using hc11) p hp hcd
    have hcLt : c < p := by
      have htwo := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
      have hcle := hc.two_le
      omega
    by_contra hcOut
    exact (not_le_of_gt hcLt) (hMin c hcP hcOut)
  have hc := supported_interval_cases hP E hm4 he4 hC hp hpOut hFactors hLo hHi
  exact (Finset.mem_insert.mp hc).resolve_left (fun heq => hNo461 (heq ▸ hp))

/-- An abundance upper bound selects a nonempty subset of the finite sieve. -/
theorem exists_least_cases_of_balance {m e N : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P) (hNo461 : 46137211 ∉ P)
    (hN : N ≤ 2100000000) (hUpper : ∃ q ∈ P, q ∉ coreWith103 ∧ q < N) :
    ∃ p ∈ candidates.filter (fun q => q < N), p ∈ P ∧ p ∉ coreWith103 ∧
      ∀ q ∈ P, q ∉ coreWith103 → p ≤ q := by
  classical
  obtain ⟨q, hq, hqout, hqN⟩ := hUpper
  have hex : ∃ p, p ∈ P ∧ p ∉ coreWith103 := ⟨q, hq, hqout⟩
  let p := Nat.find hex
  have hp := Nat.find_spec hex
  have hmin (r : ℕ) (hr : r ∈ P) (hrout : r ∉ coreWith103) : p ≤ r :=
    Nat.find_min' hex ⟨hr, hrout⟩
  have hpN := (hmin q hq hqout).trans_lt hqN
  have hpc := least_mem_candidates_of_balance hP E hm4 he4 hC hNo461 hp.1 hp.2 hmin (hpN.trans_le hN)
  exact ⟨p, Finset.mem_filter.mpr ⟨hpc, hpN⟩, hp.1, hp.2, hmin⟩

/-- If all additional primes are at least 87093248, 348372991 is the only simple
source of 1933 below 2100000000. -/
theorem source1933_cases_above_87093247_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hFar : ∀ q ∈ P, q ∉ coreWith103 → 87093248 ≤ q)
    (hp : p ∈ P) (hSrc : 1933 ∣ p + 1) : p = 348372991 ∨ 2100000000 ≤ p := by
  by_cases hHi : p < 2100000000
  · left
    have hNoFixed : ∀ q ∈ coreWith103, ¬ 1933 ∣ q + 1 := by decide
    have hpOut : p ∉ coreWith103 := fun h => hNoFixed p h hSrc
    have hpLo := hFar p hp hpOut
    have h2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
    obtain ⟨k, hk⟩ := (by decide : Nat.Coprime 2 1933).mul_dvd_of_dvd_of_dvd h2 hSrc
    change p + 1 = 3866 * k at hk
    have hkPos : 0 < k := by omega
    have hkSmall : k < 600000 := by omega
    have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
        (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
      by_contra hcOut
      have hcP := (facts hP (supported_eleven (e := e)) E).1 c hc hc2
        (by simpa using hc11) p hp hcd
      have hc1933 : c ≠ 1933 := fun h => hcOut (h ▸ (by decide : 1933 ∈ coreWith103))
      have hNotBase : ¬ c ∣ 3866 := by
        intro h
        change c ∣ 2 * 1933 at h
        rcases hc.dvd_mul.mp h with h | h
        · exact hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h)
        · exact hc1933 ((Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 1933)).mp h)
      have hck := (hc.dvd_mul.mp (hk ▸ hcd)).resolve_left hNotBase
      exact (not_le_of_gt ((Nat.le_of_dvd hkPos hck).trans_lt
        (hkSmall.trans (by decide : 600000 < 87093248)))) (hFar c hcP hcOut)
    have hmem := supported_interval_cases hP E hm4 he4 hC hp hpOut hFactors
      ((by decide : 30523381 ≤ 87093248).trans hpLo) hHi
    have hcheck : ∀ q ∈ insert 46137211 candidates,
        87093248 ≤ q → 1933 ∣ q + 1 → q = 348372991 := by decide +kernel
    exact hcheck p hmem hpLo hSrc
  · exact Or.inr (Nat.le_of_not_gt hHi)

/-- If 253755391 is the least additional prime, 348372991 is the only simple
source of 1933 below 2100000000. -/
theorem source1933_cases_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hFar : ∀ q ∈ P, q ∉ coreWith103 → 253755391 ≤ q)
    (hp : p ∈ P) (hSrc : 1933 ∣ p + 1) : p = 348372991 ∨ 2100000000 ≤ p :=
  source1933_cases_above_87093247_of_balance hP E hm4 he4 hC
    (fun q hq hout => (by decide : 87093248 ≤ 253755391).trans (hFar q hq hout)) hp hSrc

/-- If the least outside prime is 253755391, every other outside prime
is at least 348372991. -/
theorem further_ge_after_253755391_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ q ∈ P, (q + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ q ∈ P, q)
    (hm4 : m % 4 = 2) (he4 : e % 4 = 2) (hC : coreWith103 ⊆ P)
    (hFar : ∀ q ∈ P, q ∉ coreWith103 → 253755391 ≤ q)
    (hp : p ∈ P) (hpOut : p ∉ insert 253755391 coreWith103) :
    348372991 ≤ p := by
  by_contra! hSmall
  have hpC : p ∉ coreWith103 := fun h => hpOut (Finset.mem_insert_of_mem h)
  have hLo := hFar p hp hpC
  have hFactors (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2) (hc11 : c ≠ 11)
      (hcd : c ∣ p + 1) : c ∈ coreWith103 := by
    by_contra hcOut
    have hcP := (facts hP (supported_eleven (e := e)) E).1 c hc hc2
      (by simpa using hc11) p hp hcd
    have hclo := hFar c hcP hcOut
    have htwo := two_mul_le hc hc2 (hP p hp).1 (hP p hp).2 hcd
    omega
  have hmem := supported_interval_cases hP E hm4 he4 hC hp hpC hFactors
    ((by decide : 30523381 ≤ 253755391).trans hLo) (hSmall.trans (by decide))
  have hcheck : ∀ q ∈ insert 46137211 candidates,
      253755391 ≤ q → q < 348372991 → q = 253755391 := by decide +kernel
  exact hpOut (Finset.mem_insert.mpr (Or.inl (hcheck p hmem hLo hSmall)))

end OMA.Erdos1052Z11SieveAfter10307263
