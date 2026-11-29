import Erdos1052Z11After1783And240283
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11Sources1783And1933At240283

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open OMA.Erdos1052Z11ValuationWith240283 (core)
open OMA.Erdos1052Z11After1783And240283 (additional_prime_of_balance)
open private cofactors cutoff_of_balance shape_of_supported_successor sixty_one_dvd_seed
  from Erdos1052Z11Source117127At240283
open private two_dvd_succ from Erdos1052Z11UniqueSource862117

set_option maxRecDepth 32768
set_option maxHeartbeats 700000

private def candidates1783 : List ℕ := [228223, 27615103, 37970767, 80334847, 208839223, 607532287]

private def composite1783 : List (ℕ × ℕ) := [
  (28527, 3),
  (39225, 3),
  (57055, 5),
  (78451, 19),
  (114111, 3),
  (156903, 3),
  (313807, 13),
  (431485, 5),
  (456447, 3),
  (627615, 3),
  (859405, 5),
  (862971, 3),
  (912895, 5),
  (1255231, 79),
  (1718811, 3),
  (1725943, 23),
  (1825791, 3),
  (2510463, 3),
  (3437623, 7),
  (3451887, 3),
  (3651583, 13),
  (4746345, 3),
  (5020927, 367),
  (6875247, 3),
  (6893077, 23),
  (6903775, 5),
  (7303167, 3),
  (9453465, 3),
  (9492691, 13),
  (10041855, 3),
  (13750495, 5),
  (13786155, 3),
  (13807551, 3),
  (14606335, 5),
  (18906931, 31),
  (18985383, 3),
  (20083711, 37),
  (27500991, 3),
  (27572311, 13),
  (29212671, 3),
  (37813863, 3),
  (40167423, 3),
  (52209805, 5),
  (55001983, 59),
  (55144623, 3),
  (55230207, 3),
  (58425343, 29),
  (75627727, 7),
  (75823857, 3),
  (75941535, 3),
  (103988125, 5),
  (104419611, 3),
  (110003967, 3),
  (110289247, 137),
  (110460415, 5),
  (116850687, 3),
  (151255455, 3),
  (151647715, 5),
  (151883071, 2039),
  (160669695, 3),
  (207972685, 5),
  (207976251, 3),
  (220007935, 5),
  (220578495, 3),
  (220920831, 3),
  (233701375, 5),
  (302510911, 89),
  (303295431, 3),
  (303766143, 3),
  (321339391, 137),
  (415945371, 3),
  (415952503, 19),
  (417674881, 13),
  (417678447, 3),
  (440015871, 3),
  (441156991, 11),
  (441841663, 139),
  (467399185, 5),
  (467402751, 3),
  (574307865, 3),
  (605021823, 3),
  (606590863, 1789),
  (642678783, 3)
]

private def candidates1933 : List ℕ := [3726823, 29938303, 87093247, 348372991, 452812981]

private def composite1933 : List (ℕ × ℕ) := [
  (30927, 3),
  (42525, 3),
  (61855, 5),
  (85051, 17),
  (123711, 3),
  (170103, 3),
  (247423, 11),
  (340207, 7),
  (467785, 5),
  (494847, 3),
  (680415, 3),
  (931705, 5),
  (935571, 3),
  (989695, 5),
  (1360831, 41),
  (1863411, 3),
  (1871143, 331),
  (1979391, 3),
  (2721663, 3),
  (3742287, 3),
  (3958783, 19),
  (5145645, 3),
  (5443327, 43),
  (6893077, 23),
  (7453647, 3),
  (7484575, 5),
  (7917567, 3),
  (10248765, 3),
  (10291291, 37),
  (10886655, 3),
  (13786155, 3),
  (14907295, 5),
  (14969151, 3),
  (15835135, 5),
  (20497531, 23),
  (20582583, 3),
  (21773311, 7),
  (27572311, 13),
  (29814591, 3),
  (31670271, 3),
  (40995063, 3),
  (41165167, 151),
  (43546623, 3),
  (55144623, 3),
  (56602105, 5),
  (59629183, 17),
  (59876607, 3),
  (63340543, 7),
  (75823857, 3),
  (81990127, 109),
  (82330335, 3),
  (110289247, 137),
  (112736425, 5),
  (113204211, 3),
  (119258367, 3),
  (119753215, 5),
  (126681087, 3),
  (151647715, 5),
  (163980255, 3),
  (164660671, 7),
  (174186495, 3),
  (220578495, 3),
  (225468985, 5),
  (225472851, 3),
  (226408423, 29),
  (238516735, 5),
  (239506431, 3),
  (253362175, 5),
  (303295431, 3),
  (327960511, 67),
  (329321343, 3),
  (441156991, 11),
  (450937971, 3),
  (450945703, 13),
  (452816847, 3),
  (477033471, 3),
  (479012863, 7),
  (506720485, 5),
  (506724351, 3),
  (606590863, 1789),
  (622623165, 3),
  (655921023, 3),
  (658642687, 839),
  (696745983, 3),
  (834062437, 13)
]

private def candidates (s : ℕ) : List ℕ := if s = 1783 then candidates1783 else candidates1933

private def compositeWitness (s p : ℕ) : ℕ :=
  let table := if s = 1783 then composite1783 else composite1933
  (((table.find? (fun row => row.1 == p)).map Prod.snd).getD 0)

private def checkedCase (s k : ℕ) : Bool :=
  let p := 2 * s * k - 1
  if k < 228223 ∧ 25300 ≤ p ∧ ¬ s ∣ k ∧ p ∉ candidates s then
    let d := compositeWitness s p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private def checkedRow (s a : ℕ) : Bool :=
  (List.range 6).all (fun b => cofactors.all (fun c => checkedCase s (2 ^ a * 11 ^ b * c)))

private theorem checked_1783_0 : checkedRow 1783 0 = true := by decide
private theorem checked_1783_1 : checkedRow 1783 1 = true := by decide
private theorem checked_1783_2 : checkedRow 1783 2 = true := by decide
private theorem checked_1783_3 : checkedRow 1783 3 = true := by decide
private theorem checked_1783_4 : checkedRow 1783 4 = true := by decide
private theorem checked_1783_5 : checkedRow 1783 5 = true := by decide
private theorem checked_1783_6 : checkedRow 1783 6 = true := by decide
private theorem checked_1783_7 : checkedRow 1783 7 = true := by decide
private theorem checked_1783_8 : checkedRow 1783 8 = true := by decide
private theorem checked_1783_9 : checkedRow 1783 9 = true := by decide
private theorem checked_1783_10 : checkedRow 1783 10 = true := by decide
private theorem checked_1783_11 : checkedRow 1783 11 = true := by decide
private theorem checked_1783_12 : checkedRow 1783 12 = true := by decide
private theorem checked_1783_13 : checkedRow 1783 13 = true := by decide
private theorem checked_1783_14 : checkedRow 1783 14 = true := by decide
private theorem checked_1783_15 : checkedRow 1783 15 = true := by decide
private theorem checked_1783_16 : checkedRow 1783 16 = true := by decide
private theorem checked_1783_17 : checkedRow 1783 17 = true := by decide

private theorem checked_rows_1783 (a : ℕ) (ha : a ≤ 17) :
    checkedRow 1783 a = true := by
  interval_cases a
  · exact checked_1783_0
  · exact checked_1783_1
  · exact checked_1783_2
  · exact checked_1783_3
  · exact checked_1783_4
  · exact checked_1783_5
  · exact checked_1783_6
  · exact checked_1783_7
  · exact checked_1783_8
  · exact checked_1783_9
  · exact checked_1783_10
  · exact checked_1783_11
  · exact checked_1783_12
  · exact checked_1783_13
  · exact checked_1783_14
  · exact checked_1783_15
  · exact checked_1783_16
  · exact checked_1783_17

private theorem checked_1933_0 : checkedRow 1933 0 = true := by decide
private theorem checked_1933_1 : checkedRow 1933 1 = true := by decide
private theorem checked_1933_2 : checkedRow 1933 2 = true := by decide
private theorem checked_1933_3 : checkedRow 1933 3 = true := by decide
private theorem checked_1933_4 : checkedRow 1933 4 = true := by decide
private theorem checked_1933_5 : checkedRow 1933 5 = true := by decide
private theorem checked_1933_6 : checkedRow 1933 6 = true := by decide
private theorem checked_1933_7 : checkedRow 1933 7 = true := by decide
private theorem checked_1933_8 : checkedRow 1933 8 = true := by decide
private theorem checked_1933_9 : checkedRow 1933 9 = true := by decide
private theorem checked_1933_10 : checkedRow 1933 10 = true := by decide
private theorem checked_1933_11 : checkedRow 1933 11 = true := by decide
private theorem checked_1933_12 : checkedRow 1933 12 = true := by decide
private theorem checked_1933_13 : checkedRow 1933 13 = true := by decide
private theorem checked_1933_14 : checkedRow 1933 14 = true := by decide
private theorem checked_1933_15 : checkedRow 1933 15 = true := by decide
private theorem checked_1933_16 : checkedRow 1933 16 = true := by decide
private theorem checked_1933_17 : checkedRow 1933 17 = true := by decide

private theorem checked_rows_1933 (a : ℕ) (ha : a ≤ 17) :
    checkedRow 1933 a = true := by
  interval_cases a
  · exact checked_1933_0
  · exact checked_1933_1
  · exact checked_1933_2
  · exact checked_1933_3
  · exact checked_1933_4
  · exact checked_1933_5
  · exact checked_1933_6
  · exact checked_1933_7
  · exact checked_1933_8
  · exact checked_1933_9
  · exact checked_1933_10
  · exact checked_1933_11
  · exact checked_1933_12
  · exact checked_1933_13
  · exact checked_1933_14
  · exact checked_1933_15
  · exact checked_1933_16
  · exact checked_1933_17

private theorem candidate_of_checked {p s k : ℕ}
    (hp : p.Prime) (hplow : 25300 ≤ p) (hk : k < 228223) (hnd : ¬ s ∣ k)
    (hpk : p + 1 = 2 * s * k) (row : checkedCase s k = true) : p ∈ candidates s := by
  by_contra hnot
  have hpeq : 2 * s * k - 1 = p := by rw [← hpk, Nat.add_sub_cancel]
  have positive : k < 228223 ∧ 25300 ≤ p ∧ ¬ s ∣ k ∧ p ∉ candidates s :=
    ⟨hk, hplow, hnd, hnot⟩
  have witness : 1 < compositeWitness s p ∧ compositeWitness s p < p ∧ compositeWitness s p ∣ p :=
    of_decide_eq_true (by simpa only [checkedCase, hpeq, if_pos positive] using row)
  exact Nat.not_prime_of_dvd_of_lt witness.2.2 witness.1 witness.2.1 hp

private theorem eq_of_dvd_of_lt_twice {r k : ℕ} (hpos : 0 < k) (hlt : k < r * 2)
    (hd : r ∣ k) : k = r := by
  obtain ⟨j, rfl⟩ := hd
  have hj0 : j ≠ 0 := by
    intro hj
    simp [hj] at hpos
  have hj2 : j < 2 := by
    by_contra! hj
    exact (Nat.not_le_of_gt hlt) (Nat.mul_le_mul_left r hj)
  have hj1 : j = 1 := by omega
  simp [hj1]

private theorem cofactor_cases {m e p s k : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hp : p ∈ P) (hpOut : p ∉ core) (hpk : p + 1 = 2 * s * k)
    (hk0 : 0 < k) (hk : k < 228223) :
    k = 117127 ∨ k = 131071 ∨ ∃ a ≤ 17, ∃ b ≤ 5, ∃ c ∈ cofactors, 2 ^ a * 11 ^ b * c = k := by
  by_cases h117 : 117127 ∣ k
  · exact Or.inl (eq_of_dvd_of_lt_twice hk0 (hk.trans (by decide)) h117)
  by_cases h131 : 131071 ∣ k
  · exact Or.inr (Or.inl (eq_of_dvd_of_lt_twice hk0 (hk.trans (by decide)) h131))
  right
  right
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : (11 : ℕ).Prime)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨F1, _, F3, _, _, F6, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5no, h3source⟩ := setup5 hP (by decide) (by decide) E hm
  have into_successor {d : ℕ} (hd : d ∣ k) : d ∣ p + 1 := by
    rw [hpk]
    exact hd.trans (dvd_mul_left k (2 * s))
  have uniq (r t : ℕ) (hr : r.Prime) (hr2 : r ≠ 2) (hr11 : r ≠ 11)
      (ht : t ∈ core) (hrp : r ∣ p + 1) (hrt : r ∣ t + 1) : False :=
    hpOut ((F3 r hr hr2 (Finset.notMem_singleton.mpr hr11) p hp t (hC ht) hrp hrt) ▸ ht)
  have support : k.primeFactors ⊆ ({2, 11, 241, 1783, 1933, 58321} : Finset ℕ) := by
    intro r hr
    obtain ⟨hrPr, hrd, _⟩ := Nat.mem_primeFactors.mp hr
    by_cases hr2 : r = 2
    · subst r; decide
    by_cases hr11 : r = 11
    · subst r; decide
    have hrle := Nat.le_of_dvd hk0 hrd
    have hrd' := into_successor hrd
    have hrP := F1 r hrPr hr2 (Finset.notMem_singleton.mpr hr11) p hp hrd'
    by_cases hrC : r ∈ core
    · simp only [core, Finset.mem_insert, Finset.mem_singleton] at hrC
      rcases hrC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      · exact (hpOut ((h3source p hp hrd') ▸ (by decide : 5 ∈ core))).elim
      · exact (h5no p hp hrd').elim
      · exact (uniq 7 223 hrPr (by decide) (by decide) (by decide) hrd' (by decide)).elim
      · exact (uniq 31 61 hrPr (by decide) (by decide) (by decide) hrd' (by decide)).elim
      · exact (uniq 43 240283 hrPr (by decide) (by decide) (by decide) hrd' (by decide)).elim
      · exact (F8 61 hrPr (by decide) (by decide) (sixty_one_dvd_seed he) p hp hrd').elim
      · exact (uniq 127 240283 hrPr (by decide) (by decide) (by decide) hrd' (by decide)).elim
      · exact (uniq 223 1783 hrPr (by decide) (by decide) (by decide) hrd' (by decide)).elim
      · decide
      · exact (uniq 967 1933 hrPr (by decide) (by decide) (by decide) hrd' (by decide)).elim
      · decide
      · decide
      · exact ((not_le_of_gt hk) ((by decide : 228223 ≤ 240283).trans (Nat.le_of_dvd hk0 hrd))).elim
    · rcases additional_prime_of_balance hP E hm he hC r hrP hrC (lt_of_le_of_lt hrle hk) with
        rfl | rfl | rfl
      · decide
      · exact (h117 hrd).elim
      · exact (h131 hrd).elim
  have squarefree : ∀ r ∈ ({241, 1783, 1933, 58321} : Finset ℕ), ¬ r * r ∣ k := by
    intro r hr hd
    have cases : r = 241 ∨ r = 1783 ∨ r = 1933 ∨ r = 58321 := by simpa using hr
    rcases cases with rfl | rfl | rfl | rfl <;>
      exact F6 _ (by norm_num) (by decide) (by decide) p hp (into_successor hd)
  have hk' : k - 1 + 1 = k := Nat.sub_add_cancel hk0
  obtain ⟨a, ha, b, hb, c, hc, hshape⟩ := shape_of_supported_successor (p := k - 1)
    (lt_of_le_of_lt (Nat.sub_le k 1) hk) (by simpa only [hk'] using support)
    (by simpa only [hk'] using squarefree)
  exact ⟨a, ha, b, hb, c, hc, by simpa only [hk'] using hshape⟩

private theorem source_cases {m e p s : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hs : s = 1783 ∨ s = 1933) (hp : p ∈ P) (hsrc : s ∣ p + 1) :
    p ∈ candidates s ∨ 2 * s * 228223 - 1 ≤ p := by
  by_cases hlarge : 2 * s * 228223 - 1 ≤ p
  · exact Or.inr hlarge
  left
  have hsPr : s.Prime := by rcases hs with rfl | rfl <;> norm_num
  have hs2 : s ≠ 2 := by rcases hs with rfl | rfl <;> decide
  have hs11 : s ∉ ({11} : Finset ℕ) := by rcases hs with rfl | rfl <;> decide
  have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
    fun r hr hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hr (by decide : (11 : ℕ).Prime)).mp (hr.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, _, F6, _, _⟩ := facts hP hK E
  have hcop : Nat.Coprime 2 s := (Nat.coprime_primes Nat.prime_two hsPr).mpr (Ne.symm hs2)
  have h2 := two_dvd_succ ((hP p hp).1.odd_of_ne_two (hP p hp).2)
  obtain ⟨k, hpk⟩ := hcop.mul_dvd_of_dvd_of_dvd h2 hsrc
  have hk0 : 0 < k := by
    by_contra! hk
    simp [Nat.eq_zero_of_le_zero hk] at hpk
  have hk : k < 228223 := by
    by_contra! hbig
    have hbase := Nat.mul_le_mul_left (2 * s) hbig
    rw [← hpk] at hbase
    have upper := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlarge)
    have hspos := hsPr.pos
    have hpos : 0 < 2 * s * 228223 := by positivity
    exact (Nat.not_le_of_gt (Nat.sub_lt hpos (by decide : 0 < 1))) (hbase.trans upper)
  have hnd : ¬ s ∣ k := by
    rintro ⟨j, hj⟩
    apply F6 s hsPr hs2 hs11 p hp
    rw [hpk, hj]
    exact ⟨2 * j, by ring⟩
  have hpOut : p ∉ core := by
    intro hc
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num at hsrc
  apply candidate_of_checked (hP p hp).1 (cutoff_of_balance hP E hC hp hpOut) hk hnd hpk
  rcases cofactor_cases hP E hm he hC hp hpOut hpk hk0 hk with rfl | rfl | ⟨a, ha, b, hb, c, hc, hshape⟩
  · rcases hs with rfl | rfl <;> decide
  · rcases hs with rfl | rfl <;> decide
  rw [← hshape]
  have row : checkedRow s a = true := by
    rcases hs with rfl | rfl
    · exact checked_rows_1783 a ha
    · exact checked_rows_1933 a ha
  unfold checkedRow at row
  exact List.all_eq_true.mp (List.all_eq_true.mp row b (List.mem_range.mpr (Nat.lt_succ_of_le hb))) c hc

/-- All simple sources of 1783 below 813843217 in the branch with 1783 and 240283. -/
theorem source_1783_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hp : p ∈ P) (hsrc : 1783 ∣ p + 1) :
    p = 228223 ∨ p = 27615103 ∨ p = 37970767 ∨ p = 80334847 ∨ p = 208839223 ∨ p = 607532287 ∨ 813843217 ≤ p := by
  have h := source_cases hP E hm he hC (Or.inl rfl) hp hsrc
  simpa [candidates, candidates1783, or_assoc] using h

/-- All simple sources of 1933 below 882310117 in the branch with 1783 and 240283. -/
theorem source_1933_of_balance {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hp : p ∈ P) (hsrc : 1933 ∣ p + 1) :
    p = 3726823 ∨ p = 29938303 ∨ p = 87093247 ∨ p = 348372991 ∨ p = 452812981 ∨ 882310117 ≤ p := by
  have h := source_cases hP E hm he hC (Or.inr rfl) hp hsrc
  simpa [candidates, candidates1933, or_assoc] using h

/-- If 58321 is present, it uses the simple source of 241 and rules out the least
candidate for the simple source of 1933. -/
theorem source_1933_ge_with_58321 {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (h58321 : 58321 ∈ P) (hp : p ∈ P) (hsrc : 1933 ∣ p + 1) :
    29938303 ≤ p := by
  rcases source_1933_of_balance hP E hm he hC hp hsrc with rfl | rfl | rfl | rfl | rfl | hb
  · have hK : ∀ r : ℕ, r.Prime → r ∣ 11 ^ e → r ∈ ({11} : Finset ℕ) :=
      fun r hr hd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hr (by decide : (11 : ℕ).Prime)).mp (hr.dvd_of_dvd_pow hd))
    have eq := (facts hP hK E).2.2.1 241 (by norm_num) (by decide) (by decide)
      3726823 hp 58321 h58321 (by decide) (by decide)
    exact ((by decide : (3726823 : ℕ) ≠ 58321) eq).elim
  · exact le_rfl
  · decide
  · decide
  · decide
  · exact (by decide : 29938303 ≤ 882310117).trans hb

/-- A single simple prime supplying both 1783 and 1933 lies above both shortlists. -/
theorem shared_source_ge {m e p : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hp : p ∈ P) (h1783 : 1783 ∣ p + 1) (h1933 : 1933 ∣ p + 1) :
    882310117 ≤ p := by
  rcases source_1933_of_balance hP E hm he hC hp h1933 with rfl | rfl | rfl | rfl | rfl | hb
  all_goals first | exact hb | norm_num at h1783

end OMA.Erdos1052Z11Sources1783And1933At240283
