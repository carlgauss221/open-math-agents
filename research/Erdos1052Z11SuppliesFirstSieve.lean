import Erdos1052Z11Core45FarSieveTable
import Erdos1052PrimeIndexCertificates
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SuppliesFirstSieve

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11Core45FarSieveTable (farCandidates)
open private farWitness from Erdos1052Z11Core45FarSieveTable
open private prime_of_lucas_list from Erdos1052PrimeIndexCertificates

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

/-- The surviving `(p,q)` pair common to both partner cases. -/
def pairCandidates (_b : ℕ) : Finset (ℕ × ℕ) := {(574669824898593973831, 1149339649797187947661)}

private def extraWitness : ℕ → ℕ
  | 162036931420925090461 => 8059
  | 208970824459989615493 => 3631
  | 235690082176551878653 => 12757
  | 445601561615043395581 => 157
  | 471378809319397033783 => 5316203
  | 498650040956525370103 => 331
  | 561945614508070336183 => 3480221
  | 891203123229633271543 => 286289
  | 1623308832637498491223 => 367
  | 1782406246285460454913 => 137
  | 1782406246460173582327 => 223
  | 1870789334853027364861 => 5533763
  | 2515379263192466194423 => 70451
  | 2592583451256683685811 => 84676219
  | 2721148122155451919873 => 349
  | 2742575225260889535571 => 20219
  | 3564812491260351990163 => 1066333
  | 3989200729730021588983 => 959374681
  | 5185181807884141330387 => 179
  | _ => 1

private def witness (q : ℕ) : ℕ :=
  let d := farWitness q
  if d = 1 then extraWitness q else d

private def cell (b p q : ℕ) : Bool :=
  if p < q ∧ q < 6700000000000000000000 ∧ (p,q) ∉ pairCandidates b then
    let d := witness q
    decide (2 ≤ d ∧ d < q ∧ d ∣ q)
  else true

private def row (b p a j : ℕ) : Bool :=
  if 0 < a then cell b p (2 ^ a * 11 ^ j * p - 1) else true

private theorem checked : ∀ b ∈ partners, ∀ p ∈ farCandidates b, ∀ (a : Fin 7) (j : Fin 2),
    row b p a j = true := by
  decide +kernel

/-- Any prime in the tested successor window with the prescribed shape is in the pair table. -/
theorem pair_cases {b p q a j : ℕ} (hb : b ∈ partners) (hp : p ∈ farCandidates b)
    (hq : q.Prime) (haLo : 1 ≤ a) (haHi : a ≤ 6) (hj : j ≤ 1)
    (hEq : q + 1 = 2 ^ a * 11 ^ j * p) (hpq : p < q) (hHi : q < 6700000000000000000000) :
    (p,q) ∈ pairCandidates b := by
  have hrow := checked b hb p hp ⟨a, by omega⟩ ⟨j, by omega⟩
  change row b p a j = true at hrow
  simp only [row, if_pos (show 0 < a by omega)] at hrow
  rw [← hEq, Nat.add_sub_cancel] at hrow
  by_contra hOutside
  have hCond : p < q ∧ q < 6700000000000000000000 ∧ (p,q) ∉ pairCandidates b := ⟨hpq, hHi, hOutside⟩
  have hDiv : 2 ≤ witness q ∧ witness q < q ∧ witness q ∣ q :=
    of_decide_eq_true (by simpa only [cell, if_pos hCond] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hDiv.2.2 hDiv.1 hDiv.2.1 hq

private theorem prime1809579397 : (1809579397 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 32) (by decide +kernel)
    [2, 2, 3, 61, 103, 24001] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | norm_num

private theorem prime2214925181929 : (2214925181929 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 7) (fuel := 43) (by decide +kernel)
    [2, 2, 2, 3, 3, 17, 1809579397] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime1809579397 | norm_num

private theorem prime150831975039001043 : (150831975039001043 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 59) (by decide +kernel)
    [2, 79, 431, 2214925181929] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  all_goals first | exact prime2214925181929 | norm_num

private theorem prime1149339649797187947661 : (1149339649797187947661 : ℕ).Prime := by
  apply prime_of_lucas_list (a := 2) (fuel := 71) (by decide +kernel)
    [2, 2, 3, 5, 127, 150831975039001043] (by decide +kernel) _ (by decide +kernel) (by decide +kernel)
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact prime150831975039001043 | norm_num

/-- The second component of the listed pair is prime. -/
theorem q_prime_of_mem_pairCandidates {b p q : ℕ} (h : (p,q) ∈ pairCandidates b) : q.Prime := by
  have hEq : q = 1149339649797187947661 := congrArg Prod.snd (Finset.mem_singleton.mp h)
  rw [hEq]
  exact prime1149339649797187947661

end OMA.Erdos1052Z11SuppliesFirstSieve
