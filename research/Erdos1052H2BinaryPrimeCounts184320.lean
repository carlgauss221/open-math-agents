import Erdos1052H2BinarySources184320
import Mathlib.Data.Nat.Squarefree
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052H2BinaryPrimeCounts184320

open OMA.Erdos1052H2Index91929Exclusion (valuation_choices_below_184320_of_three_dvd)
open OMA.Erdos1052H2BinaryCutoff122880 (binary_supplier_congruences_at_prime_index)
open OMA.Erdos1052H2BinaryCutoff184320
  (binary_prime_cutoff_at_new_index binary_prime_cutoff_of_three_dvd_lt_184320)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open private large_binary_prime_is_simple from Erdos1052H2BinarySources172032

/-- The four Aurifeuilian factors of the binary term at an odd prime index,
after removing their factors of five and thirteen. -/
private def binaryParts (p : ℕ) : List ℕ :=
  let a := (2 : ℕ) ^ ((p - 1) / 2)
  [2 * a * (a + 1) + 1, 2 * a * (a - 1) + 1,
    4 * a ^ 4 + 4 * a ^ 3 + 2 * a ^ 2 + 2 * a + 1,
    4 * a ^ 3 * (a - 1) + 2 * a * (a - 1) + 1].map (fun b => b / b.gcd 65)

private def primeCountFromResidues (b : ℕ) : ℕ :=
  if b % 5 = 4 ∨ b % 7 = 6 ∨ b % 13 = 12 then 2 else 1

/-- The lower bound from the four factors, including the extra prime
required whenever a factor itself lies in a forbidden residue class. -/
def binaryPrimeCount (p : ℕ) : ℕ :=
  if p = 17827 ∨ p = 20051 then 7
  else if p = 12979 ∨ p = 20563 ∨ p = 29179 then 6
  else if p = 21617 then 5
  else 4

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
private theorem verified_parts {p : ℕ}
    (hp : p = 12979 ∨ p = 13873 ∨ p = 17827 ∨ p = 20051 ∨ p = 20563 ∨
      p = 21617 ∨ p = 25097 ∨ p = 26041 ∨ p = 29179) :
    65 * (binaryParts p).prod = 2 ^ (6 * p) + 1 ∧
      (binaryParts p).all (fun a => decide (1 < a)) = true ∧
      ((binaryParts p).map primeCountFromResidues).sum = binaryPrimeCount p := by
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem card_of_primeFactors_list_prod (xs : List ℕ) (hsf : Squarefree xs.prod) :
    xs.prod.primeFactors.card = (xs.map fun a => a.primeFactors.card).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.prod_cons] at hsf
      obtain ⟨hcop, ha, hxs⟩ := Nat.squarefree_mul_iff.mp hsf
      rw [List.prod_cons, Nat.primeFactors_mul ha.ne_zero hxs.ne_zero,
        Finset.card_union_of_disjoint hcop.disjoint_primeFactors, ih hxs]
      rfl

private theorem count_of_one_part {a : ℕ} (ha : 1 < a) (hsf : Squarefree a)
    (hAllowed : a.Prime → a % 5 ≠ 4 ∧ a % 7 ≠ 6 ∧ a % 13 ≠ 12) :
    primeCountFromResidues a ≤ a.primeFactors.card := by
  have hCard : 0 < a.primeFactors.card := by
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩
  unfold primeCountFromResidues
  split
  next hBad =>
    by_contra! h
    have hOne : a.primeFactors.card = 1 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hOne
    have hpMem : p ∈ a.primeFactors := by rw [hp]; exact Finset.mem_singleton_self p
    have hFactor := Nat.prod_primeFactors_of_squarefree hsf
    rw [hp, Finset.prod_singleton] at hFactor
    have haPrime : a.Prime := hFactor ▸ (Nat.mem_primeFactors.mp hpMem).1
    exact hBad.elim (hAllowed haPrime).1 (fun h => h.elim (hAllowed haPrime).2.1
      (hAllowed haPrime).2.2)
  next => omega

private theorem count_from_parts (xs : List ℕ) (hsf : Squarefree xs.prod)
    (hLarge : ∀ a ∈ xs, 1 < a)
    (hAllowed : ∀ a ∈ xs, a.Prime → a % 5 ≠ 4 ∧ a % 7 ≠ 6 ∧ a % 13 ≠ 12) :
    (xs.map primeCountFromResidues).sum ≤ xs.prod.primeFactors.card := by
  rw [card_of_primeFactors_list_prod xs hsf]
  induction xs with
  | nil => simp
  | cons a xs ih =>
      simp only [List.prod_cons] at hsf
      have ⟨_, ha, hx⟩ := Nat.squarefree_mul_iff.mp hsf
      have head := count_of_one_part (hLarge a List.mem_cons_self) ha
        (hAllowed a List.mem_cons_self)
      have tail := ih hx
        (fun b hb => hLarge b (List.mem_cons_of_mem _ hb))
        (fun b hb => hAllowed b (List.mem_cons_of_mem _ hb))
      simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add head tail

set_option maxHeartbeats 1000000 in
/-- The binary term forces at least four large simple prime divisors,
with the stronger index-specific counts given by `binaryPrimeCount`. -/
theorem many_large_binary_simple_divisors {n z : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hZ : z = 23 ∨ z = 41 ∨ z = 53)
    (hS : ∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z)
    (h4 : padicValNat 2 n % 4 = 2) (hm : 6 < padicValNat 2 n)
    (h3 : 3 ∣ padicValNat 2 n) (hlt : padicValNat 2 n < 184320) :
    let p := padicValNat 2 n / 6
    ∃ Q : Finset ℕ, binaryPrimeCount p ≤ Q.card ∧
      ∀ q ∈ Q, q.Prime ∧ q ∣ 2 ^ padicValNat 2 n + 1 ∧ q ∣ n ∧
        n.factorization q = 1 ∧ 10207256677 ≤ q ∧
        (p = 29179 → 11473999813 ≤ q) := by
  dsimp only
  let p := padicValNat 2 n / 6
  have hmIndex : padicValNat 2 n = 6 * p := by dsimp [p]; omega
  have hChoices := valuation_choices_below_184320_of_three_dvd h hZ hS h4 hm h3 hlt
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hChoices
  have hpCases : p = 12979 ∨ p = 13873 ∨ p = 17827 ∨ p = 20051 ∨ p = 20563 ∨
      p = 21617 ∨ p = 25097 ∨ p = 26041 ∨ p = 29179 := by dsimp [p]; omega
  have hpMin : 14 ≤ p := by dsimp [p]; omega
  have hp : p.Prime := by
    rcases hpCases with he | he | he | he | he | he | he | he | he <;> rw [he] <;> norm_num
  let xs := binaryParts p
  have ⟨hEq, hLarge, hCount⟩ := verified_parts hpCases
  rw [← hmIndex] at hEq
  have hD : xs.prod ∣ 2 ^ padicValNat 2 n + 1 := by rw [← hEq]; exact dvd_mul_left _ _
  have cutoff {q : ℕ} (hq : q.Prime) (hd : q ∣ 2 ^ padicValNat 2 n + 1) :=
    binary_prime_cutoff_of_three_dvd_lt_184320 h hZ hS h4 hm h3 hlt hq hd
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have ⟨hz, hz2, _⟩ := (hS z).mpr rfl
  have hzp := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzp hz2 hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, _, _, F5, _, _, _⟩ := facts hP hK E
  have hSf : Squarefree (2 ^ padicValNat 2 n + 1) := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro q hq hqSq
    have hd := (dvd_mul_right q q).trans hqSq
    have hb := cutoff hq hd
    have hq2 : q ≠ 2 := by omega
    have hqz : q ≠ z := by rcases hZ with rfl | rfl | rfl <;> omega
    exact F5 q hq hq2 (by simpa only [Finset.mem_singleton] using hqz) hqSq
  have hSfParts : Squarefree (65 * xs.prod) := hEq.symm ▸ hSf
  have ⟨hcop, _, hXs⟩ := Nat.squarefree_mul_iff.mp hSfParts
  have no_small {q : ℕ} (hq : q.Prime) (hd : q ∣ xs.prod) (hd65 : q ∣ 65) : False := by
    have hn := Nat.dvd_gcd hd65 hd
    rw [show (65 : ℕ).gcd xs.prod = 1 from hcop] at hn
    exact hq.not_dvd_one hn
  have excludes {q : ℕ} (hq : q.Prime) (hd : q ∣ xs.prod) : q ≠ 5 ∧ q ≠ 13 := by
    constructor
    · rintro rfl
      exact no_small hq hd (by decide)
    · rintro rfl
      exact no_small hq hd (by decide)
  have allowed (a : ℕ) (ha : a ∈ xs) (hPrime : a.Prime) :
      a % 5 ≠ 4 ∧ a % 7 ≠ 6 ∧ a % 13 ≠ 12 := by
    have hd := List.dvd_prod ha
    obtain ⟨h5, h13⟩ := excludes hPrime hd
    rcases binary_supplier_congruences_at_prime_index
        h hZ hS h4 hp hpMin hmIndex hPrime (hd.trans hD) with he | he | he
    · exact (h5 he).elim
    · exact (h13 he).elim
    · exact he.2
  have hC := count_from_parts xs hXs
    (fun a ha => of_decide_eq_true ((List.all_eq_true.mp hLarge) a ha)) allowed
  refine ⟨xs.prod.primeFactors, hCount ▸ hC, ?_⟩
  intro q hqM
  obtain ⟨hq, hd, _⟩ := Nat.mem_primeFactors.mp hqM
  obtain ⟨h5, h13⟩ := excludes hq hd
  have hqD := hd.trans hD
  have hCut : 10207256677 ≤ q := ((cutoff hq hqD).resolve_left h5).resolve_left h13
  obtain ⟨hqn, hq1⟩ := large_binary_prime_is_simple h hZ hS hq hqD hCut
  refine ⟨hq, hqD, hqn, hq1, hCut, ?_⟩
  intro hpEq
  have hNew := binary_prime_cutoff_at_new_index h hZ hS h4 (Or.inl hpEq) hmIndex hq hqD
  simpa only [hpEq, show 12 * (29179 : ℕ) * 32769 + 1 = 11473999813 by decide] using
    ((hNew.resolve_left h5).resolve_left h13)

end OMA.Erdos1052H2BinaryPrimeCounts184320
