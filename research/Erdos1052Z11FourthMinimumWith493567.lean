import Erdos1052Z11Require1048447With493567
import Erdos1052Z11SecondWith493567
import Erdos1052Z11LargeSource1933Without1783
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11FourthMinimumWith493567

open scoped BigOperators
open OMA.Erdos1052Z11CutoffWith9811 (core)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one two_mul_le two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)
open private sixty_one_dvd_eleven_pow_add_one from Erdos1052Z11Branch223Support

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

private def witness : ℕ → ℕ
  | 681471 => 3
  | 720895 => 5
  | 937023 => 3
  | 991231 => 23
  | _ => 0

private def row (a b : ℕ) : Bool :=
  let p := 2 ^ a * 11 ^ b - 1
  if 676147 ≤ p ∧ p < 1048447 then
    let d := witness p
    decide (1 < d ∧ d < p ∧ d ∣ p)
  else true

private theorem checked (a : Fin 20) : (List.range 6).all (row a) = true := by
  fin_cases a <;> decide +kernel

private theorem not_prime_of_pure_successor {p : ℕ} (hlo : 676147 ≤ p) (hhi : p < 1048447)
    (hsupport : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p + 1 → q = 11) : ¬ p.Prime := by
  obtain ⟨a, b, heq⟩ := two_pow_mul_pow_of_odd_primes_eq (Nat.succ_ne_zero p) hsupport
  change p + 1 = 2 ^ a * 11 ^ b at heq
  have hupper : p + 1 ≤ 1048447 := Nat.succ_le_of_lt hhi
  have ha : a < 20 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hmul := Nat.le_mul_of_pos_right (2 ^ a) (by positivity : 0 < (11 : ℕ) ^ b)
    have hlarge : 1048576 ≤ p + 1 := heq.symm ▸ hpow.trans hmul
    exact (by decide : ¬ 1048576 ≤ 1048447) (hlarge.trans hupper)
  have hb : b < 6 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (11 : ℕ)) h
    have hmul := Nat.le_mul_of_pos_left (11 ^ b) (by positivity : 0 < (2 : ℕ) ^ a)
    have hlarge : 1771561 ≤ p + 1 := heq.symm ▸ hpow.trans hmul
    exact (by decide : ¬ 1771561 ≤ 1048447) (hlarge.trans hupper)
  have hrow := List.all_eq_true.mp (checked ⟨a, ha⟩) b (List.mem_range.mpr hb)
  have eq : 2 ^ a * 11 ^ b - 1 = p := by rw [← heq, Nat.add_sub_cancel]
  have hd : 1 < witness p ∧ witness p < p ∧ witness p ∣ p :=
    of_decide_eq_true (by simpa only [row, eq, if_pos (And.intro hlo hhi)] using hrow)
  exact Nat.not_prime_of_dvd_of_lt hd.2.2 hd.1 hd.2.1

/-- There is no fourth additional simple prime below 1048447 in the
branch whose first additional simple primes are 493567, 524287, and 676147. -/
theorem fourth_ge1048447 {P : Finset ℕ} {m e p : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : e % 4 = 2) (hC : core ⊆ P)
    (hsource1933 : ∀ q ∈ P, 1933 ∣ q + 1 → 3726823 ≤ q)
    (h493567 : 493567 ∈ P) (h676147 : 676147 ∈ P)
    (hcut : ∀ q ∈ P, q ∉ core → 493567 ≤ q)
    (hp : p ∈ P) (hout : p ∉ core) (hne493567 : p ≠ 493567)
    (hne524287 : p ≠ 524287) (hne676147 : p ≠ 676147) :
    1048447 ≤ p := by
  by_contra! hbound
  have hple := hcut p hp hout
  have hlo : 676147 ≤ p := by
    by_contra! hsmall
    rcases OMA.Erdos1052Z11SecondWith493567.additional_below_987133
      hP E hm he hC hsource1933 h493567 hp hout hne493567 hcut
      (hsmall.trans (by decide : 676147 < 987133)) with h | h
    · exact hne524287 h
    · exact hne676147 h
  have hz : Nat.Prime 11 := by decide
  have hK : ∀ q : ℕ, q.Prime → q ∣ 11 ^ e → q ∈ ({11} : Finset ℕ) :=
    fun _ hq hqd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hqd))
  obtain ⟨F1, _, F3, _, _, _, _, F8⟩ := facts hP hK E
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz (by decide) E hm
  have h61d := sixty_one_dvd_eleven_pow_add_one he
  obtain ⟨u, hu, _⟩ := OMA.Erdos1052Z11Source493567With9811.source_493567 hP E hm he hC h493567
  have avoids {q r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11)
      (hr : r ∈ P) (hrne : p ≠ r) (hdr : q ∣ r + 1) (hqd : q ∣ p + 1) : False :=
    hrne (F3 q hq hq2 (by simpa using hq11) p hp r hr hqd hdr)
  have allowed (q : ℕ) (hqp : q.Prime) (hq2 : q ≠ 2) (hq11 : q ≠ 11) (hqd : q ∣ p + 1) :
      q = 5323 ∨ q = 8191 ∨ q = 9811 := by
    have hqP := F1 q hqp hq2 (by simpa using hq11) p hp hqd
    have hqle := two_mul_le hqp hq2 (hP p hp).1 (hP p hp).2 hqd
    have hqsmall : q < 524287 := by omega
    have hqC : q ∈ core := by
      by_contra hno
      by_cases heq : q = 493567
      · subst q
        have hpEq := F3 493567 hqp hq2 (by decide) p hp u hu.1 hqd hu.2.1
        have hbig : 125366017 ≤ p := hpEq.symm ▸ hu.2.2
        exact (by decide : ¬ 125366017 < 1048447) (hbig.trans_lt hbound)
      · rcases OMA.Erdos1052Z11SecondWith493567.additional_below_987133
            hP E hm he hC hsource1933 h493567 hqP hno heq hcut
            (hqsmall.trans (by decide : 524287 < 987133)) with h | h
        · exact (Nat.ne_of_lt hqsmall) h
        · exact (by decide : ¬ (676147 : ℕ) < 524287) (h ▸ hqsmall)
    simp only [core, Finset.mem_insert, Finset.mem_singleton] at hqC
    rcases hqC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    · exact (hout (h3 p hp hqd ▸ (by decide : 5 ∈ core))).elim
    · exact (h5 p hp hqd).elim
    · exact (avoids hqp hq2 hq11 (hC (by decide : 223 ∈ core))
        (fun e => hout (e ▸ (by decide : 223 ∈ core))) (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 (hC (by decide : 61 ∈ core))
        (fun e => hout (e ▸ (by decide : 61 ∈ core))) (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 (hC (by decide : 5503 ∈ core))
        (fun e => hout (e ▸ (by decide : 5503 ∈ core))) (by decide) hqd).elim
    · exact (F8 61 hqp hq2 (by decide) h61d p hp hqd).elim
    · exact (avoids hqp hq2 hq11 h676147 hne676147 (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 (hC (by decide : 9811 ∈ core))
        (fun e => hout (e ▸ (by decide : 9811 ∈ core))) (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 h493567 hne493567 (by decide) hqd).elim
    · exact (avoids hqp hq2 hq11 (hC (by decide : 1933 ∈ core))
        (fun e => hout (e ▸ (by decide : 1933 ∈ core))) (by decide) hqd).elim
    · exact ((by decide : ¬ 3726823 < 1048447)
        ((hsource1933 p hp hqd).trans_lt hbound)).elim
    · exact Or.inl rfl
    · rcases OMA.Erdos1052Z11Sources5503After223.source5503_cases_of_balance
        hP hm he (hC (by decide : 223 ∈ core)) (hC (by decide : 5503 ∈ core)) E hp hqd
        with eq | eq | hlarge
      · exact ((by decide : ¬ (1397761 : ℕ) < 1048447) (eq ▸ hbound)).elim
      · exact ((by decide : ¬ (2454337 : ℕ) < 1048447) (eq ▸ hbound)).elim
      · exact ((by decide : ¬ 3874111 < 1048447) (hlarge.trans_lt hbound)).elim
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  have no5323 : ¬ 5323 ∣ p + 1 := by
    intro hd
    rcases OMA.Erdos1052Z11AssignedSource5323.source_cases (hP p hp).1 (hP p hp).2 hd
        (fun q hq hq2 hq11 hqd => by
          rcases allowed q hq hq2 hq11 hqd with rfl | rfl | rfl <;> decide)
        with h | h
    · exact (by decide : ¬ 493567 ≤ 234211) (h ▸ hple)
    · exact (by decide : ¬ 3747391 < 1048447) (h.trans_lt hbound)
  have no8191 : ¬ 8191 ∣ p + 1 := by
    intro hd
    have h := OMA.Erdos1052Z11Exclude676147With9811.assigned_source8191_ge
      (hP p hp).1 (hP p hp).2 hple hd (fun q hq hq2 hq11 hqd => by
        rcases allowed q hq hq2 hq11 hqd with rfl | rfl | rfl
        · exact (no5323 hqd).elim
        · decide
        · decide)
    exact (Nat.not_le_of_lt hbound) h
  have no9811 : ¬ 9811 ∣ p + 1 := by
    intro hd
    have h := OMA.Erdos1052Z11SourcesWith9811.assigned_source9811_ge hP E hC hp hd
      (fun q hq hq2 hq11 hqd => by
        rcases allowed q hq hq2 hq11 hqd with rfl | rfl | rfl
        · exact (no5323 hqd).elim
        · exact (no8191 hqd).elim
        · decide)
    exact (by decide : ¬ 2374261 < 1048447) (h.trans_lt hbound)
  refine not_prime_of_pure_successor hlo hbound ?_ (hP p hp).1
  intro q hq hq2 hqd
  by_contra hq11
  rcases allowed q hq hq2 hq11 hqd with rfl | rfl | rfl
  · exact no5323 hqd
  · exact no8191 hqd
  · exact no9811 hqd

/-- With 1783 absent, 9811 present, and 493567 the first additional
prime, the fourth additional simple prime is exactly 1048447. -/
theorem fourth_minimum {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (he : 6 ≤ n.factorization 11) (he4 : n.factorization 11 % 4 = 2)
    (hm : 14 ≤ padicValNat 2 n) (hm4 : padicValNat 2 n % 4 = 2)
    (hm28 : padicValNat 2 n % 28 ≠ 14) (h13 : ¬ 13 ∣ n)
    (h127 : 127 ∣ n) (h223 : 223 ∣ n) (h241 : 241 ∣ n) (h1933 : 1933 ∣ n)
    (h1783 : ¬ 1783 ∣ n) (h9811 : 9811 ∣ n) (h493567 : 493567 ∣ n) (hprime493567 : (493567 : ℕ).Prime)
    (hcut : ∀ p, p.Prime → p ∣ n → p ≠ 2 → p ≠ 11 → p ∉ core → 493567 ≤ p) :
    1048447 ∣ n ∧
      ∀ p, p.Prime → p ∣ n → p ≠ 2 → p ≠ 11 → p ∉ core → p ≠ 493567 → p ≠ 524287 → p ≠ 676147 → 1048447 ≤ p := by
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
  have hcutP (p : ℕ) (hp : p ∈ P) (hout : p ∉ core) : 493567 ≤ p :=
    hcut p (hP p hp).1 (hpd hp) (hP p hp).2 (by simpa using (Finset.mem_filter.mp hp).2) hout
  have hno166237 := OMA.Erdos1052Z11Close166237.no166237_without1783
    h hS he he4 hm hm4 hm28 h13 h223 h1933 h1783
  have hno862117 := OMA.Erdos1052Z11Exclude862117.excludes_862117
    h hS he he4 hm hm4 hm28 h13 h127 h223 h1933
  have h493567P := memP hprime493567 (by decide) (by decide) h493567
  have h11P : 11 ∉ P := by
    intro hp
    exact (Finset.mem_filter.mp hp).2 (by decide)
  have h676147P := OMA.Erdos1052Z11Require676147With493567.required_of_balance
    hP he hm4 hm28 he4 (fun hp => h13 (hpd hp))
    (fun hp => h1783 (hpd hp)) h223P h1933P (fun hp => hno166237 (hpd hp))
    (fun hp => hno862117 (hpd hp)) h5503P hC h493567P h11P hcutP E
  have h1048447P := OMA.Erdos1052Z11Require1048447With493567.required_of_balance
    hP he hm4 hm28 he4 (fun hp => h13 (hpd hp)) (fun hp => h1783 (hpd hp)) h223P h1933P
    (fun hp => hno166237 (hpd hp)) (fun hp => hno862117 (hpd hp)) h5503P hC h493567P h11P hcutP E
  refine ⟨hpd h1048447P, ?_⟩
  intro p hp hpd' hp2 hp11 hout hne493567 hne524287 hne676147
  exact fourth_ge1048447 hP E hm4 he4 hC hsource1933 h493567P h676147P hcutP
    (memP hp hp2 hp11 hpd') hout hne493567 hne524287 hne676147

end OMA.Erdos1052Z11FourthMinimumWith493567
