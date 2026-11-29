import Erdos1052H2Z23Source138657247

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (doubleCore)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.Erdos1052Z83 (lower_prod_cutoff)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (lower_kill)

/-- The compulsory simple primes when 198531583 and the preceding core occur. -/
def core198 : Finset ℕ :=
  insert 198531583 (insert 138657247 (insert 16777183 (insert 6229471 (insert 1685503 extendedCore))))

theorem core198_subset {P : Finset ℕ} (hC : extendedCore ⊆ P)
    (h168 : 1685503 ∈ P) (h622 : 6229471 ∈ P) (h16 : 16777183 ∈ P)
    (h138 : 138657247 ∈ P) (h198 : 198531583 ∈ P) : core198 ⊆ P :=
  Finset.insert_subset h198 (Finset.insert_subset h138 (Finset.insert_subset h16
    (Finset.insert_subset h622 (Finset.insert_subset h168 hC))))

private theorem prime_support {e : ℕ} : ∀ q : ℕ, q.Prime → q ∣ 23 ^ e → q ∈ ({23} : Finset ℕ) :=
  fun q hq hd => Finset.mem_singleton.mpr
    ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hd))

/-- Every simple prime outside this enlarged core is at least 794510191. -/
theorem extra_prime_ge_794510191_of_198531583 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hC : core198 ⊆ P) {p : ℕ} (hp : p ∈ P) (hout : p ∉ core198) :
    794510191 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (794510190 : ℚ)) * ∏ p ∈ core198, (1 + 1 / (p : ℚ)) := by
    norm_num [core198, extendedCore, core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt (lower_prod_cutoff hP (by norm_num) E hC hcut p hp hout)

/-- Adding 797372287 raises the lower bound for all further simple primes. -/
theorem extra_prime_ge_221348370248_of_797372287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hC : core198 ⊆ P) (h797 : 797372287 ∈ P)
    {p : ℕ} (hp : p ∈ P) (hout : p ∉ insert 797372287 core198) : 221348370248 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (221348370247 : ℚ)) *
      ∏ p ∈ insert 797372287 core198, (1 + 1 / (p : ℚ)) := by
    norm_num [core198, extendedCore, core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  exact Nat.succ_le_of_lt
    (lower_prod_cutoff hP (by norm_num) E (Finset.insert_subset h797 hC) hcut p hp hout)

/-- Two distinct simple primes outside the core cannot both be below 1589020382. -/
theorem extra_prime_unique_below_1589020382 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hC : core198 ⊆ P) {p q : ℕ} (hp : p ∈ P) (hq : q ∈ P)
    (hpc : p ∉ core198) (hqc : q ∉ core198)
    (hpb : p < 1589020382) (hqb : q < 1589020382) : p = q := by
  by_contra hne
  let ratio (r : ℕ) : ℚ := 1 + 1 / (r : ℚ)
  have hratio (r : ℕ) (hr : r ∈ P) (hb : r < 1589020382) :
      ratio 1589020381 ≤ ratio r := by
    have hr0 : (0 : ℚ) < r := by exact_mod_cast (hP r hr).1.pos
    have hrb : (r : ℚ) ≤ 1589020381 := by exact_mod_cast (Nat.le_of_lt_succ hb)
    dsimp [ratio]
    linarith [one_div_le_one_div_of_le hr0 hrb]
  have hcut : (2 : ℚ) ≤ ratio 1589020381 * ratio 1589020381 * ∏ r ∈ core198, ratio r := by
    norm_num [ratio, core198, extendedCore, core, doubleCore, largeCasePrimes, Finset.prod_insert, Finset.prod_singleton]
  have hC0 : 0 ≤ ∏ r ∈ core198, ratio r :=
    Finset.prod_nonneg fun r _ => by dsimp [ratio]; positivity
  have hpq0 : 0 ≤ ratio p := by dsimp [ratio]; positivity
  have hL0 : 0 ≤ ratio 1589020381 := by norm_num [ratio]
  have hsub : insert p (insert q core198) ⊆ P := Finset.insert_subset hp (Finset.insert_subset hq hC)
  apply lower_kill hP (by norm_num : Nat.Prime 23) E hsub
  change (2 : ℚ) ≤ ∏ r ∈ insert p (insert q core198), ratio r
  have hnot : p ∉ insert q core198 := by simp [hne, hpc]
  rw [Finset.prod_insert hnot, Finset.prod_insert hqc, ← mul_assoc]
  exact hcut.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hratio p hp hpb) (hratio q hq hqb) hL0 hpq0) hC0)

/-- The new core already gives 733 its unique simple supplier. -/
theorem supplier_733_eq_198531583 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (h198 : 198531583 ∈ P) {p : ℕ} (hp : p ∈ P) (hd : 733 ∣ p + 1) :
    p = 198531583 := by
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP prime_support E
  exact F3 733 (by norm_num) (by decide) (by decide) p hp 198531583 h198 hd (by decide)

/-- With 797372287 present, the small candidates for the supplier of 138657247 are excluded. -/
theorem supplier_138657247_ge_586797469303_of_797372287 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 2 ∣ e) (hC : extendedCore ⊆ P)
    (h168 : 1685503 ∈ P) (h622 : 6229471 ∈ P) (h16 : 16777183 ∈ P)
    (h138 : 138657247 ∈ P) (h198 : 198531583 ∈ P) (h797 : 797372287 ∈ P) :
    ∃! p, p ∈ P ∧ 138657247 ∣ p + 1 ∧ 586797469303 ≤ p := by
  obtain ⟨p, ⟨hp, hd, hcases⟩, huniq⟩ :=
    unique_supplier_of_138657247 hP E hm he hC h168 h622 h16 h138
  have hnot : p ∉ insert 797372287 core198 := fun h =>
    ((by decide : ∀ r ∈ insert 797372287 core198, ¬ 138657247 ∣ r + 1) p h) hd
  have hlo := extra_prime_ge_221348370248_of_797372287 hP E
    (core198_subset hC h168 h622 h16 h138 h198) h797 hp hnot
  have hfar : 586797469303 ≤ p := by
    rcases hcases with h | h
    · exact (show ∀ r ∈ ({277314493, 4437031903, 204103467583, 586797469303, 18174082678783,
          26992683587983, 149607841739071, 150220152141823, 600667631035903,
          832600162721791, 4946409267498067, 4964893387781143, 9574901871300607,
          9610682096574463, 19866615120756223} : Finset ℕ),
          221348370248 ≤ r → 586797469303 ≤ r from by decide) p h hlo
    · exact (by decide : 586797469303 ≤ 38451664291238017).trans h
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP prime_support E
  exact ⟨p, ⟨hp, hd, hfar⟩, fun q hq =>
    F3 138657247 (hP _ h138).1 (by decide) (by decide) q hq.1 p hp hq.2.1 hd⟩

end OMA.Erdos1052Z23With16927And524287
