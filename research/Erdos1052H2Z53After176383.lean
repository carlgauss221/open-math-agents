import Erdos1052H2Z53Source1438207
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z53With421.Branch6781

open scoped BigOperators
open OMA.Erdos1052Z53With421
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5 far_step)

open private ratio weight weightThird weightWithout131071 weightWithout216991
  weightWithout524287With53887 weightWithout433981With53887 weightWith433981NoSmall
  weightWith430783No176383 weight_with_430783_no_176383_bounds b127With430783Remote b430783Remote
  b352741Remote b524287NoSmall b13567 b131071Near53887
  b4194271Near53887
  b3471847Remote leafExceptions leafTailSharp close_53887_weight_balance
  from Erdos1052H2Z53With6781
open private core_with_430783_subset from Erdos1052H2Z53CutoffWith430783

private def b176383Remote : ℚ := (176384 / 176383) * ratio 5779718143
private def b13After176383 : ℚ := (14 / 13) * b176383Remote
private def b7After176383 : ℚ := (8 / 7) * b13After176383

private inductive MissingDivisor
  | p1438207
  | p3471847
  | p4194271

private def MissingDivisor.prime : MissingDivisor → ℕ
  | .p1438207 => 1438207
  | .p3471847 => 3471847
  | .p4194271 => 4194271

private def b53887After176383 : ℚ := (53888 / 53887) * ratio 1210948663
private def b421After176383 : ℚ := (422 / 421) * b53887After176383
private def b211After176383 : ℚ := (212 / 211) * b421After176383

private def b131071After176383 : MissingDivisor → ℚ
  | .p4194271 => (131072 / 131071) * ratio 67108351
  | _ => b131071Near53887

private def b1438207Remote : ℚ := (1438208 / 1438207) * ratio 304899883
private def b433981After176383 (missing : MissingDivisor) : ℚ :=
  (433982 / 433981) * (match missing with | .p3471847 => ratio 222198271 | _ => b3471847Remote)
private def b216991After176383 (missing : MissingDivisor) : ℚ :=
  (216992 / 216991) * b433981After176383 missing
private def b6781After176383 (missing : MissingDivisor) : ℚ :=
  (6782 / 6781) * b216991After176383 missing
private def b3391After176383 (missing : MissingDivisor) : ℚ :=
  (3392 / 3391) * b6781After176383 missing

private def weightAfter176383 (missing : MissingDivisor) (p : ℕ) : ℚ :=
  if p = 7 then b7After176383 else if p = 13 then b13After176383 else
  if p = 176383 then b176383Remote else if p = 1438207 then
    (match missing with | .p1438207 => 1 | _ => b1438207Remote)
  else if p = 211 then b211After176383
  else if p = 421 then b421After176383
  else if p = 53887 then b53887After176383
  else if p = 131071 then b131071After176383 missing
  else if p = 3391 then b3391After176383 missing
  else if p = 6781 then b6781After176383 missing
  else if p = 216991 then b216991After176383 missing
  else if p = 433981 then b433981After176383 missing
  else weightWith430783No176383 p

private theorem weight_after_176383_bounds {p : ℕ} {missing : MissingDivisor}
    (hp : 2 ≤ p) (h31 : p ≠ 31) (h8191 : p ≠ 8191)
    (h1438207 : missing = .p1438207 → p ≠ 1438207) :
    1 + 1 / (p : ℚ) ≤ weightAfter176383 missing p ∧
      weightAfter176383 missing p ≤ ratio p := by
  by_cases h7 : p = 7
  · subst p
    norm_num [weightAfter176383, b7After176383, b13After176383, b176383Remote, ratio]
  by_cases h13 : p = 13
  · subst p
    norm_num [weightAfter176383, b13After176383, b176383Remote, ratio]
  by_cases h176383 : p = 176383
  · subst p
    norm_num [weightAfter176383, b176383Remote, ratio]
  by_cases hm : p = 1438207
  · subst p
    cases missing
    · exact (h1438207 rfl rfl).elim
    all_goals norm_num [weightAfter176383, b1438207Remote, ratio]
  by_cases h211 : p = 211
  · subst p
    norm_num [weightAfter176383, b211After176383, b421After176383, b53887After176383, ratio]
  by_cases h421 : p = 421
  · subst p
    norm_num [weightAfter176383, b421After176383, b53887After176383, ratio]
  by_cases h53887 : p = 53887
  · subst p
    norm_num [weightAfter176383, b53887After176383, ratio]
  by_cases h131071 : p = 131071
  · subst p
    cases missing <;> norm_num [weightAfter176383, b131071After176383,
      b131071Near53887, b4194271Near53887, ratio]
  by_cases h3391 : p = 3391
  · subst p
    cases missing <;> norm_num [weightAfter176383, b3391After176383, b6781After176383,
      b216991After176383, b433981After176383, b3471847Remote, ratio]
  by_cases h6781 : p = 6781
  · subst p
    cases missing <;> norm_num [weightAfter176383, b6781After176383,
      b216991After176383, b433981After176383, b3471847Remote, ratio]
  by_cases h216991 : p = 216991
  · subst p
    cases missing <;> norm_num [weightAfter176383, b216991After176383,
      b433981After176383, b3471847Remote, ratio]
  by_cases h433981 : p = 433981
  · subst p
    cases missing <;> norm_num [weightAfter176383, b433981After176383, b3471847Remote, ratio]
  simpa only [weightAfter176383, if_neg h7, if_neg h13, if_neg h176383, if_neg hm,
    if_neg h211, if_neg h421, if_neg h53887, if_neg h131071,
    if_neg h3391, if_neg h6781, if_neg h216991, if_neg h433981]
    using weight_with_430783_no_176383_bounds hp h31 h8191

private theorem balance_contradiction_after_176383 {m e : ℕ} {P : Finset ℕ} (missing : MissingDivisor)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127P : 127 ∈ P) (h421P : 421 ∈ P) (h3391P : 3391 ∈ P) (h6781P : 6781 ∈ P)
    (h53887P : 53887 ∈ P) (h216991P : 216991 ∈ P) (h433981P : 433981 ∈ P)
    (hm39 : 39 ≤ m) (h430783P : 430783 ∈ P) (hn1048573 : 1048573 ∉ P)
    (h176383P : 176383 ∈ P)
    (source1438207 : ∀ p ∈ P, 1438207 ∣ p + 1 → 304899883 ≤ p)
    (source176383 : ∀ p ∈ P, 176383 ∣ p + 1 → 5779718143 ≤ p)
    (source53887 : ∀ p ∈ P, 53887 ∣ p + 1 → 1210948663 ≤ p)
    (source131071 : ∀ p ∈ P, 131071 ∣ p + 1 → p = 4194271 ∨ 67108351 ≤ p)
    (source4194271 : ∀ p ∈ P, 4194271 ∣ p + 1 → 33554167 ≤ p)
    (source430783 : ∀ p ∈ P, 430783 ∣ p + 1 → 4748951791 ≤ p)
    (source352741 : ∀ p ∈ P, 352741 ∣ p + 1 → 7054819 ≤ p)
    (source524287 : ∀ p ∈ P, 524287 ∣ p + 1 → p = 1048573 ∨ 16777183 ≤ p)
    (source433981 : ∀ p ∈ P, 433981 ∣ p + 1 → p = 3471847 ∨ 222198271 ≤ p)
    (source3471847 : ∀ p ∈ P, 3471847 ∣ p + 1 → 90268021 ≤ p)
    (habsent : missing.prime ∉ P) : False := by
  classical
  have he3 : 3 ≤ e := (by decide : 3 ≤ 32).trans he
  have hn8191 : 8191 ∉ P :=
    Branch3391.not_both_6781_and_8191_of_mem_3391 hP hzP E hm4 hm he3 h127P h421P h3391P h6781P
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm4
  have hK : ∀ c : ℕ, c.Prime → c ∣ 53 ^ e → c ∈ ({53} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, F6, _, _⟩ := facts hP hK E
  have h13P := OMA.Erdos1052H2Frontier.thirteen_mem_of_large_balance
    (Or.inr (Or.inr rfl)) hP hzP E hm4 hm he3
  have hn31 : 31 ∉ P := fun h =>
    (by decide : ¬ 1784 ≤ (31 : ℕ))
      ((additional_simple_prime_bounds hP hzP E hm4 hm he3 h127P h421P).1 31 h (by decide))
  let β := weightAfter176383 missing
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ratio p :=
    fun p hp => weight_after_176383_bounds (hP p hp).1.two_le
      (fun h => hn31 (h ▸ hp)) (fun h => hn8191 (h ▸ hp))
      (fun heq h => (by simpa [heq, MissingDivisor.prime] using habsent : 1438207 ∉ P) (h ▸ hp))
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({53} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      β c ≠ ratio c → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hwp := (hBd p hp).2
    by_cases hc3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
        weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by decide) (by decide) (by decide) p hp 13 h13P hd (by decide)]
      norm_num [β, weightAfter176383, b7After176383, b13After176383]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 176383 h176383P hd (by decide)]
      norm_num [β, weightAfter176383, b13After176383]
    by_cases h176383 : c = 176383
    · subst c
      exact far_step (c := 176383) (N := 5779718143) (by decide) (source176383 p hp hd) hwp
        (by norm_num [β, weightAfter176383, b176383Remote, ratio])
    by_cases h352741 : c = 352741
    · subst c
      exact far_step (c := 352741) (N := 7054819) (by decide) (source352741 p hp hd) hwp
        (by norm_num [β, weightAfter176383, weightWith430783No176383, b352741Remote, ratio])
    by_cases h127 : c = 127
    · subst c
      rw [F3 127 (by norm_num) (by decide) (by decide) p hp 430783 h430783P hd (by decide)]
      norm_num [β, weightAfter176383, weightWith430783No176383, b127With430783Remote, b430783Remote, ratio]
    by_cases h430783 : c = 430783
    · subst c
      exact far_step (c := 430783) (N := 4748951791) (by decide) (source430783 p hp hd) hwp
        (by norm_num [β, weightAfter176383, weightWith430783No176383, b430783Remote, ratio])
    by_cases h1438207 : c = 1438207
    · subst c
      cases missing
      · exact (habsent hc).elim
      all_goals
        exact far_step (c := 1438207) (N := 304899883) (by decide) (source1438207 p hp hd) hwp
          (by norm_num [β, weightAfter176383, b1438207Remote, ratio])
    by_cases h211 : c = 211
    · subst c
      rw [F3 211 (by norm_num) (by decide) (by decide) p hp 421 h421P hd (by decide)]
      norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
        weightWithout524287With53887, weightWithout216991, weightWithout131071,
        b211After176383, b421After176383, b53887After176383, ratio]
    by_cases h421 : c = 421
    · subst c
      rw [F3 421 (by norm_num) (by decide) (by decide) p hp 53887 h53887P hd (by decide)]
      norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
        weightWithout524287With53887, weightWithout216991, weightWithout131071,
        b421After176383, b53887After176383, ratio]
    by_cases h53887 : c = 53887
    · subst c
      exact far_step (c := 53887) (N := 1210948663) (by decide) (source53887 p hp hd) hwp
        (by norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, weightWithout131071, b53887After176383, ratio])
    by_cases h13567 : c = 13567
    · subst c
      have hfar := supplier_13567_lower (hP p hp).1
        (Nat.odd_iff.mp ((hP p hp).1.odd_of_ne_two (hP p hp).2)) hd
        (F6 13567 (by norm_num) (by decide) (by decide) p hp) hmin
      exact far_step (c := 13567) (N := 46019263) (by decide) hfar hwp
        (by norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
          weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, b13567, ratio])
    by_cases h131071 : c = 131071
    · subst c
      rcases source131071 p hp hd with rfl | hfar
      · cases missing <;> first
        | exact (habsent hp).elim
        | norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall,
            weightWithout433981With53887, weightWithout524287With53887, weightWithout216991,
            b131071After176383, b131071Near53887, b4194271Near53887, ratio]
      · cases missing <;>
          exact far_step (c := 131071) (N := 67108351) (by decide) hfar hwp
            (by norm_num [β, weightAfter176383, b131071After176383, b131071Near53887,
              b4194271Near53887, ratio])
    by_cases h4194271 : c = 4194271
    · subst c
      exact far_step (c := 4194271) (N := 33554167) (by decide) (source4194271 p hp hd) hwp
        (by norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall,
          weightWithout433981With53887, weightWithout524287With53887, weightWithout216991,
          b4194271Near53887, ratio])
    by_cases h3391 : c = 3391
    · subst c
      rw [F3 3391 (by norm_num) (by decide) (by decide) p hp 6781 h6781P hd (by decide)]
      norm_num [β, weightAfter176383, b3391After176383]
    by_cases h6781 : c = 6781
    · subst c
      rw [F3 6781 (by norm_num) (by decide) (by decide) p hp 216991 h216991P hd (by decide)]
      norm_num [β, weightAfter176383, b6781After176383]
    by_cases h216991 : c = 216991
    · subst c
      rw [F3 216991 (hP _ h216991P).1 (by decide) (by decide) p hp 433981 h433981P hd (by decide)]
      norm_num [β, weightAfter176383, b216991After176383]
    by_cases h433981 : c = 433981
    · subst c
      rcases source433981 p hp hd with rfl | hfar
      · cases missing <;> first
        | exact (habsent hp).elim
        | norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall,
            b433981After176383, b3471847Remote, ratio]
      · cases missing <;>
          exact far_step (c := 433981) (N := 222198271) (by decide) hfar hwp
            (by norm_num [β, weightAfter176383, b433981After176383, b3471847Remote, ratio])
    by_cases h3471847 : c = 3471847
    · subst c
      exact far_step (c := 3471847) (N := 90268021) (by decide) (source3471847 p hp hd) hwp
        (by norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall,
          b3471847Remote, ratio])
    by_cases h524287 : c = 524287
    · subst c
      have hfar := (source524287 p hp hd).resolve_left (fun h => hn1048573 (h ▸ hp))
      exact far_step (c := 524287) (N := 16777183) (by decide) hfar hwp
        (by norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall, b524287NoSmall, ratio])
    by_cases h1048573 : c = 1048573
    · subst c
      exact (hn1048573 hc).elim
    have h31 : c ≠ 31 := fun h => hn31 (h ▸ hc)
    have h8191 : c ≠ 8191 := fun h => hn8191 (h ▸ hc)
    exact (hne (by simp [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887,
      weightWithout524287With53887, weightWithout216991, weightWithout131071, weightThird, weight, ratio,
      hc3, h5, h7, h13, h31, h127, h211, h421, h3391, h6781, h8191, h13567, h53887, h176383, h352741,
      h131071, h4194271, h216991, h430783, h1438207, h524287, h1048573, h433981, h3471847])).elim
  let C := (∏ p ∈ mersenneExceptions, β p) * (536870912 / 536870911)
  let D := (∏ p ∈ leafExceptions, β p) * leafTailSharp
  have hMC : ∀ p ∈ mersenneExceptions, 1 ≤ β p := by
    intro p hp
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases missing <;>
      norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887, weightWithout524287With53887,
        weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7After176383,
        b13After176383, b176383Remote, b127With430783Remote, b430783Remote,
        b524287NoSmall, b131071After176383, b131071Near53887, b4194271Near53887]
  have hLD : ∀ p ∈ leafExceptions, 1 ≤ β p := by
    intro p hp
    simp only [leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> cases missing <;>
      norm_num [β, weightAfter176383, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887, weightWithout524287With53887,
        weightWithout216991, weightWithout131071, weightThird, weight, ratio, b211After176383,
        b421After176383, b53887After176383, b3391After176383, b6781After176383, b216991After176383,
        b433981After176383, b1438207Remote,
        b3471847Remote, b13567]
  have hnum : (1 + 1 / (2 : ℚ) ^ 39) * (((1 + 53 ^ 32 : ℕ) : ℚ) / ((53 ^ 32 : ℕ) : ℚ)) *
      (C * D) < 2 := by
    cases missing <;>
      norm_num [C, D, mersenneExceptions, leafExceptions, leafTailSharp, Finset.prod_insert, β,
      weightAfter176383, weightWith430783No176383, weightWith433981NoSmall, weightWithout433981With53887, weightWithout524287With53887,
      weightWithout216991, weightWithout131071, weightThird, weight, ratio, b7After176383,
      b13After176383, b176383Remote, b127With430783Remote, b430783Remote,
      b524287NoSmall, b211After176383, b421After176383,
      b53887After176383, b3391After176383, b6781After176383, b216991After176383,
        b433981After176383, b1438207Remote, b3471847Remote,
      b13567, b131071After176383, b131071Near53887, b4194271Near53887]
  exact close_53887_weight_balance hP hK E hm39 he β hBd h4 hMC hLD hnum


private theorem close_after_176383_with_sources (missing : MissingDivisor) {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (habsent : missing.prime ∉ P) : False := by
  have he4 : 4 ≤ e := (by decide : 4 ≤ 32).trans he
  have hm42 := Source53887.exponent_ge_42_of_mem_53887 hP hzP E hm4 hm he4
    h127 h421 h3391 h6781 h53887
  have h216991 := mem_216991_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have h433981 := mem_433981_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773
  have h430783 := (mem_430783_or_1048573_of_no_107773 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773).resolve_right hn1048573
  have h176383 := mem_176383_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  exact balance_contradiction_after_176383 missing hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 h216991 h433981 ((by decide : 39 ≤ 42).trans hm42)
    h430783 hn1048573 h176383
    (fun p hp hd => by
      rcases supplier_1438207_cases_of_no_1048573 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | hfar
      · rfl
      · exact (by decide : 304899883 ≤ 39024308737).trans hfar)
    (fun p hp hd => by
      rcases supplier_176383_eq_or_ge_of_mem_430783 hP hzP E hm4 hm he4
        h127 h421 h3391 h6781 h53887 h216991 h430783 h176383 hp hd with rfl | hfar
      · rfl
      · exact (by decide : 5779718143 ≤ 7950992873).trans hfar)
    (fun p hp hd => by
      rcases supplier_53887_cases_of_no_1048573 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with rfl | hfar
      · rfl
      · exact (by decide : 1210948663 ≤ 1462169857).trans hfar)
    (fun p hp hd => by
      rcases supplier_131071_cases_of_no_1048573 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hp hd with hnear | rfl | hfar
      · exact Or.inl hnear
      · exact Or.inr le_rfl
      · exact Or.inr ((by decide : 67108351 ≤ 3556480513).trans hfar))
    (fun p hp hd => supplier_4194271_lower (hP p hp).1 (hP p hp).2 hd)
    (fun _ hp hd => supplier_430783_lower_of_mem_53887 hP hzP E hm4 hm he4
      h127 h421 h3391 h6781 h53887 h430783 hp hd)
    (fun p hp hd => supplier_352741_arithmetic_lower (hP p hp).1 (hP p hp).2 hd)
    (fun _ hp hd => supplier_524287_cutoff hP E hm4 hp hd)
    (fun _ hp hd => supplier_433981_cutoff_of_mem_6781 hP hzP E hm4 hm he4 h127 h421 h3391 h6781 hp hd)
    (fun p hp hd => supplier_3471847_arithmetic_lower (hP p hp).1 (hP p hp).2 hd) habsent

/-- The supplier bounds force 1438207 in the large 6781 branch without 107773 or 1048573. -/
theorem mem_1438207_of_no_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) : 1438207 ∈ P := by
  by_contra hn
  exact close_after_176383_with_sources .p1438207 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hn

/-- The supplier bounds force 3471847 in the large 6781 branch without 107773 or 1048573. -/
theorem mem_3471847_of_no_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) : 3471847 ∈ P := by
  by_contra hn
  exact close_after_176383_with_sources .p3471847 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hn

/-- The supplier bounds force 4194271 in the large 6781 branch without 107773 or 1048573. -/
theorem mem_4194271_of_no_1048573 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) : 4194271 ∈ P := by
  by_contra hn
  exact close_after_176383_with_sources .p4194271 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573 hn

/-- The large branch without 107773 or 1048573 forces 1438207, 3471847 and 4194271 to divide n. -/
theorem large_h2_divisors_1438207_3471847_4194271_of_no_1048573 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) : 1438207 ∣ n ∧ 3471847 ∣ n ∧ 4194271 ∣ n := by
  have hz : Nat.Prime 53 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({53} : Finset ℕ))
  have hzP : 53 ∉ P := fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 53)
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp53 : p ≠ 53) (hpd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpd, h.2.ne'⟩⟩,
      Finset.notMem_singleton.mpr hp53⟩
  have h127 := mem_of_dvd 127 (by norm_num) (by decide) (by decide)
    (OMA.Erdos1052Z53.divisor_127_of_large_h2 h hS he h4 ha).1
  have h421 := mem_of_dvd 421 (by norm_num) (by decide) (by decide)
    (divisors_of_large_h2 h hS he h4 ha).1
  have he2 : 2 ≤ n.factorization 53 :=
    (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hS 53).mpr rfl).2.2
  have he32 : 32 ≤ n.factorization 53 :=
    Nat.le_of_dvd ((by decide : 0 < 2).trans_le he2) (Nat.dvd_of_mod_eq_zero he)
  have ha22 : 22 ≤ padicValNat 2 n := Nat.succ_le_of_lt ha
  have h3391 := mem_of_dvd 3391 (by norm_num) (by decide) (by decide) hd3391
  have h6781 := mem_of_dvd 6781 (by norm_num) (by decide) (by decide) hd6781
  have h53887 := mem_of_dvd 53887 (by norm_num) (by decide) (by decide)
    (large_h2_divisor_53887_of_mem_6781 h hS he h4 ha hd3391 hd6781)
  have hn107773P : 107773 ∉ P := fun hp => hn107773 (dvd_of_mem 107773 hp)
  have hn1048573P : 1048573 ∉ P := fun hp => hn1048573 (dvd_of_mem 1048573 hp)
  exact ⟨dvd_of_mem 1438207 (mem_1438207_of_no_1048573 hP hzP E h4 ha22 he32
      h127 h421 h3391 h6781 h53887 hn107773P hn1048573P),
    dvd_of_mem 3471847 (mem_3471847_of_no_1048573 hP hzP E h4 ha22 he32
      h127 h421 h3391 h6781 h53887 hn107773P hn1048573P),
    dvd_of_mem 4194271 (mem_4194271_of_no_1048573 hP hzP E h4 ha22 he32
      h127 h421 h3391 h6781 h53887 hn107773P hn1048573P)⟩

/-- In particular, 1438207 and 3471847 divide the original integer in this branch. -/
theorem large_h2_divisors_1438207_and_3471847_of_no_1048573 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) :
    1438207 ∣ n ∧ 3471847 ∣ n := by
  obtain ⟨h1438207, h3471847, _⟩ := large_h2_divisors_1438207_3471847_4194271_of_no_1048573
    h hS he h4 ha hd3391 hd6781 hn107773 hn1048573
  exact ⟨h1438207, h3471847⟩

/-- The divisor 1438207 is forced in the large 6781 branch. -/
theorem large_h2_divisor_1438207_of_no_1048573 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (he : n.factorization 53 % 32 = 0) (h4 : padicValNat 2 n % 4 = 2)
    (ha : 21 < padicValNat 2 n) (hd3391 : 3391 ∣ n) (hd6781 : 6781 ∣ n)
    (hn107773 : ¬ 107773 ∣ n) (hn1048573 : ¬ 1048573 ∣ n) : 1438207 ∣ n :=
  (large_h2_divisors_1438207_and_3471847_of_no_1048573
    h hS he h4 ha hd3391 hd6781 hn107773 hn1048573).1

/-- The forced simple set after adjoining 1438207 in the branch without 1048573. -/
def coreWith1438207Without1048573 : Finset ℕ :=
  insert 1438207 coreWith430783And176383Conditional

theorem core_with_1438207_without_1048573_subset {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    coreWith1438207Without1048573 ⊆ P :=
  Finset.insert_subset
    (mem_1438207_of_no_1048573 hP hzP E hm4 hm he
      h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
    (Finset.insert_subset
      (mem_176383_of_no_1048573 hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573)
      (core_with_430783_subset hP hzP E hm4 hm he
        h127 h421 h3391 h6781 h53887 hn107773 hn1048573))

/-- Every simple prime outside the new forced set is at least 1482821. -/
theorem additional_simple_prime_bound_after_1438207 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∀ p ∈ P, p ∉ coreWith1438207Without1048573 → 1482821 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (1482820 : ℚ)) *
      ∏ p ∈ coreWith1438207Without1048573, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith1438207Without1048573, coreWith430783And176383Conditional, coreWith430783,
      coreWithout107773With433981, coreWithout107773With524287, coreWithout107773With216991,
      coreWith53887And131071, core6781, Finset.prod_insert, Finset.prod_singleton]
  have hCore := core_with_1438207_without_1048573_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E hCore hcut p hp hn)

/-- When the small supplier of 176383 is present, the cutoff rises to 1483201. -/
theorem additional_simple_prime_bound_after_1438207_and_5779718143 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hq : 5779718143 ∈ P) :
    ∀ p ∈ P, p ∉ insert 5779718143 coreWith1438207Without1048573 → 1483201 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (1483200 : ℚ)) *
      ∏ p ∈ insert 5779718143 coreWith1438207Without1048573, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith1438207Without1048573, coreWith430783And176383Conditional, coreWith430783,
      coreWithout107773With433981, coreWithout107773With524287, coreWithout107773With216991,
      coreWith53887And131071, core6781, Finset.prod_insert, Finset.prod_singleton]
  have hCore := core_with_1438207_without_1048573_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset hq hCore) hcut p hp hn)

/-- Adjoining 3471847 raises the cutoff outside the forced set to 2588264. -/
theorem additional_simple_prime_bound_after_3471847 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∀ p ∈ P, p ∉ (insert 3471847 coreWith1438207Without1048573) → 2588264 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (2588263 : ℚ)) *
      ∏ p ∈ (insert 3471847 coreWith1438207Without1048573), (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith1438207Without1048573, coreWith430783And176383Conditional, coreWith430783,
      coreWithout107773With433981, coreWithout107773With524287, coreWithout107773With216991,
      coreWith53887And131071, core6781, Finset.prod_insert, Finset.prod_singleton]
  have hCore := core_with_1438207_without_1048573_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have h3471847 := mem_3471847_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset h3471847 hCore) hcut p hp hn)

/-- Including 3471847 and the small supplier of 176383 raises the cutoff to 2589424. -/
theorem additional_simple_prime_bound_after_3471847_and_5779718143 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hq : 5779718143 ∈ P) :
    ∀ p ∈ P, p ∉ insert 5779718143 (insert 3471847 coreWith1438207Without1048573) → 2589424 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (2589423 : ℚ)) *
      ∏ p ∈ insert 5779718143 (insert 3471847 coreWith1438207Without1048573), (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith1438207Without1048573, coreWith430783And176383Conditional, coreWith430783,
      coreWithout107773With433981, coreWithout107773With524287, coreWithout107773With216991,
      coreWith53887And131071, core6781, Finset.prod_insert, Finset.prod_singleton]
  have hCore := core_with_1438207_without_1048573_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have h3471847 := mem_3471847_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset hq (Finset.insert_subset h3471847 hCore)) hcut p hp hn)

/-- The core with 1438207, 3471847 and 4194271 in the branch without 1048573. -/
def coreWith4194271Without1048573 : Finset ℕ :=
  insert 4194271 (insert 3471847 coreWith1438207Without1048573)

/-- Adjoining 4194271 raises the cutoff outside the forced set to 6759549. -/
theorem additional_simple_prime_bound_after_4194271 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P) :
    ∀ p ∈ P, p ∉ coreWith4194271Without1048573 → 6759549 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (6759548 : ℚ)) *
      ∏ p ∈ coreWith4194271Without1048573, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith4194271Without1048573, coreWith1438207Without1048573, coreWith430783And176383Conditional, coreWith430783,
      coreWithout107773With433981, coreWithout107773With524287, coreWithout107773With216991,
      coreWith53887And131071, core6781, Finset.prod_insert, Finset.prod_singleton]
  have hCore := core_with_1438207_without_1048573_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have h3471847 := mem_3471847_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have h4194271 := mem_4194271_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hExpanded : coreWith4194271Without1048573 ⊆ P :=
    Finset.insert_subset h4194271 (Finset.insert_subset h3471847 hCore)
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    hExpanded hcut p hp hn)

/-- Including 4194271 and the small supplier of 176383 raises the cutoff to 6767464. -/
theorem additional_simple_prime_bound_after_4194271_and_5779718143 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hzP : 53 ∉ P)
    (E : (2 ^ m + 1) * (1 + 53 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 53 ^ e * ∏ p ∈ P, p)
    (hm4 : m % 4 = 2) (hm : 22 ≤ m) (he : 32 ≤ e)
    (h127 : 127 ∈ P) (h421 : 421 ∈ P) (h3391 : 3391 ∈ P) (h6781 : 6781 ∈ P)
    (h53887 : 53887 ∈ P) (hn107773 : 107773 ∉ P) (hn1048573 : 1048573 ∉ P)
    (hq : 5779718143 ∈ P) :
    ∀ p ∈ P, p ∉ insert 5779718143 coreWith4194271Without1048573 → 6767464 ≤ p := by
  have hcut : (2 : ℚ) ≤ (1 + 1 / (6767463 : ℚ)) *
      ∏ p ∈ insert 5779718143 coreWith4194271Without1048573, (1 + 1 / (p : ℚ)) := by
    norm_num [coreWith4194271Without1048573, coreWith1438207Without1048573, coreWith430783And176383Conditional, coreWith430783,
      coreWithout107773With433981, coreWithout107773With524287, coreWithout107773With216991,
      coreWith53887And131071, core6781, Finset.prod_insert, Finset.prod_singleton]
  have hCore := core_with_1438207_without_1048573_subset hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have h3471847 := mem_3471847_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have h4194271 := mem_4194271_of_no_1048573 hP hzP E hm4 hm he
    h127 h421 h3391 h6781 h53887 hn107773 hn1048573
  have hExpanded : coreWith4194271Without1048573 ⊆ P :=
    Finset.insert_subset h4194271 (Finset.insert_subset h3471847 hCore)
  intro p hp hn
  exact Nat.succ_le_of_lt (OMA.Erdos1052Z83.lower_prod_cutoff hP (by norm_num) E
    (Finset.insert_subset hq hExpanded) hcut p hp hn)

end OMA.Erdos1052Z53With421.Branch6781
