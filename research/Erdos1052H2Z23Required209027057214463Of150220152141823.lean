import Erdos1052H2Z23Required335995125776383With223Without209

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (mersenneExceptions leafExceptions)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime one_add_le_B)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)

/-- The enlarged core when 300475393654783 supplies 797372287. -/
def coreOf300475393654783 : Finset ℕ := insert 300475393654783 coreWith150220152141823

private def ratio (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private def excluded : Finset ℕ := {31, 127, 1471, 94207, 131071, 1083391, 3266054193151, 223138640494591}

private def w1168953960703 : ℚ := (1168953960704 / 1168953960703) * ratio 2394017711519743
private def w198531583 : ℚ := (198531584 / 198531583) * w1168953960703
private def w733 : ℚ := (734 / 733) * w198531583
private def w150220152141823 : ℚ := (150220152141824 / 150220152141823) * ratio 157517246252264194047
private def w138657247 : ℚ := (138657248 / 138657247) * w150220152141823
private def w8191 : ℚ := (8192 / 8191) * w138657247
private def w283904049151 : ℚ := (283904049152 / 283904049151) * ratio 307579375617800191
private def w8461 : ℚ := (8462 / 8461) * w283904049151
private def w9087613927423 : ℚ := (9087613927424 / 9087613927423) * ratio 18611433323362303
private def w16927 : ℚ := (16928 / 16927) * w9087613927423
private def w16777183 : ℚ := (16777184 / 16777183) * ratio 1727739269788303
private def w524287 : ℚ := (524288 / 524287) * w16777183
private def w1685503 : ℚ := (1685504 / 1685503) * ratio 300475393654784
private def w300475393654783 : ℚ :=
  (300475393654784 / 300475393654783) * ratio 315071286376957739007
private def w797372287 : ℚ := (797372288 / 797372287) * w300475393654783
private def w6229471 : ℚ := (6229472 / 6229471) * w797372287
private def w823 : ℚ := (824 / 823) * w1685503
private def w103 : ℚ := (104 / 103) * w823
private def w13 : ℚ := (14 / 13) * w103
private def w7 : ℚ := (8 / 7) * w13
private def w367 : ℚ := (368 / 367) * w733
private def w4231 : ℚ := (4232 / 4231) * w8461
private def w194671 : ℚ := (194672 / 194671) * w6229471

private def boundedWeight (p : ℕ) : ℚ :=
  if p ∈ excluded then 1 else
  if p = 3 then 8 / 5 else
  if p = 5 then 6 / 5 else
  if p = 7 then w7 else
  if p = 13 then w13 else
  if p = 103 then w103 else
  if p = 367 then w367 else
  if p = 733 then w733 else
  if p = 823 then w823 else
  if p = 4231 then w4231 else
  if p = 8191 then w8191 else
  if p = 8461 then w8461 else
  if p = 16927 then w16927 else
  if p = 194671 then w194671 else
  if p = 524287 then w524287 else
  if p = 1685503 then w1685503 else
  if p = 6229471 then w6229471 else
  if p = 16777183 then w16777183 else
  if p = 138657247 then w138657247 else
  if p = 198531583 then w198531583 else
  if p = 797372287 then w797372287 else
  if p = 283904049151 then w283904049151 else
  if p = 1168953960703 then w1168953960703 else
  if p = 9087613927423 then w9087613927423 else
  if p = 150220152141823 then w150220152141823 else
  if p = 300475393654783 then w300475393654783 else
  ratio p

private theorem weight_bounds {p : ℕ} (hp : 2 ≤ p) (hn : p ∉ excluded) :
    1 + 1 / (p : ℚ) ≤ boundedWeight p ∧
      boundedWeight p ≤ ratio p := by
  by_cases h3 : p = 3
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h5 : p = 5
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h7 : p = 7
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h13 : p = 13
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h103 : p = 103
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h367 : p = 367
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h733 : p = 733
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h823 : p = 823
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h4231 : p = 4231
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h8191 : p = 8191
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h8461 : p = 8461
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h16927 : p = 16927
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h194671 : p = 194671
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h524287 : p = 524287
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h1685503 : p = 1685503
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h6229471 : p = 6229471
  · subst p
    norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  by_cases h16777183 : p = 16777183
  · subst p
    norm_num [boundedWeight, excluded, ratio, w16777183]
  by_cases h138657247 : p = 138657247
  · subst p
    norm_num [boundedWeight, excluded, ratio, w138657247, w150220152141823]
  by_cases h198531583 : p = 198531583
  · subst p
    norm_num [boundedWeight, excluded, ratio, w198531583, w1168953960703]
  by_cases h797372287 : p = 797372287
  · subst p
    norm_num [boundedWeight, excluded, ratio, w797372287, w300475393654783]
  by_cases h283904049151 : p = 283904049151
  · subst p
    norm_num [boundedWeight, excluded, ratio, w283904049151]
  by_cases h1168953960703 : p = 1168953960703
  · subst p
    norm_num [boundedWeight, excluded, ratio, w1168953960703]
  by_cases h9087613927423 : p = 9087613927423
  · subst p
    norm_num [boundedWeight, excluded, ratio, w9087613927423]
  by_cases h150220152141823 : p = 150220152141823
  · subst p
    norm_num [boundedWeight, excluded, ratio, w150220152141823]
  by_cases h300475393654783 : p = 300475393654783
  · subst p
    norm_num [boundedWeight, excluded, ratio, w300475393654783]
  simp only [boundedWeight, if_neg hn, if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
    if_neg h367, if_neg h733, if_neg h823, if_neg h4231, if_neg h8191,
    if_neg h8461, if_neg h16927, if_neg h194671, if_neg h524287, if_neg h1685503,
    if_neg h6229471, if_neg h16777183, if_neg h138657247, if_neg h198531583, if_neg h797372287, if_neg h283904049151, if_neg h1168953960703, if_neg h9087613927423, if_neg h150220152141823, if_neg h300475393654783]
  exact ⟨one_add_le_B hp, le_rfl⟩

private def mersenneCap : ℚ :=
  (∏ p ∈ mersenneExceptions, boundedWeight p) * (576460752303423488 / 576460752303423487)

private def leafCap : ℚ :=
  (∏ p ∈ leafExceptionsWith223138640494591, boundedWeight p) * leafTailAbove300475393654784

private theorem cap_certificate :
    (1 + 1 / (2 : ℚ) ^ 64) * (((1 + 23 ^ 32 : ℕ) : ℚ) / ((23 ^ 32 : ℕ) : ℚ)) *
      (mersenneCap * leafCap) < 2 := by
  norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783, mersenneCap, leafCap, leafTailAbove300475393654784,
    mersenneExceptions, leafExceptionsWith223138640494591, leafExceptions, Finset.prod_insert, Finset.prod_singleton]

/-- With the core containing 150220152141823 and with 209027057214463 absent, every simple supplier of 16777183 is large. -/
theorem supplier_16777183_ge_1727739269788303_of_150220152141823_without_209027057214463 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (heEven : 2 ∣ e) (hCore : coreWith150220152141823 ⊆ P)
    (h209 : 209027057214463 ∉ P) {p : ℕ} (hp : p ∈ P) (hd : 16777183 ∣ p + 1) :
    1727739269788303 ≤ p := by
  have hCore797 : coreWith797372287 ⊆ P :=
    (by decide : coreWith797372287 ⊆ coreWith150220152141823).trans hCore
  rcases supplier_16777183_cases_with_797372287 hP E hm heEven hCore797 hp hd with h | h
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
        fun _ hc hcd => Finset.mem_singleton.mpr
          ((Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp (hc.dvd_of_dvd_pow hcd))
      obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
      have h9087 : 9087613927423 ∈ P := hCore (by decide)
      have ha : Nat.Prime 16927 := (hP _ (hCore (by decide))).1
      exact ((by decide : (104507354603887 : ℕ) ≠ 9087613927423)
        (F3 16927 ha (by decide) (by decide) 104507354603887 hp 9087613927423 h9087
          (by decide) (by decide))).elim
    · exact (h209 hp).elim
    · exact le_rfl
  · exact (by decide : 1727739269788303 ≤ 4652556014390401).trans h

set_option maxHeartbeats 10000000 in
/-- In the balanced branch with 300475393654783, the prime 209027057214463 cannot be absent. -/
theorem impossible_300475393654783_without_209027057214463 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hC' : coreOf300475393654783 ⊆ P)
    (h209 : 209027057214463 ∉ P) : False := by
  classical
  have hC : extendedCore ⊆ P := (by decide : extendedCore ⊆ coreOf300475393654783).trans hC'
  have h198 : 198531583 ∈ P := hC' (by decide)
  have h138 : 138657247 ∈ P := hC' (by decide)
  have h16 : 16777183 ∈ P := hC' (by decide)
  have h797 : 797372287 ∈ P := hC' (by decide)
  have hCore300 : insert 300475393654783 coreWith150220152141823 ⊆ P :=
    (by decide : insert 300475393654783 coreWith150220152141823 ⊆ coreOf300475393654783).trans hC'
  have h300 : 300475393654783 ∈ P := hC' (by decide)
  have hCore150 : coreWith150220152141823 ⊆ P :=
    (by decide : coreWith150220152141823 ⊆ coreOf300475393654783).trans hC'
  have hCore9087 : coreWith9087613927423 ⊆ P :=
    (by decide : coreWith9087613927423 ⊆ coreOf300475393654783).trans hC'
  have h150 : 150220152141823 ∈ P := hC' (by decide)
  have hCore1168 : coreWith1168953960703 ⊆ P :=
    (by decide : coreWith1168953960703 ⊆ coreOf300475393654783).trans hC'
  have h9087 : 9087613927423 ∈ P := hC' (by decide)
  have hCore283 : coreWith283904049151 ⊆ P :=
    (by decide : coreWith283904049151 ⊆ coreOf300475393654783).trans hC'
  have h1168 : 1168953960703 ∈ P := hC' (by decide)
  have hCore797 : coreWith797372287 ⊆ P := (by decide : coreWith797372287 ⊆ coreOf300475393654783).trans hC'
  have h283 : 283904049151 ∈ P := hC' (by decide)
  have hCore198 : core198 ⊆ P := (by decide : core198 ⊆ coreOf300475393654783).trans hC'
  have hNo223 : 223138640494591 ∉ P := fun h223 =>
    h209 (required_209027057214463_of_223138640494591 hP E hm he heEven
      (Finset.insert_subset h223 hCore150))
  have hmin150 : ∀ p ∈ P, p ∉ coreWith150220152141823 → 300475393654783 ≤ p := by
    obtain ⟨q, hq, _, hcases, hmin⟩ := least_additional_prime_cases_of_150220152141823
      hP E hm he heEven hCore150
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
    rcases hcases with rfl | rfl | rfl
    · exact (h209 hq).elim
    · exact (hNo223 hq).elim
    · exact hmin
  have hfar (p : ℕ) (hp : p ∈ P) (hout : p ∉ coreOf300475393654783) :
      300475393654784 ≤ p := by
    have hge := hmin150 p hp (fun hc => hout (Finset.mem_insert_of_mem hc))
    have hne : p ≠ 300475393654783 := fun h =>
      hout (show p ∈ coreOf300475393654783 by rw [h]; decide)
    clear * - hge hne
    omega
  have hEx : ∀ p ∈ P, p ∉ excluded := by
    intro p hp hx
    by_cases hp223 : p = 223138640494591
    · exact hNo223 (hp223 ▸ hp)
    · have hlt := (by decide : ∀ r ∈ excluded, r < 300475393654784) p hx
      have hout := Finset.disjoint_left.mp (by decide : Disjoint excluded coreOf300475393654783) hx
      exact (not_lt_of_ge (hfar p hp hout)) hlt
  have hm64 := (by decide : 64 ≤ 542).trans (exponent_ge_542 hP E hm hC)
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨_, _, h5no, h3src⟩ := setup5 hP hz (by decide) E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ boundedWeight p ∧ boundedWeight p ≤ ratio p :=
    fun p hp => weight_bounds (hP p hp).1.two_le (hEx p hp)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      boundedWeight c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * boundedWeight p ≤ boundedWeight c := by
    intro p hp c hc hd _ hne
    have hwp := (hBd p hp).2
    by_cases h3 : c = 3
    · subst c
      rw [h3src p hp hd]
      norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases h7 : c = 7
    · subst c
      rw [F3 7 (by norm_num) (by decide) (by decide) p hp 13 (hC' (by decide)) hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
    by_cases h13 : c = 13
    · subst c
      rw [F3 13 (by norm_num) (by decide) (by decide) p hp 103 (hC' (by decide)) hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
    by_cases h103 : c = 103
    · subst c
      rw [F3 103 (by norm_num) (by decide) (by decide) p hp 823 (hC' (by decide)) hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
    by_cases h367 : c = 367
    · subst c
      rw [F3 367 (by norm_num) (by decide) (by decide) p hp 733 (hC' (by decide)) hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
    by_cases h733 : c = 733
    · subst c
      rw [supplier_733_eq_198531583 hP E h198 hp hd]
      norm_num [boundedWeight, excluded, ratio, w733, w198531583]
    by_cases h823 : c = 823
    · subst c
      rw [F3 823 (by norm_num) (by decide) (by decide) p hp 1685503 (hC' (by decide)) hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
    by_cases h4231 : c = 4231
    · subst c
      rw [F3 4231 (by norm_num) (by decide) (by decide) p hp 8461 (hC' (by decide)) hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
    by_cases h8191 : c = 8191
    · subst c
      rw [F3 8191 (hP 8191 (hC' (by decide))).1 (by decide) (by decide)
        p hp 138657247 h138 hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w8191, w138657247]
    by_cases h8461 : c = 8461
    · subst c
      rw [F3 8461 (hP 8461 (hC' (by decide))).1 (by decide) (by decide) p hp
        283904049151 h283 hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w8461, w283904049151]
    by_cases h16927 : c = 16927
    · subst c
      rw [F3 16927 (hP 16927 (hC' (by decide))).1 (by decide) (by decide) p hp
        9087613927423 h9087 hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w16927, w9087613927423]
    by_cases h194671 : c = 194671
    · subst c
      rw [F3 194671 (by norm_num) (by decide) (by decide) p hp 6229471 (hC' (by decide)) hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
    by_cases h524287 : c = 524287
    · subst c
      rw [F3 524287 (hP 524287 (hC' (by decide))).1 (by decide) (by decide)
        p hp 16777183 h16 hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w524287, w16777183]
    by_cases h1685503 : c = 1685503
    · subst c
      have hlo : 300475393654784 ≤ p := hfar p hp
        (fun hc => ((by decide : ∀ r ∈ coreOf300475393654783, ¬ 1685503 ∣ r + 1) p hc) hd)
      exact far_step (c := 1685503) (N := 300475393654784) (by decide) hlo hwp (by
        norm_num [boundedWeight, excluded, ratio, w1685503])
    by_cases h6229471 : c = 6229471
    · subst c
      rw [F3 6229471 (hP 6229471 (hC' (by decide))).1 (by decide) (by decide)
        p hp 797372287 h797 hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w6229471, w797372287, w300475393654783]
    by_cases h16777183 : c = 16777183
    · subst c
      have hlo := supplier_16777183_ge_1727739269788303_of_150220152141823_without_209027057214463 hP E hm heEven hCore150 h209 hp hd
      exact far_step (c := 16777183) (N := 1727739269788303) (by decide) hlo hwp (by
        norm_num [boundedWeight, excluded, ratio, w16777183])
    by_cases h138657247 : c = 138657247
    · subst c
      rw [F3 138657247 (hP 138657247 (hC' (by decide))).1 (by decide) (by decide) p hp
        150220152141823 h150 hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w138657247, w150220152141823]
    by_cases h198531583 : c = 198531583
    · subst c
      rw [F3 198531583 (hP 198531583 (hC' (by decide))).1 (by decide) (by decide) p hp
        1168953960703 h1168 hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w198531583, w1168953960703]
    by_cases h797372287 : c = 797372287
    · subst c
      rw [F3 797372287 (hP 797372287 (hC' (by decide))).1 (by decide) (by decide) p hp
        300475393654783 h300 hd (by decide)]
      norm_num [boundedWeight, excluded, ratio, w797372287, w300475393654783]
    by_cases h283904049151 : c = 283904049151
    · subst c
      have hlo := supplier_283904049151_ge_307579375617800191 hP E hm hCore283 hp hd
      exact far_step (c := 283904049151) (N := 307579375617800191) (by decide) hlo hwp (by
        norm_num [boundedWeight, excluded, ratio, w283904049151])
    by_cases h1168953960703 : c = 1168953960703
    · subst c
      have hlo := supplier_1168953960703_ge_2394017711519743 hP E hm hCore1168 hp hd
      exact far_step (c := 1168953960703) (N := 2394017711519743) (by decide) hlo hwp (by
        norm_num [boundedWeight, excluded, ratio, w1168953960703])
    by_cases h9087613927423 : c = 9087613927423
    · subst c
      have hlo := supplier_9087613927423_ge_18611433323362303 hP E hm hCore9087 hp hd
      exact far_step (c := 9087613927423) (N := 18611433323362303) (by decide) hlo hwp (by
        norm_num [boundedWeight, excluded, ratio, w9087613927423])
    by_cases h150220152141823 : c = 150220152141823
    · subst c
      have hlo := supplier_150220152141823_ge_157517246252264194047 hP E hm hCore150 hp hd
      exact far_step (c := 150220152141823) (N := 157517246252264194047) (by decide) hlo hwp (by
        norm_num [boundedWeight, excluded, ratio, w150220152141823])
    by_cases h300475393654783 : c = 300475393654783
    · subst c
      obtain ⟨q, ⟨hq, hqd, hLo⟩, _⟩ :=
        unique_supplier_of_300475393654783_with_150220152141823 hP E hm heEven hCore300
      have heq := F3 300475393654783 (hP _ h300).1 (by decide) (by decide) q hq p hp hqd hd
      have hlo : 315071286376957739007 ≤ p := heq ▸ hLo
      exact far_step (c := 300475393654783) (N := 315071286376957739007) (by decide) hlo hwp (by
        norm_num [boundedWeight, excluded, ratio, w300475393654783])
    exact (hne (by simp only [boundedWeight, if_neg (hEx c hc), if_neg h3, if_neg h5, if_neg h7, if_neg h13, if_neg h103,
      if_neg h367, if_neg h733, if_neg h823, if_neg h4231, if_neg h8191,
      if_neg h8461, if_neg h16927, if_neg h194671, if_neg h524287, if_neg h1685503,
      if_neg h6229471, if_neg h16777183, if_neg h138657247, if_neg h198531583, if_neg h797372287, if_neg h283904049151, if_neg h1168953960703, if_neg h9087613927423, if_neg h150220152141823, if_neg h300475393654783])).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E boundedWeight hBd h4
  have hL := fun x hx => hP x (hLP hx)
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ boundedWeight x ∧
      boundedWeight x ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    obtain ⟨h1,h2⟩ := hBd x (hLP hx)
    have hk : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨(le_add_of_nonneg_right hk).trans h1, h2⟩
  have hMD : ∀ x ∈ mersenneExceptions, 1 ≤ boundedWeight x := by
    intro x hx
    simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  have hZD : ∀ x ∈ leafExceptionsWith223138640494591, 1 ≤ boundedWeight x := by
    intro x hx
    simp only [leafExceptionsWith223138640494591, leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823, w300475393654783]
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), boundedWeight x ≤ mersenneCap := by
    unfold mersenneCap
    apply mersenne_product_above_3000000000000
    · intro x hx
      exact (hL x (Finset.mem_filter.mp hx).1).1
    · intro x hx
      obtain ⟨hxL, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hMD
    · intro p hp hout
      obtain ⟨hpL, h23⟩ := Finset.mem_filter.mp hp
      have hNo : p ∉ coreOf300475393654783 := by
        intro hpC
        have hcases : ∀ r ∈ coreOf300475393654783, r ∈ mersenneExceptions ∨
            ∃ c ∈ insert 23 coreOf300475393654783, c ∣ r + 1 := by decide
        rcases hcases p hpC with h | ⟨c, hc, hd⟩
        · exact hout h
        · rcases Finset.mem_insert.mp hc with rfl | hcC
          · exact h23 hd
          · have hcp := hP c (hC' hcC)
            exact h23 ((hf p hpL c hcp.1 hcp.2 hd) ▸ hd)
      exact (by decide : 3000000000000 ≤ 300475393654784).trans (hfar p (hLP hpL) hNo)
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), boundedWeight x ≤ leafCap := by
    unfold leafCap
    apply zleaf_product_above_300475393654784
    · intro x hx
      exact hL x (Finset.mem_filter.mp hx).1
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact ⟨hxz, hf x hxL⟩
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact hZD
    · intro p hp hout
      obtain ⟨hpL, h23⟩ := Finset.mem_filter.mp hp
      have hNo : p ∉ coreOf300475393654783 := by
        intro hpC
        have hcases : ∀ r ∈ coreOf300475393654783, 23 ∣ r + 1 →
            r ∈ leafExceptionsWith223138640494591 ∨ r = 138657247 ∨ r = 198531583 ∨ r = 1168953960703 ∨ r = 150220152141823 ∨ r = 300475393654783 := by decide
        rcases hcases p hpC h23 with h | rfl | rfl | rfl | rfl | rfl
        · exact hout h
        · exact (by decide : (8191 : ℕ) ≠ 23)
            (hf 138657247 hpL 8191 (hP 8191 (hC' (by decide))).1 (by decide) (by decide))
        · exact (by decide : (733 : ℕ) ≠ 23)
            (hf 198531583 hpL 733 (hP 733 (hC' (by decide))).1 (by decide) (by decide))
        · exact (by decide : (198531583 : ℕ) ≠ 23)
            (hf 1168953960703 hpL 198531583 (hP 198531583 (hC' (by decide))).1 (by decide) (by decide))
        · exact (by decide : (138657247 : ℕ) ≠ 23)
            (hf 150220152141823 hpL 138657247 (hP 138657247 (hC' (by decide))).1 (by decide) (by decide))
        · exact (by decide : (797372287 : ℕ) ≠ 23)
            (hf 300475393654783 hpL 797372287 (hP 797372287 (hC' (by decide))).1 (by decide) (by decide))
      exact hfar p (hLP hpL) hNo
  have hM0 : 0 ≤ mersenneCap :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hMD x hx)) (by norm_num)
  have hZ0 : 0 ≤ leafCap :=
    mul_nonneg (Finset.prod_nonneg fun x hx => zero_le_one.trans (hZD x hx)) (by norm_num [leafTailAbove300475393654784])
  have hX : ∏ x ∈ L, boundedWeight x ≤ mersenneCap * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun x hx =>
      zero_le_one.trans (hβ x (Finset.mem_filter.mp hx).1).1) hM0
  exact table_close (C := mersenneCap) (Z := leafCap) hm64
    (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he) hM0 hZ0 (le_refl _) (cap_certificate)

/-- The balanced core with 150220152141823 requires 209027057214463. -/
theorem required_209027057214463_of_150220152141823
    {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith150220152141823 ⊆ P) :
    209027057214463 ∈ P := by
  by_contra h209
  have h300 : 300475393654783 ∈ P :=
    (required_209027057214463_or_300475393654783_of_150220152141823 hP E hm he heEven hCore).resolve_left h209
  exact impossible_300475393654783_without_209027057214463
    hP E hm he heEven (Finset.insert_subset h300 hCore) h209

/-- The least simple prime outside the core containing 150220152141823 is 209027057214463. -/
theorem least_additional_prime_of_150220152141823
    {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e) (hCore : coreWith150220152141823 ⊆ P) :
    209027057214463 ∈ P ∧ 209027057214463 ∉ coreWith150220152141823 ∧
      ∀ p ∈ P, p ∉ coreWith150220152141823 → 209027057214463 ≤ p :=
  ⟨required_209027057214463_of_150220152141823 hP E hm he heEven hCore, by decide,
    fun _ hp hout => extra_prime_ge_209027057214463_of_150220152141823 hP E hm he heEven hCore hp hout⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- Direct divisibility statement for a unitary perfect number with this core. -/
theorem divisor_209027057214463_of_150220152141823 {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (hm : padicValNat 2 n % 4 = 2)
    (hCore : coreWith150220152141823 ⊆ n.primeFactors) :
    209027057214463 ∣ n := by
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hePos := hz.factorization_pos_of_dvd h.2.ne' hzn
  have he32 : 32 ≤ n.factorization 23 := by
    clear * - he hePos
    omega
  have heEven : 2 ∣ n.factorization 23 := by
    clear * - he
    omega
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({23} : Finset ℕ))
  have hCoreP : coreWith150220152141823 ⊆ P := by
    intro p hp
    have hodd := (by decide : ∀ r ∈ coreWith150220152141823, r ≠ 2 ∧ r ≠ 23) p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hodd.1, hCore hp⟩,
      Finset.notMem_singleton.mpr hodd.2⟩
  have h209 : 209027057214463 ∈ P :=
    required_209027057214463_of_150220152141823 hP E hm he32 heEven hCoreP
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp h209).1)

end OMA.Erdos1052Z23With16927And524287
