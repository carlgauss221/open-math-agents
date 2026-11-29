import Erdos1052H2Z23Required223138640494591With209And300
import Erdos1052H2Z23FinerTailCapCertificate
import Erdos1052H2Z23After9087613927423Cases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z23With16927And524287

open scoped BigOperators
open OMA.Erdos1052Z23With16927And194671 (core)
open OMA.Erdos1052Z23BothExtensions (doubleCore mersenneExceptions leafExceptions)
open OMA.Erdos1052Z23Requires4231 (largeCasePrimes)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen two_pow_of_no_odd_prime kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (setup5 far_step table_close kk_le)
open private ratio excluded boundedWeight weight_bounds
  w7 w13 w103 w367 w733 w823 w4231 w8191 w8461 w16927 w194671 w524287 w1685503
  w6229471 w16777183 w138657247 w198531583 w797372287 w283904049151 w1168953960703
  w9087613927423 w150220152141823 w209027057214463 w300475393654783
  from Erdos1052H2Z23Required223138640494591With209And300

private def fullWeight (p : ℕ) : ℚ :=
  if p = 223138640494591 then
    (223138640494592 / 223138640494591) * ratio 1313840315232151807
  else boundedWeight p

private def fullExcluded : Finset ℕ := excluded.erase 223138640494591

private theorem full_weight_bounds {p : ℕ} (hp : 2 ≤ p) (hn : p ∉ fullExcluded) :
    1 + 1 / (p : ℚ) ≤ fullWeight p ∧ fullWeight p ≤ ratio p := by
  by_cases h : p = 223138640494591
  · subst p
    norm_num [fullWeight, ratio]
  · simpa only [fullWeight, if_neg h] using weight_bounds hp
      (fun hx => hn (Finset.mem_erase.mpr ⟨h, hx⟩))

-- The first coordinate is the prime receiving a factor of the second coordinate's successor.
private def fixedSources : Finset (ℕ × ℕ) :=
  {(3, 5), (7, 13), (13, 103), (103, 823), (367, 733), (733, 198531583),
    (823, 1685503), (4231, 8461), (8191, 138657247), (8461, 283904049151),
    (16927, 9087613927423), (194671, 6229471), (524287, 16777183),
    (6229471, 797372287), (16777183, 209027057214463), (138657247, 150220152141823),
    (198531583, 1168953960703), (797372287, 300475393654783)}

private def distantSources : Finset ℕ :=
  {1685503, 283904049151, 1168953960703, 9087613927423, 150220152141823, 209027057214463,
    300475393654783, 223138640494591}

private def sourceCutoff (c : ℕ) : ℕ :=
  match c with
  | 1685503 => 335995125776383
  | 283904049151 => 307579375617800191
  | 1168953960703 => 2394017711519743
  | 9087613927423 => 18611433323362303
  | 150220152141823 => 157517246252264194047
  | 209027057214463 => 26755463323451263
  | 300475393654783 => 16206469677802166747167
  | 223138640494591 => 1313840315232151807
  | _ => 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem fixed_sources_certificate :
    ∀ u ∈ fixedSources, u.1 ≠ 23 ∧ u.2 ∈ coreWithThreeSuppliers ∧ u.1 ∣ u.2 + 1 ∧
      (1 + 1 / (u.1 : ℚ)) * fullWeight u.2 ≤ fullWeight u.1 := by
  intro u hu
  simp only [fixedSources, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, by decide, ?_⟩ <;> norm_num [fullWeight, boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231,
    w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247,
    w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823,
    w209027057214463, w300475393654783]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem distant_sources_certificate :
    ∀ c ∈ distantSources, 2 ≤ sourceCutoff c ∧
      (1 + 1 / (c : ℚ)) * ratio (sourceCutoff c) ≤ fullWeight c := by
  intro c hc
  simp only [distantSources, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by decide, ?_⟩ <;> norm_num [sourceCutoff, fullWeight, boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231,
    w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247,
    w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823,
    w209027057214463, w300475393654783]

private theorem ordinary_weight {c : ℕ} (hE : c ∉ fullExcluded) (h5 : c ≠ 5)
    (hF : c ∉ fixedSources.image Prod.fst) (hD : c ∉ distantSources) :
    fullWeight c = ratio c := by
  simp only [fixedSources, Finset.image_insert, Finset.image_singleton,
    Finset.mem_insert, Finset.mem_singleton] at hF
  simp only [distantSources, Finset.mem_insert, Finset.mem_singleton] at hD
  push Not at hF hD
  rcases hF with ⟨h3, h7, h13, h103, h367, h733, h823, h4231, h8191, h8461, h16927,
    h194671, h524287, h6229471, h16777183, h138657247, h198531583, h797372287⟩
  rcases hD with ⟨h1685503, h283904049151, h1168953960703, h9087613927423,
    h150220152141823, h209027057214463, h300475393654783, h223138640494591⟩
  have hOld : c ∉ excluded := fun hx => hE (Finset.mem_erase.mpr ⟨h223138640494591, hx⟩)
  simp only [fullWeight, boundedWeight, if_neg h223138640494591, if_neg hOld, if_neg h3,
    if_neg h5, if_neg h7, if_neg h13, if_neg h103, if_neg h367, if_neg h733, if_neg h823,
    if_neg h4231, if_neg h8191, if_neg h8461, if_neg h16927, if_neg h194671, if_neg h524287,
    if_neg h1685503, if_neg h6229471, if_neg h16777183, if_neg h138657247, if_neg h198531583,
    if_neg h797372287, if_neg h283904049151, if_neg h1168953960703, if_neg h9087613927423,
    if_neg h150220152141823, if_neg h209027057214463, if_neg h300475393654783]

private theorem source_ge_cutoff {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (heEven : 2 ∣ e) (hCore : coreWithThreeSuppliers ⊆ P)
    {c p : ℕ} (hc : c ∈ distantSources) (hp : p ∈ P) (hd : c ∣ p + 1) :
    sourceCutoff c ≤ p := by
  have hCore209 := (by decide : coreWith209027057214463 ⊆ coreWithThreeSuppliers).trans hCore
  simp only [distantSources, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact supplier_1685503_ge_335995125776383_with_209027057214463 hP E hm hCore209 hp hd
  · exact supplier_283904049151_ge_307579375617800191 hP E hm
      ((by decide : coreWith283904049151 ⊆ coreWithThreeSuppliers).trans hCore) hp hd
  · exact supplier_1168953960703_ge_2394017711519743 hP E hm
      ((by decide : coreWith1168953960703 ⊆ coreWithThreeSuppliers).trans hCore) hp hd
  · exact supplier_9087613927423_ge_18611433323362303 hP E hm
      ((by decide : coreWith9087613927423 ⊆ coreWithThreeSuppliers).trans hCore) hp hd
  · exact supplier_150220152141823_ge_157517246252264194047 hP E hm
      ((by decide : coreWith150220152141823 ⊆ coreWithThreeSuppliers).trans hCore) hp hd
  · exact supplier_209027057214463_ge_26755463323451263 hP E hm hCore209 hp hd
  · exact supplier_300475393654783_ge_16206469677802166747167_with_209_and_300 hP E hm
      ((by decide : coreWith209027057214463And300475393654783 ⊆ coreWithThreeSuppliers).trans hCore) hp hd
  · have hK : ∀ r : ℕ, r.Prime → r ∣ 23 ^ e → r ∈ ({23} : Finset ℕ) :=
      fun _ hr hrd => Finset.mem_singleton.mpr
        ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow hrd))
    obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
    have hp223 : 223138640494591 ∈ P := hCore (by decide)
    obtain ⟨q, ⟨hq, hqd, hLo⟩, _⟩ :=
      unique_supplier_of_223138640494591_with_150220152141823 hP E hm heEven
        ((by decide : coreWith223138640494591 ⊆ coreWithThreeSuppliers).trans hCore)
    have heq := F3 223138640494591 (hP _ hp223).1 (by decide) (by decide) q hq p hp hqd hd
    exact heq ▸ hLo

private def mersenneCap : ℚ :=
  (∏ p ∈ mersenneExceptions, fullWeight p) * (576460752303423488 / 576460752303423487)

private def leafCap : ℚ :=
  (∏ p ∈ leafExceptionsWith223138640494591, fullWeight p) * finerLeafTailAbove300475393654784

set_option maxHeartbeats 4000000 in
private theorem cap_certificate :
    (1 + 1 / (2 : ℚ) ^ 64) * (((1 + 23 ^ 32 : ℕ) : ℚ) / ((23 ^ 32 : ℕ) : ℚ)) *
      (mersenneCap * leafCap) < 2 := by
  have hCap :
      (1 + 1 / (2 : ℚ) ^ 64) * (((1 + 23 ^ 32 : ℕ) : ℚ) / ((23 ^ 32 : ℕ) : ℚ)) *
        (∏ p ∈ coreWithThreeSuppliers, (1 + 1 / (p : ℚ))) *
        ratio 335995125776383 * ratio 307579375617800191 * ratio 2394017711519743 *
        ratio 18611433323362303 * ratio 157517246252264194047 * ratio 26755463323451263 *
        ratio 16206469677802166747167 * ratio 1313840315232151807 *
        (576460752303423488 / 576460752303423487) *
        finerLeafTailAbove300475393654784 < 2 :=
    cap_with_three_suppliers_and_finer_tail
  convert hCap using 1
  norm_num [mersenneCap, leafCap, fullWeight, boundedWeight, excluded, ratio,
    w7, w13, w103, w367, w733, w823, w4231, w8191, w8461, w16927, w194671, w524287,
    w1685503, w6229471, w16777183, w138657247, w198531583, w797372287, w283904049151,
    w1168953960703, w9087613927423, w150220152141823, w209027057214463, w300475393654783,
    coreWithThreeSuppliers, coreWith209027057214463And300475393654783,
    coreWith209027057214463, coreWith150220152141823, coreWith9087613927423, coreWith1168953960703,
    coreWith283904049151, coreWith797372287, core198, extendedCore, core, doubleCore, largeCasePrimes,
    mersenneExceptions, leafExceptionsWith223138640494591, leafExceptions, Finset.prod_insert,
    Finset.prod_singleton]
  ring

set_option maxRecDepth 10000 in
private theorem mersenne_weights_positive :
    ∀ p ∈ mersenneExceptions, 1 ≤ fullWeight p := by
  intro p hp
  simp only [mersenneExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [fullWeight, boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231,
    w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247,
    w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823,
    w209027057214463, w300475393654783]

set_option maxRecDepth 10000 in
private theorem leaf_weights_positive :
    ∀ p ∈ leafExceptionsWith223138640494591, 1 ≤ fullWeight p := by
  intro p hp
  simp only [leafExceptionsWith223138640494591, leafExceptions, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [fullWeight, boundedWeight, excluded, ratio, w7, w13, w103, w367, w733, w823, w4231,
    w8191, w8461, w16927, w194671, w524287, w1685503, w6229471, w16777183, w138657247,
    w198531583, w797372287, w283904049151, w1168953960703, w9087613927423, w150220152141823,
    w209027057214463, w300475393654783]

set_option maxHeartbeats 5000000 in
/-- The balanced core including 209027057214463, 223138640494591 and 300475393654783
would have abundance strictly below two. -/
theorem impossible_coreWithThreeSuppliers {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e)
    (hCore : coreWithThreeSuppliers ⊆ P) : False := by
  classical
  have hFar {p : ℕ} (hp : p ∈ P) (hout : p ∉ coreWithThreeSuppliers) :
      335995125776383 ≤ p :=
    extra_prime_ge_335995125776383_with_three_suppliers hP E hm heEven hCore hp hout
  have hEx : ∀ p ∈ P, p ∉ fullExcluded := by
    intro p hp hx
    have hlt := (by decide : ∀ r ∈ fullExcluded, r < 335995125776383) p hx
    have hout :=
      Finset.disjoint_left.mp (by decide : Disjoint fullExcluded coreWithThreeSuppliers) hx
    exact (not_lt_of_ge (hFar hp hout)) hlt
  have hC : extendedCore ⊆ P := (by decide : extendedCore ⊆ coreWithThreeSuppliers).trans hCore
  have hm64 := (by decide : 64 ≤ 542).trans (exponent_ge_542 hP E hm hC)
  have hz : Nat.Prime 23 := by norm_num
  obtain ⟨_, _, h5no, _⟩ := setup5 hP hz (by decide) E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ 23 ^ e → c ∈ ({23} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨_, _, F3, _, _, _, _, _⟩ := facts hP hK E
  have hBd : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ fullWeight p ∧ fullWeight p ≤ ratio p :=
    fun p hp => full_weight_bounds (hP p hp).1.two_le (hEx p hp)
  have h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ ({23} : Finset ℕ) → q ∣ p + 1 → c ≤ q) →
      fullWeight c ≠ ratio c →
      (1 + 1 / (c : ℚ)) * fullWeight p ≤ fullWeight c := by
    intro p hp c hc hd _ hne
    by_cases h5 : c = 5
    · subst c
      exact (h5no p hp hd).elim
    by_cases hF : c ∈ fixedSources.image Prod.fst
    · obtain ⟨⟨r, s⟩, hpair, rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨hn, hsrc, hsd, hW⟩ := fixed_sources_certificate (r, s) hpair
      have hEq := F3 r (hP r hc).1 (hP r hc).2 (Finset.notMem_singleton.mpr hn)
        p hp s (hCore hsrc) hd hsd
      rw [hEq]
      exact hW
    by_cases hD : c ∈ distantSources
    · obtain ⟨hlo, hW⟩ := distant_sources_certificate c hD
      exact far_step hlo (source_ge_cutoff hP E hm heEven hCore hD hp hd) (hBd p hp).2 hW
    exact (hne (ordinary_weight (hEx c hc) h5 hF hD)).elim
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK (by positivity) E fullWeight hBd h4
  have hf : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 23 :=
    fun x hx c hc h2 hd => Finset.mem_singleton.mp (hLleaf x hx c hc h2 hd)
  have hβ : ∀ x ∈ L, 1 ≤ fullWeight x ∧ fullWeight x ≤ ratio x := by
    intro x hx
    obtain ⟨h1, h2⟩ := hBd x (hLP hx)
    have hn : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    exact ⟨(le_add_of_nonneg_right hn).trans h1, h2⟩
  have hM : ∏ x ∈ L.filter (fun x => ¬ 23 ∣ x + 1), fullWeight x ≤ mersenneCap := by
    unfold mersenneCap
    apply mersenne_product_above_3000000000000
    · intro x hx
      exact (hP x (hLP (Finset.mem_filter.mp hx).1)).1
    · intro x hx
      obtain ⟨hxL, hnx⟩ := Finset.mem_filter.mp hx
      exact two_pow_of_no_odd_prime (fun c hc h2 hd => hnx (hf x hxL c hc h2 hd ▸ hd))
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact mersenne_weights_positive
    · intro p hp hout
      obtain ⟨hpL, h23⟩ := Finset.mem_filter.mp hp
      have hNo : p ∉ coreWithThreeSuppliers := by
        intro hpC
        have hcases : ∀ r ∈ coreWithThreeSuppliers, r ∈ mersenneExceptions ∨
            ∃ c ∈ insert 23 coreWithThreeSuppliers, c ∣ r + 1 := by decide
        rcases hcases p hpC with h | ⟨c, hc, hd⟩
        · exact hout h
        · rcases Finset.mem_insert.mp hc with rfl | hcC
          · exact h23 hd
          · have hcp := hP c (hCore hcC)
            exact h23 ((hf p hpL c hcp.1 hcp.2 hd) ▸ hd)
      exact (by decide : 3000000000000 ≤ 335995125776383).trans (hFar (hLP hpL) hNo)
  have hZ : ∏ x ∈ L.filter (fun x => 23 ∣ x + 1), fullWeight x ≤ leafCap := by
    unfold leafCap
    apply zleaf_product_finer_above_300475393654784
    · intro x hx
      exact hP x (hLP (Finset.mem_filter.mp hx).1)
    · intro x hx
      obtain ⟨hxL, hxz⟩ := Finset.mem_filter.mp hx
      exact ⟨hxz, hf x hxL⟩
    · intro x hx
      exact hβ x (Finset.mem_filter.mp hx).1
    · exact leaf_weights_positive
    · intro p hp hout
      obtain ⟨hpL, h23⟩ := Finset.mem_filter.mp hp
      have hNo : p ∉ coreWithThreeSuppliers := by
        intro hpC
        have hcases : ∀ r ∈ coreWithThreeSuppliers, 23 ∣ r + 1 →
            r ∈ leafExceptionsWith223138640494591 ∨
            ∃ c ∈ coreWithThreeSuppliers, c ≠ 23 ∧ c ∣ r + 1 := by decide
        rcases hcases p hpC h23 with h | ⟨c, hc, hne, hd⟩
        · exact hout h
        · have hcp := hP c (hCore hc)
          exact hne (hf p hpL c hcp.1 hcp.2 hd)
      exact (by decide : 300475393654784 ≤ 335995125776383).trans (hFar (hLP hpL) hNo)
  have leaf_prod_nonneg (s : Finset ℕ) (hs : s ⊆ L) : 0 ≤ ∏ p ∈ s, fullWeight p :=
    Finset.prod_nonneg fun x hx => zero_le_one.trans (hβ x (hs hx)).1
  have hM0 := (leaf_prod_nonneg _ (Finset.filter_subset _ _)).trans hM
  have hZ0 := (leaf_prod_nonneg _ (Finset.filter_subset _ _)).trans hZ
  have hX : ∏ x ∈ L, fullWeight x ≤ mersenneCap * leafCap := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 23 ∣ x + 1), mul_comm]
    exact mul_le_mul hM hZ (leaf_prod_nonneg _ (Finset.filter_subset _ _)) hM0
  exact table_close (C := mersenneCap) (Z := leafCap) hm64
    (hmain.trans (mul_le_mul_of_nonneg_left hX (by positivity))) (by positivity)
    (kk_le (by decide : 1 ≤ (23 : ℕ)) (le_refl 23) he) hM0 hZ0 (le_refl _) cap_certificate

/-- The original 150220152141823 core is impossible at even exponents at least 32. -/
theorem impossible_balance_of_core150220152141823 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e)
    (hCore : coreWith150220152141823 ⊆ P) : False := by
  have h209 := required_209027057214463_of_150220152141823 hP E hm he heEven hCore
  have h300 := required_300475393654783_of_150220152141823 hP E hm he heEven hCore
  have h223 := required_223138640494591_of_150220152141823 hP E hm he heEven hCore
  exact impossible_coreWithThreeSuppliers hP E hm he heEven
    (Finset.insert_subset h223 (Finset.insert_subset h300 (Finset.insert_subset h209 hCore)))

/-- The core with 150220152141823 cannot occur in a unitary perfect number
with unique repeated odd prime 23, 32 dividing its exponent and m congruent to 2 modulo 4. -/
theorem not_core150220152141823_of_unitary_perfect {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 23)
    (he : n.factorization 23 % 32 = 0) (hm : padicValNat 2 n % 4 = 2) :
    ¬ coreWith150220152141823 ⊆ n.primeFactors := by
  intro hCore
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
    have hodd := (by decide : ∀ r ∈ coreWith150220152141823,
      r ≠ 2 ∧ r ≠ 23) p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hodd.1, hCore hp⟩,
      Finset.notMem_singleton.mpr hodd.2⟩
  exact impossible_balance_of_core150220152141823 hP E hm he32 heEven hCoreP

/-- With the 9087613927423 core, 150220152141823 cannot be a simple prime. -/
theorem excludes_150220152141823_with_9087613927423 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e)
    (hCore : coreWith9087613927423 ⊆ P) : 150220152141823 ∉ P :=
  fun hp => impossible_balance_of_core150220152141823 hP E hm he heEven
    (Finset.insert_subset hp hCore)

/-- After exclusion of 150220152141823 the least additional simple prime has two cases. -/
theorem least_additional_prime_two_cases_of_9087613927423 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e)
    (hCore : coreWith9087613927423 ⊆ P) :
    ∃ p ∈ P, p ∉ coreWith9087613927423 ∧ (p = 209027057214463 ∨ p = 223138640494591) ∧
      ∀ q ∈ P, q ∉ coreWith9087613927423 → p ≤ q := by
  obtain ⟨p, hp, hOut, hCases, hMin⟩ :=
    least_additional_prime_cases_of_9087613927423 hP E hm he heEven hCore
  have hAbsent := excludes_150220152141823_with_9087613927423 hP E hm he heEven hCore
  simp only [Finset.mem_insert, Finset.mem_singleton] at hCases
  exact ⟨p, hp, hOut, hCases.resolve_left (fun heq => hAbsent (heq ▸ hp)), hMin⟩

/-- The only possible simple source of 138657247 below 38451664291238017 in this core. -/
theorem supplier_138657247_gap_with_9087613927423 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 23 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 23 ^ e * ∏ p ∈ P, p)
    (hm : m % 4 = 2) (he : 32 ≤ e) (heEven : 2 ∣ e)
    (hCore : coreWith9087613927423 ⊆ P) {p : ℕ} (hp : p ∈ P) (hd : 138657247 ∣ p + 1) :
    p = 19866615120756223 ∨ 38451664291238017 ≤ p := by
  have hAbsent := excludes_150220152141823_with_9087613927423 hP E hm he heEven hCore
  have hCases := supplier_138657247_cases_with_9087613927423 hP E hm heEven hCore hp hd
  exact hCases.resolve_left (fun heq => hAbsent (heq ▸ hp))

end OMA.Erdos1052Z23With16927And524287
