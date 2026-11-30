import Erdos1052Z11NearExactTenSeedCuts
import Erdos1052Z11NearExactTenSixthSupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearExactTenSeedPrefixFeasibility

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearExactTenSeedCuts
  (seededRemainingCutoff minimum_lt_seeded_remaining_cutoff threshold_le_of_extend)
open OMA.Erdos1052Z11NearExactTenSeedWindowBalance (seed_window_feasible_of_balance)
open OMA.Erdos1052Z11NearExactTenCountBalance (raw_products_lt_two_of_balance)
open OMA.Erdos1052Z11NearExactTenSixthSupport (near_prefix_products_data)
open OMA.Erdos1052Z11NearExactTenPrefixCuts (nearPrefixProducts)
open OMA.Erdos1052Z11TenPrefixRanges (lowerThreshold)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts)
open private W from Erdos1052Z11Without240283

set_option maxRecDepth 23000
set_option maxHeartbeats 7000000

private theorem raw_prefix_of_append {b c : ℕ} {xs ys : List ℕ}
    (hRaw : (nearPrefixProducts b c (xs ++ ys)).1 < 2 * (nearPrefixProducts b c (xs ++ ys)).2) :
    (nearPrefixProducts b c xs).1 < 2 * (nearPrefixProducts b c xs).2 ∧
      lowerThreshold (nearPrefixProducts b c xs) ≤ lowerThreshold (nearPrefixProducts b c (xs ++ ys)) := by
  induction ys using List.reverseRecOn with
  | nil =>
      simp only [List.append_nil] at hRaw ⊢
      exact ⟨hRaw,le_rfl⟩
  | append_singleton ys y ih =>
      have hExtend : nearPrefixProducts b c (xs ++ (ys ++ [y])) =
          extendProducts (nearPrefixProducts b c (xs ++ ys)) y := by
        rw [← List.append_assoc]
        simp [nearPrefixProducts, List.foldl_append]
      rw [hExtend] at hRaw ⊢
      have ⟨hBefore,hMono⟩ := threshold_le_of_extend hRaw
      have ⟨hRaw0,hMono0⟩ := ih hBefore
      exact ⟨hRaw0,hMono0.trans hMono⟩

/-- If seven moderate exteriors and two large seed primes remain, each of the first six
minima satisfies the seeded cut with only the moderate primes counted. -/
theorem seeded_prefix_cut_of_balance {m e b c x y : ℕ} {P : Finset ℕ} {xs : List ℕ}
    (hP : ∀ z ∈ P, z.Prime ∧ z ≠ 2)
    (E : (2 ^ m + 1) * (1 + 11 ^ e) * ∏ z ∈ P, (z + 1) =
      2 ^ (m + 1) * 11 ^ e * ∏ z ∈ P, z)
    (hm : 414 ≤ m) (he : 78 ≤ e) (hb : b ∈ partners) (hc : c ∈ closePrimes)
    (hCore : insert c (coreWith2179742219647188991 b) ⊆ P)
    (hLen : xs.length = 7) (hOrder : xs.Pairwise (· < ·))
    (hTail : P \ insert c (coreWith2179742219647188991 b) = xs.toFinset ∪ {x,y})
    (hNoX : x ∉ xs) (hNoY : y ∉ xs) (hxy : x ≠ y)
    (hxFloor : 10 ^ 41 ≤ x) (hyFloor : 10 ^ 39 ≤ y)
    (hThreshold : lowerThreshold (nearPrefixProducts b c (xs.take 6)) ≤ 17 * 10 ^ 28)
    {i : ℕ} (hi : i < 6) :
    xs[i]'(by omega) < seededRemainingCutoff (7 - i) (nearPrefixProducts b c (xs.take i)) := by
  let C := insert c (coreWith2179742219647188991 b)
  let D := C ∪ (xs.take i).toFinset
  let v := xs[i]'(by omega)
  let R := nearPrefixProducts b c (xs.take i)
  let R6 := nearPrefixProducts b c (xs.take 6)
  have hOuter (z : ℕ) (hz : z ∈ xs) : z ∈ P \ C :=
    hTail.symm ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr hz)
  have hInP (j : ℕ) : C ∪ (xs.take j).toFinset ⊆ P :=
    Finset.union_subset hCore (fun z hz =>
      (Finset.mem_sdiff.mp (hOuter z (List.mem_of_mem_take (List.mem_toFinset.mp hz)))).1)
  have hn : xs.Nodup := hOrder.imp (fun h => h.ne)
  obtain ⟨hDen,hW⟩ := near_prefix_products_data hP hb hc hCore (show (xs.take i).Nodup from hn.take)
    (fun z hz => hOuter z (List.mem_of_mem_take hz))
  obtain ⟨hDen6,hW6⟩ := near_prefix_products_data hP hb hc hCore (show (xs.take 6).Nodup from hn.take)
    (fun z hz => hOuter z (List.mem_of_mem_take hz))
  have hRaw6 : R6.1 < 2 * R6.2 := raw_products_lt_two_of_balance hP E (hInP 6) hDen6 hW6
  have hR6 : xs.take 6 = xs.take i ++ (xs.take 6).drop i := by
    calc
      _ = (xs.take 6).take i ++ (xs.take 6).drop i := (List.take_append_drop i _).symm
      _ = _ := by rw [List.take_take, min_eq_left hi.le]
  have hRawAppend :
      (nearPrefixProducts b c (xs.take i ++ (xs.take 6).drop i)).1 <
        2 * (nearPrefixProducts b c (xs.take i ++ (xs.take 6).drop i)).2 := by
    simpa only [← hR6] using hRaw6
  obtain ⟨hRaw,hMono⟩ := raw_prefix_of_append hRawAppend
  have hT : lowerThreshold R ≤ 17 * 10 ^ 28 := by
    rw [← hR6] at hMono
    exact hMono.trans hThreshold
  have hxC : x ∈ P \ C := hTail.symm ▸ Finset.mem_union_right _ (by simp)
  have hyC : y ∈ P \ C := hTail.symm ▸ Finset.mem_union_right _ (by simp)
  have hx : x ∈ P \ D := by
    obtain ⟨hxP,hxNo⟩ := Finset.mem_sdiff.mp hxC
    exact Finset.mem_sdiff.mpr ⟨hxP,fun h => (Finset.mem_union.mp h).elim hxNo
      (fun hTake => hNoX (List.mem_of_mem_take (List.mem_toFinset.mp hTake)))⟩
  have hy : y ∈ P \ insert x D := by
    obtain ⟨hyP,hyNo⟩ := Finset.mem_sdiff.mp hyC
    refine Finset.mem_sdiff.mpr ⟨hyP,fun hp => ?_⟩
    rcases Finset.mem_insert.mp hp with h | h
    · exact hxy h.symm
    · exact (Finset.mem_union.mp h).elim hyNo
        (fun hTake => hNoY (List.mem_of_mem_take (List.mem_toFinset.mp hTake)))
  have hSubset : P \ insert y (insert x D) ⊆ (xs.drop i).toFinset := by
    intro z hz
    obtain ⟨hzP,hzNo⟩ := Finset.mem_sdiff.mp hz
    have hzC : z ∉ C := fun hzC => hzNo (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ hzC)))
    have hzIn : z ∈ xs.toFinset ∪ ({x,y} : Finset ℕ) :=
      hTail ▸ Finset.mem_sdiff.mpr ⟨hzP,hzC⟩
    rcases Finset.mem_union.mp hzIn with hzList | hzSeed
    · have hzAppend : z ∈ xs.take i ++ xs.drop i := by
        rw [List.take_append_drop]
        exact List.mem_toFinset.mp hzList
      rcases List.mem_append.mp hzAppend with hzTake | hzDrop
      · exact (hzNo (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (List.mem_toFinset.mpr hzTake))))).elim
      · exact List.mem_toFinset.mpr hzDrop
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hzSeed
      rcases hzSeed with rfl | rfl
      · exact (hzNo (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).elim
      · exact (hzNo (Finset.mem_insert_self _ _)).elim
  have hCard : (P \ insert y (insert x D)).card ≤ 7 - i := calc
    _ ≤ (xs.drop i).toFinset.card := Finset.card_le_card hSubset
    _ ≤ (xs.drop i).length := List.toFinset_card_le _
    _ = 7 - i := by simp [hLen]
  have hMin (z : ℕ) (hz : z ∈ P \ insert y (insert x D)) : v ≤ z := by
    obtain ⟨j,hj,hzAt⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp (hSubset hz))
    have hIdx : i + j < xs.length := by rw [List.length_drop] at hj; omega
    have hzAt' : xs[i+j] = z := by simpa only [List.getElem_drop] using hzAt
    rcases Nat.eq_zero_or_pos j with rfl | hjPositive
    · simpa only [Nat.add_zero,v] using hzAt'.le
    · exact ((List.pairwise_iff_getElem.mp hOrder i (i+j) (by omega) hIdx (by omega)).le.trans hzAt'.le)
  have hvMem : v ∈ xs := List.getElem_mem _
  have hv : 0 < v := (hP v (Finset.mem_sdiff.mp (hOuter v hvMem)).1).1.pos
  have hFeasible := seed_window_feasible_of_balance hP E hm he (hInP i) hx hy
    hxFloor hyFloor hCard hMin hv hDen hW
  exact minimum_lt_seeded_remaining_cutoff hv (by omega) hRaw hT hFeasible

end OMA.Erdos1052Z11NearExactTenSeedPrefixFeasibility
