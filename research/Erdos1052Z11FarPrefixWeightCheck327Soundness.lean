import Erdos1052Z11FarPrefixWeightTraversal327
import Erdos1052Z11FarPrefixRankCoverage361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck327

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361
  (farPrefixAlpha361 farPrefixBeta361 farPrefixGate361)
open OMA.Erdos1052Z11FarPrefixRankData361
  (farPrefixRows361 farPrefixTailCap361 far_prefix_rows_sorted_361)
open OMA.Erdos1052Z11FarPrefixWeightCheck361
  (FarPrefixPath361 farPrefixLeafCheck361 far_prefix_row_mem_choices_361)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts)
open OMA.Erdos1052Z11TenPrefixProducts (extendProducts prefixProducts)

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

private theorem far_prefix_leaf_impossible_327 {prev acc y : ℕ} {R : ℕ × ℕ}
    (hCheck : farPrefixLeafCheck327 prev R acc = true)
    (hCatalogue : y ∈ farNinePrimeList) (hOrder : prev < y)
    (hGate : farPrefixGate361 R 6 y) (hWeight : 362 ≤ acc + padicValNat 2 (y + 1)) : False := by
  have hNeed : 362 - acc ≤ padicValNat 2 (y + 1) := by omega
  have hDvd : (2 : ℕ) ^ (362 - acc) ∣ y + 1 :=
    (pow_dvd_pow 2 hNeed).trans pow_padicValNat_dvd
  rcases Bool.or_eq_true_iff.mp hCheck with hCoarse | hFinite
  · have hPow := Nat.le_of_dvd (Nat.succ_pos y) hDvd
    have hReject : 6 * farPrefixAlpha361 R <
        (farPrefixAlpha361 R - farPrefixBeta361 R) * 2 ^ (362 - acc) :=
      of_decide_eq_true hCoarse
    exact (hReject.trans_le ((Nat.mul_le_mul_left _ hPow).trans hGate.2)).false
  · have hReject : y ≤ prev ∨ 2 * R.2 * y ≤ R.1 * (y + 1) ∨
        6 * farPrefixAlpha361 R < (farPrefixAlpha361 R - farPrefixBeta361 R) * (y + 1) ∨
        ¬ ((2 : ℕ) ^ (362 - acc) ∣ y + 1) :=
      of_decide_eq_true (List.all_eq_true.mp hFinite y hCatalogue)
    rcases hReject with hBadOrder | hBadLower | hBadUpper | hBadWeight
    · exact hOrder.not_ge hBadOrder
    · exact hGate.1.not_ge hBadLower
    · exact hBadUpper.not_ge hGate.2
    · exact hBadWeight hDvd

/-- A checked traversal excludes a path of sufficient weight with its final entry in the catalogue. -/
theorem far_prefix_no_high_weight_of_check_327
    {b k prev acc y : ℕ} {R : ℕ × ℕ} {rows : List (ℕ × ℕ)}
    (hCheck : farPrefixWeightCheck327 b rows.length k prev R acc = true)
    (hSorted : ∀ j, k ≤ j → j < k + rows.length →
      (farPrefixRows361 b j).Pairwise (fun a b => a.1 ≤ b.1))
    (hPath : FarPrefixPath361 b k prev R (padicValNat 2 (y + 1)) rows)
    (hLast : farPrefixGate361 (rows.foldl (fun r row => extendProducts r row.1) R) 6 y)
    (hLastOrder : rows.foldl (fun _ row => row.1) prev < y)
    (hLastCatalogue : y ∈ farNinePrimeList)
    (hHeavy : 362 ≤ acc + (rows.map Prod.snd).sum + padicValNat 2 (y + 1)) : False := by
  induction rows generalizing k prev R acc with
  | nil =>
    exact far_prefix_leaf_impossible_327 hCheck hLastCatalogue hLastOrder hLast (by simpa using hHeavy)
  | cons row rows ih =>
    obtain ⟨hMem, hOrder, hGate, hCap, hTail⟩ := hPath
    have hWeight : 362 ≤ acc + row.2 + farPrefixTailCap361 k row.1 := by
      simp only [List.map_cons, List.sum_cons] at hHeavy
      omega
    have hSorted' : (farPrefixRows361 b k).Pairwise (fun a b => a.1 ≤ b.1) :=
      hSorted k le_rfl (by simp)
    have hChoice := far_prefix_row_mem_choices_361 hSorted' hMem hOrder hGate hWeight
    have hChild := List.all_eq_true.mp hCheck row hChoice
    apply ih hChild (fun j hj hj' => hSorted j (by omega) (by simp; omega)) hTail hLast hLastOrder
    simp only [List.map_cons, List.sum_cons] at hHeavy
    omega

private theorem nine_entries_327 {xs : List ℕ} (hLen : xs.length = 9) :
    ∃ p q r s t u v w y : ℕ, xs = [p, q, r, s, t, u, v, w, y] := by
  obtain (_ | ⟨p, xs⟩) := xs
  · simp at hLen
  obtain (_ | ⟨q, xs⟩) := xs
  · simp at hLen
  obtain (_ | ⟨r, xs⟩) := xs
  · simp at hLen
  obtain (_ | ⟨s, xs⟩) := xs
  · simp at hLen
  obtain (_ | ⟨t, xs⟩) := xs
  · simp at hLen
  obtain (_ | ⟨u, xs⟩) := xs
  · simp at hLen
  obtain (_ | ⟨v, xs⟩) := xs
  · simp at hLen
  obtain (_ | ⟨w, xs⟩) := xs
  · simp at hLen
  obtain (_ | ⟨y, xs⟩) := xs
  · simp at hLen
  have hNil : xs = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hLen; omega)
  subst xs
  exact ⟨p, q, r, s, t, u, v, w, y, rfl⟩

private theorem weight_split_last_327 {xs : List ℕ} {y cap : ℕ}
    (h : ((xs ++ [y]).map (fun x => padicValNat 2 (x + 1))).sum ≤ cap) :
    (xs.map (fun x => padicValNat 2 (x + 1))).sum + padicValNat 2 (y + 1) ≤ cap := by
  simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] using h

/-- The certified traversal bounds the total successor weight of the ordered nine-prime prefix. -/
theorem far_prefix_nine_weight_le_327_of_check {b : ℕ} {xs : List ℕ}
    (hCheck : farPrefixProfileCheck327 b = true) (hb : b ∈ partners)
    (hLen : xs.length = 9) (hOrdered : (0 :: xs).IsChain (· < ·))
    (hRows : ∀ i < 8, (xs[i]!, padicValNat 2 (xs[i]! + 1)) ∈ farPrefixRows361 b (i + 1))
    (hGate : ∀ i < 9, farPrefixGate361 (prefixProducts b (xs.take i)) (14 - i) xs[i]!)
    (hSuffix : ∀ i < 8, ((xs.drop (i + 1)).map (fun x => padicValNat 2 (x + 1))).sum ≤
      farPrefixTailCap361 (i + 1) xs[i]!)
    (hLastCatalogue : xs[8]! ∈ farNinePrimeList) :
    (xs.map (fun x => padicValNat 2 (x + 1))).sum ≤ 327 := by
  obtain ⟨p, q, r, s, t, u, v, w, y, rfl⟩ := nine_entries_327 hLen
  have hChain : 0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y := by
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using hOrdered
  obtain ⟨hOrder0, hOrder1, hOrder2, hOrder3, hOrder4, hOrder5, hOrder6, hOrder7, hOrder8⟩ := hChain
  let weight (x : ℕ) := padicValNat 2 (x + 1)
  let initial := [p, q, r, s, t, u, v, w]
  let rows : List (ℕ × ℕ) := initial.map (fun x => (x, weight x))
  have hPath : FarPrefixPath361 b 1 0 (coreProducts b) (weight y) rows :=
    ⟨hRows 0 (by decide), hOrder0, hGate 0 (by decide),
      weight_split_last_327 (xs := [q, r, s, t, u, v, w]) (hSuffix 0 (by decide)),
      hRows 1 (by decide), hOrder1, hGate 1 (by decide),
      weight_split_last_327 (xs := [r, s, t, u, v, w]) (hSuffix 1 (by decide)),
      hRows 2 (by decide), hOrder2, hGate 2 (by decide),
      weight_split_last_327 (xs := [s, t, u, v, w]) (hSuffix 2 (by decide)),
      hRows 3 (by decide), hOrder3, hGate 3 (by decide),
      weight_split_last_327 (xs := [t, u, v, w]) (hSuffix 3 (by decide)),
      hRows 4 (by decide), hOrder4, hGate 4 (by decide),
      weight_split_last_327 (xs := [u, v, w]) (hSuffix 4 (by decide)),
      hRows 5 (by decide), hOrder5, hGate 5 (by decide),
      weight_split_last_327 (xs := [v, w]) (hSuffix 5 (by decide)),
      hRows 6 (by decide), hOrder6, hGate 6 (by decide),
      weight_split_last_327 (xs := [w]) (hSuffix 6 (by decide)),
      hRows 7 (by decide), hOrder7, hGate 7 (by decide),
      weight_split_last_327 (xs := []) (hSuffix 7 (by decide)),
      trivial⟩
  by_contra! hHeavy
  have hAll : 328 ≤ ((initial ++ [y]).map weight).sum := Nat.succ_le_of_lt hHeavy
  have hSum : (rows.map Prod.snd).sum = (initial.map weight).sum := rfl
  have hTotal : 362 ≤ 34 + (rows.map Prod.snd).sum + weight y := by
    rw [hSum]
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hAll
    omega
  have hSorted : ∀ j, 1 ≤ j → j < 1 + rows.length →
      (farPrefixRows361 b j).Pairwise (fun a b => a.1 ≤ b.1) := by
    intro j hjLo hjHi
    apply far_prefix_rows_sorted_361 hb hjLo
    change j < 9 at hjHi
    omega
  exact far_prefix_no_high_weight_of_check_327 (b := b) (k := 1) (prev := 0) (acc := 34)
    (y := y) (R := coreProducts b) (rows := rows) hCheck hSorted hPath (hGate 8 (by decide))
    hOrder8 hLastCatalogue hTotal

#print axioms far_prefix_no_high_weight_of_check_327
#print axioms far_prefix_nine_weight_le_327_of_check

end OMA.Erdos1052Z11FarPrefixWeightCheck327
