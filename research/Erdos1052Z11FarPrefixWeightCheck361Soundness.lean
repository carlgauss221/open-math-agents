import Erdos1052Z11FarPrefixWeightTraversal361
import Erdos1052Z11FarPrefixRankCoverage361

namespace OMA.Erdos1052Z11FarPrefixWeightCheck361

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11FarPrefixRankData361 (farPrefixRows361 farPrefixTailCap361)
open OMA.Erdos1052Z11FarPrefixAbundanceGate361 (farPrefixGate361)
open OMA.Erdos1052Z11TenPrefixProducts (prefixProducts)

open OMA.Erdos1052Z11FarPrefixRankData361 (far_prefix_rows_sorted_361)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts)

set_option maxRecDepth 14000
set_option maxHeartbeats 10000000

private theorem nine_entries_361 {xs : List ℕ} (hLen : xs.length = 9) :
    ∃ p q r s t u v w y : ℕ, xs = [p,q,r,s,t,u,v,w,y] := by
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
  exact ⟨p,q,r,s,t,u,v,w,y,rfl⟩

private theorem weight_split_last_361 {xs : List ℕ} {y cap : ℕ}
    (h : ((xs ++ [y]).map (fun x => padicValNat 2 (x + 1))).sum ≤ cap) :
    (xs.map (fun x => padicValNat 2 (x + 1))).sum + padicValNat 2 (y + 1) ≤ cap := by
  simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] using h

theorem far_prefix_nine_weight_le_361_of_check {b : ℕ} {xs : List ℕ}
    (hCheck : farPrefixProfileCheck361 b = true) (hb : b ∈ partners)
    (hLen : xs.length = 9) (hOrdered : (0 :: xs).IsChain (· < ·))
    (hRows : ∀ i < 8, (xs[i]!, padicValNat 2 (xs[i]! + 1)) ∈ farPrefixRows361 b (i + 1))
    (hGate : ∀ i < 9, farPrefixGate361 (prefixProducts b (xs.take i)) (14 - i) xs[i]!)
    (hSuffix : ∀ i < 8, ((xs.drop (i + 1)).map (fun x => padicValNat 2 (x + 1))).sum ≤
      farPrefixTailCap361 (i + 1) xs[i]!) :
    (xs.map (fun x => padicValNat 2 (x + 1))).sum ≤ 361 := by
  obtain ⟨p,q,r,s,t,u,v,w,y,rfl⟩ := nine_entries_361 hLen
  have hChain : 0 < p ∧ p < q ∧ q < r ∧ r < s ∧ s < t ∧ t < u ∧ u < v ∧ v < w ∧ w < y := by
    simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using hOrdered
  obtain ⟨hOrder0,hOrder1,hOrder2,hOrder3,hOrder4,hOrder5,hOrder6,hOrder7, _⟩ := hChain
  let rows : List (ℕ × ℕ) := [(p, padicValNat 2 (p + 1)), (q, padicValNat 2 (q + 1)), (r, padicValNat 2 (r + 1)), (s, padicValNat 2 (s + 1)), (t, padicValNat 2 (t + 1)), (u, padicValNat 2 (u + 1)), (v, padicValNat 2 (v + 1)), (w, padicValNat 2 (w + 1))]
  have hPath : FarPrefixPath361 b 1 0 (coreProducts b) (padicValNat 2 (y + 1)) rows :=
    ⟨hRows 0 (by decide), hOrder0, hGate 0 (by decide),
      weight_split_last_361 (xs := [q, r, s, t, u, v, w]) (hSuffix 0 (by decide)),
      hRows 1 (by decide), hOrder1, hGate 1 (by decide),
      weight_split_last_361 (xs := [r, s, t, u, v, w]) (hSuffix 1 (by decide)),
      hRows 2 (by decide), hOrder2, hGate 2 (by decide),
      weight_split_last_361 (xs := [s, t, u, v, w]) (hSuffix 2 (by decide)),
      hRows 3 (by decide), hOrder3, hGate 3 (by decide),
      weight_split_last_361 (xs := [t, u, v, w]) (hSuffix 3 (by decide)),
      hRows 4 (by decide), hOrder4, hGate 4 (by decide),
      weight_split_last_361 (xs := [u, v, w]) (hSuffix 4 (by decide)),
      hRows 5 (by decide), hOrder5, hGate 5 (by decide),
      weight_split_last_361 (xs := [v, w]) (hSuffix 5 (by decide)),
      hRows 6 (by decide), hOrder6, hGate 6 (by decide),
      weight_split_last_361 (xs := [w]) (hSuffix 6 (by decide)),
      hRows 7 (by decide), hOrder7, hGate 7 (by decide),
      weight_split_last_361 (xs := []) (hSuffix 7 (by decide)),
      trivial⟩
  by_contra! hHeavy
  have hAll : 362 ≤ (([p,q,r,s,t,u,v,w] ++ [y]).map (fun x => padicValNat 2 (x + 1))).sum :=
    Nat.succ_le_of_lt hHeavy
  have hSum : (rows.map Prod.snd).sum =
      ([p,q,r,s,t,u,v,w].map (fun x => padicValNat 2 (x + 1))).sum := rfl
  have hTotal : 362 ≤ 0 + (rows.map Prod.snd).sum + padicValNat 2 (y + 1) := by
    rw [zero_add, hSum]
    simpa only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] using hAll
  have hSorted : ∀ j, 1 ≤ j → j < 1 + rows.length →
      (farPrefixRows361 b j).Pairwise (fun a b => a.1 ≤ b.1) := by
    intro j hjLo hjHi
    apply far_prefix_rows_sorted_361 hb hjLo
    change j < 9 at hjHi
    omega
  exact far_prefix_no_high_weight_of_check_361 (b := b) (k := 1) (prev := 0) (acc := 0)
    (y := y) (R := coreProducts b) (rows := rows) hCheck hSorted hPath (hGate 8 (by decide)) hTotal

#print axioms far_prefix_nine_weight_le_361_of_check

end OMA.Erdos1052Z11FarPrefixWeightCheck361
