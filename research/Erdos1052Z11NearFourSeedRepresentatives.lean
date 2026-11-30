import Erdos1052Z11NearFourSeedTail
import Erdos1052Z11NearFiveSeedRepresentatives
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearFourSeedRepresentatives

open scoped BigOperators
open OMA.Erdos1052Z11NearFourSeedTail (NearFourSeedTail)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open private representatives_nodup from Erdos1052Z11NearFiveSeedRepresentatives

/-- The four representatives and their cofactors in a saturated seed tail. -/
structure FourSeedRepresentatives (T U : Finset ℕ) (r a b c d : ℕ) where
  u : ℕ
  v : ℕ
  x : ℕ
  y : ℕ
  du : ℕ
  dv : ℕ
  dx : ℕ
  dy : ℕ
  u_mem : u ∈ T.erase r \ U
  v_mem : v ∈ T.erase r \ U
  x_mem : x ∈ T.erase r \ U
  y_mem : y ∈ T.erase r \ U
  u_eq : a = u * du
  v_eq : b = v * dv
  x_eq : c = x * dx
  y_eq : d = y * dy
  cofactor_dvd : ∀ w ∈ [du, dv, dx, dy], w ∣ ∏ p ∈ U, p
  cofactor_pos : ∀ w ∈ [du, dv, dx, dy], 0 < w
  eleven_cofactor_prod_dvd : dx * dy ∣ ∏ p ∈ U, p
  tail_set : T \ U = {r, u, v, x, y}
  tail_sum : ∀ w : ℕ → ℕ, (∑ p ∈ T \ U, w p) = w r + w u + w v + w x + w y

/-- Two blocks of each seed determine the five members of the tail and the
joint divisibility of the eleven cofactors. -/
theorem four_seed_representatives {T U : Finset ℕ} {m e r a b c d : ℕ}
    (hTail : NearFourSeedTail T U m e r [a, b] [c, d])
    (hPrime : ∀ p ∈ T, p.Prime)
    (hDvd : ([a, b] ++ [c, d]).prod ∣ ∏ p ∈ T, p) :
    Nonempty (FourSeedRepresentatives T U r a b c d) := by
  let S := T.erase r \ U
  have hTailInT (p : ℕ) (hp : p ∈ S) : p ∈ T :=
    Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1
  obtain ⟨u, hu, hua, haSupport, _⟩ := hTail.block_support a (by simp)
  obtain ⟨v, hv, hvb, hbSupport, _⟩ := hTail.block_support b (by simp)
  obtain ⟨x, hx, hxc, hcSupport, _⟩ := hTail.block_support c (by simp)
  obtain ⟨y, hy, hyd, hdSupport, _⟩ := hTail.block_support d (by simp)
  let blocks := [(u, a), (v, b), (x, c), (y, d)]
  have hSupport (row : ℕ × ℕ) (hRow : row ∈ blocks) : row.1 ∈ S ∧ row.1 ∣ row.2 := by
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    · exact ⟨hu, hua⟩
    · exact ⟨hv, hvb⟩
    · exact ⟨hx, hxc⟩
    · exact ⟨hy, hyd⟩
  have hNodup : ([u, v, x, y] : List ℕ).Nodup :=
    representatives_nodup (blocks := blocks) hPrime
      (fun row hr => ⟨hTailInT row.1 (hSupport row hr).1, (hSupport row hr).2⟩) hDvd
  have hRepMem {p : ℕ} (hp : p ∈ [u, v, x, y]) : p ∈ S := by
    change p ∈ blocks.map Prod.fst at hp
    obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hp
    exact (hSupport row hRow).1
  have hrFresh : r ∉ [u, v, x, y] := fun hr =>
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hRepMem hr)).1).1 rfl
  let tail := [r, u, v, x, y]
  have hTailNodup : tail.Nodup := List.nodup_cons.mpr ⟨hrFresh, hNodup⟩
  have hTailSub : tail.toFinset ⊆ T \ U := by
    intro p hp
    rcases List.mem_cons.mp (List.mem_toFinset.mp hp) with rfl | hp
    · exact hTail.nonseed_mem
    · have hpS := hRepMem hp
      exact Finset.mem_sdiff.mpr ⟨hTailInT p hpS, (Finset.mem_sdiff.mp hpS).2⟩
  have hTailCover : tail.toFinset = T \ U := by
    apply Finset.eq_of_subset_of_card_le hTailSub
    rw [hTail.tail_card, List.toFinset_card_of_nodup hTailNodup]
    exact Nat.le_refl 5
  have hTailSet : T \ U = {r, u, v, x, y} := by
    rw [← hTailCover]
    ext p
    simp only [tail, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
  have hTailSum (w : ℕ → ℕ) :
      (∑ p ∈ T \ U, w p) = w r + w u + w v + w x + w y := by
    rw [← hTailCover, List.sum_toFinset _ hTailNodup]
    simp only [tail, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc]
  have cofactor {p k : ℕ} (hp : p ∈ S) (hpk : p ∣ k) (hk : k ∣ p * (∏ q ∈ U, q)) :
      ∃ co, k = p * co ∧ co ∣ ∏ q ∈ U, q := by
    obtain ⟨co, hEq⟩ := hpk
    refine ⟨co, hEq, Nat.dvd_of_mul_dvd_mul_left (hPrime p (hTailInT p hp)).pos ?_⟩
    rwa [← hEq]
  obtain ⟨du, huEq, hdu⟩ := cofactor hu hua haSupport
  obtain ⟨dv, hvEq, hdv⟩ := cofactor hv hvb hbSupport
  obtain ⟨dx, hxEq, hdx⟩ := cofactor hx hxc hcSupport
  obtain ⟨dy, hyEq, hdy⟩ := cofactor hy hyd hdSupport
  have hCofactors (w : ℕ) (hw : w ∈ [du, dv, dx, dy]) : w ∣ ∏ p ∈ U, p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact hdu
    · exact hdv
    · exact hdx
    · exact hdy
  have hPrefixPos : 0 < ∏ p ∈ U, p :=
    Finset.prod_pos fun p hp => (hPrime p (hTail.prefix_subset hp)).pos
  have hElevenDvd : c * d ∣ ∏ p ∈ T, p := by
    have hRight : [c, d].prod ∣ ([a, b] ++ [c, d]).prod := by
      rw [List.prod_append]
      exact dvd_mul_left _ _
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hRight.trans hDvd
  have hdxC : dx ∣ c := hxEq.symm ▸ dvd_mul_left dx x
  have hdyD : dy ∣ d := hyEq.symm ▸ dvd_mul_left dy y
  have hElevenCop : dx.Coprime dy :=
    ((coprime_of_mul_dvd_prime_product hPrime hElevenDvd).coprime_dvd_left hdxC).coprime_dvd_right hdyD
  exact ⟨{
    u := u, v := v, x := x, y := y
    du := du, dv := dv, dx := dx, dy := dy
    u_mem := hu, v_mem := hv, x_mem := hx, y_mem := hy
    u_eq := huEq, v_eq := hvEq, x_eq := hxEq, y_eq := hyEq
    cofactor_dvd := hCofactors
    cofactor_pos := fun w hw => Nat.pos_of_dvd_of_pos (hCofactors w hw) hPrefixPos
    eleven_cofactor_prod_dvd := hElevenCop.mul_dvd_of_dvd_of_dvd hdx hdy
    tail_set := hTailSet
    tail_sum := hTailSum }⟩

#print axioms FourSeedRepresentatives
#print axioms four_seed_representatives

end OMA.Erdos1052Z11NearFourSeedRepresentatives
