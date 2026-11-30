import Erdos1052Z11NearFiveSeedTail

namespace OMA.Erdos1052Z11NearFiveSeedRepresentatives

open scoped BigOperators
open OMA.Erdos1052Z11NearFiveSeedTail (FiveSeedTail)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)

/-- The five representatives and their cofactors in a saturated seed tail. -/
structure FiveSeedRepresentatives (T U : Finset ℕ) (r a b c d f : ℕ) where
  u : ℕ
  v : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  du : ℕ
  dv : ℕ
  dx : ℕ
  dy : ℕ
  dz : ℕ
  u_mem : u ∈ T.erase r \ U
  v_mem : v ∈ T.erase r \ U
  x_mem : x ∈ T.erase r \ U
  y_mem : y ∈ T.erase r \ U
  z_mem : z ∈ T.erase r \ U
  u_eq : a = u * du
  v_eq : b = v * dv
  x_eq : c = x * dx
  y_eq : d = y * dy
  z_eq : f = z * dz
  cofactor_dvd : ∀ w ∈ [du, dv, dx, dy, dz], w ∣ ∏ p ∈ U, p
  cofactor_pos : ∀ w ∈ [du, dv, dx, dy, dz], 0 < w
  eleven_cofactor_prod_dvd : dx * dy * dz ∣ ∏ p ∈ U, p
  tail_sum : ∀ w : ℕ → ℕ, (∑ p ∈ T \ U, w p) = w r + w u + w v + w x + w y + w z
  eleven_coverage : ∀ p ∈ T.erase r \ U, p ∣ [c, d, f].prod → p = x ∨ p = y ∨ p = z

private theorem representatives_nodup {T : Finset ℕ} {blocks : List (ℕ × ℕ)}
    (hPrime : ∀ p ∈ T, p.Prime)
    (hSupport : ∀ row ∈ blocks, row.1 ∈ T ∧ row.1 ∣ row.2)
    (hDvd : (blocks.map Prod.snd).prod ∣ ∏ p ∈ T, p) :
    (blocks.map Prod.fst).Nodup := by
  induction blocks with
  | nil => simp
  | cons row rest ih =>
    have hRow := hSupport row List.mem_cons_self
    have hParts : row.2 * (rest.map Prod.snd).prod ∣ ∏ p ∈ T, p := by
      simpa only [List.map_cons, List.prod_cons] using hDvd
    have hCoprime := coprime_of_mul_dvd_prime_product hPrime hParts
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,
      ih (fun next hNext => hSupport next (List.mem_cons_of_mem _ hNext))
        ((dvd_mul_left (rest.map Prod.snd).prod row.2).trans hParts)⟩
    intro hRepeated
    obtain ⟨next, hNext, hEqual⟩ := List.mem_map.mp hRepeated
    have hNextDvd : next.1 ∣ (rest.map Prod.snd).prod :=
      (hSupport next (List.mem_cons_of_mem _ hNext)).2.trans
        (List.dvd_prod (List.mem_map.mpr ⟨next, hNext, rfl⟩))
    exact ((hPrime row.1 hRow.1).coprime_iff_not_dvd.mp
      (hCoprime.coprime_dvd_left hRow.2)) (hEqual ▸ hNextDvd)

/-- A split into two binary blocks and three eleven blocks determines all
six tail places and the joint divisibility of the three eleven cofactors. -/
theorem five_seed_representatives {T U : Finset ℕ} {m e r a b c d f : ℕ}
    (hTail : FiveSeedTail T U m e r [a, b] [c, d, f])
    (hPrime : ∀ p ∈ T, p.Prime)
    (hDvd : ([a, b] ++ [c, d, f]).prod ∣ ∏ p ∈ T, p) :
    Nonempty (FiveSeedRepresentatives T U r a b c d f) := by
  let S := T.erase r \ U
  have hTailInT (p : ℕ) (hp : p ∈ S) : p ∈ T :=
    Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1
  obtain ⟨u, hu, hua, haSupport, _⟩ := hTail.block_support a (by simp)
  obtain ⟨v, hv, hvb, hbSupport, _⟩ := hTail.block_support b (by simp)
  obtain ⟨x, hx, hxc, hcSupport, hxUnique⟩ := hTail.block_support c (by simp)
  obtain ⟨y, hy, hyd, hdSupport, hyUnique⟩ := hTail.block_support d (by simp)
  obtain ⟨z, hz, hzf, hfSupport, hzUnique⟩ := hTail.block_support f (by simp)
  let blocks := [(u, a), (v, b), (x, c), (y, d), (z, f)]
  have hSupport (row : ℕ × ℕ) (hRow : row ∈ blocks) : row.1 ∈ S ∧ row.1 ∣ row.2 := by
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hu, hua⟩
    · exact ⟨hv, hvb⟩
    · exact ⟨hx, hxc⟩
    · exact ⟨hy, hyd⟩
    · exact ⟨hz, hzf⟩
  have hNodup : ([u, v, x, y, z] : List ℕ).Nodup :=
    representatives_nodup (blocks := blocks) hPrime
      (fun row hr => ⟨hTailInT row.1 (hSupport row hr).1, (hSupport row hr).2⟩) hDvd
  have hRepMem {p : ℕ} (hp : p ∈ [u, v, x, y, z]) : p ∈ S := by
    change p ∈ blocks.map Prod.fst at hp
    obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hp
    exact (hSupport row hRow).1
  have hrFresh : r ∉ [u, v, x, y, z] := fun hr =>
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hRepMem hr)).1).1 rfl
  let tail := [r, u, v, x, y, z]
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
    exact Nat.le_refl 6
  have hTailSum (w : ℕ → ℕ) :
      (∑ p ∈ T \ U, w p) = w r + w u + w v + w x + w y + w z := by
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
  obtain ⟨dz, hzEq, hdz⟩ := cofactor hz hzf hfSupport
  have hCofactors (w : ℕ) (hw : w ∈ [du, dv, dx, dy, dz]) : w ∣ ∏ p ∈ U, p := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact hdu
    · exact hdv
    · exact hdx
    · exact hdy
    · exact hdz
  have hPrefixPos : 0 < ∏ p ∈ U, p :=
    Finset.prod_pos fun p hp => (hPrime p (hTail.prefix_subset hp)).pos
  have hElevenDvd : c * d * f ∣ ∏ p ∈ T, p := by
    have hRight : [c, d, f].prod ∣ ([a, b] ++ [c, d, f]).prod := by
      rw [List.prod_append]
      exact dvd_mul_left _ _
    simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hRight.trans hDvd
  have hCD : c * d ∣ ∏ p ∈ T, p := (dvd_mul_right (c * d) f).trans hElevenDvd
  have hdxC : dx ∣ c := hxEq.symm ▸ dvd_mul_left dx x
  have hdyD : dy ∣ d := hyEq.symm ▸ dvd_mul_left dy y
  have hdzF : dz ∣ f := hzEq.symm ▸ dvd_mul_left dz z
  have hCDCop : dx.Coprime dy :=
    ((coprime_of_mul_dvd_prime_product hPrime hCD).coprime_dvd_left hdxC).coprime_dvd_right hdyD
  have hElevenCop : (dx * dy).Coprime dz :=
    ((coprime_of_mul_dvd_prime_product hPrime hElevenDvd).coprime_dvd_left
      (Nat.mul_dvd_mul hdxC hdyD)).coprime_dvd_right hdzF
  have hElevenCofactors : dx * dy * dz ∣ ∏ p ∈ U, p :=
    hElevenCop.mul_dvd_of_dvd_of_dvd (hCDCop.mul_dvd_of_dvd_of_dvd hdx hdy) hdz
  have hElevenCoverage (p : ℕ) (hp : p ∈ S) (hpDvd : p ∣ [c, d, f].prod) :
      p = x ∨ p = y ∨ p = z := by
    have hpPrime := hPrime p (hTailInT p hp)
    simp only [List.prod_cons, List.prod_nil, mul_one] at hpDvd
    rcases hpPrime.dvd_mul.mp hpDvd with hpc | hpdf
    · exact Or.inl (hxUnique p hp hpc)
    · rcases hpPrime.dvd_mul.mp hpdf with hpd | hpf
      · exact Or.inr (Or.inl (hyUnique p hp hpd))
      · exact Or.inr (Or.inr (hzUnique p hp hpf))
  exact ⟨{
    u := u, v := v, x := x, y := y, z := z
    du := du, dv := dv, dx := dx, dy := dy, dz := dz
    u_mem := hu, v_mem := hv, x_mem := hx, y_mem := hy, z_mem := hz
    u_eq := huEq, v_eq := hvEq, x_eq := hxEq, y_eq := hyEq, z_eq := hzEq
    cofactor_dvd := hCofactors
    cofactor_pos := fun w hw => Nat.pos_of_dvd_of_pos (hCofactors w hw) hPrefixPos
    eleven_cofactor_prod_dvd := hElevenCofactors
    tail_sum := hTailSum
    eleven_coverage := hElevenCoverage }⟩

#print axioms FiveSeedRepresentatives
#print axioms five_seed_representatives

end OMA.Erdos1052Z11NearFiveSeedRepresentatives
