import Erdos1052Z11SaturatedBlockOutsideFactors
import Erdos1052Z11NearFiveSeedRepresentatives
import Erdos1052Z11FiveLargeBinarySupport
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SixLargeBinaryAnchors

open scoped BigOperators
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open OMA.Erdos1052Z11SeparateListFactorsOutsidePrefix (separate_list_factors_outside_prefix)
open OMA.Erdos1052Z11SaturatedBlockOutsideFactors (saturated_block_outside_factor)
open private representatives_nodup from Erdos1052Z11NearFiveSeedRepresentatives

set_option exponentiation.threshold 1024

/-- Four blocks of the binary seed fill the four large positions other
than the two prescribed primes that avoid the seed. -/
theorem six_large_binary_anchors {T : Finset ℕ} {r y A B C D : ℕ}
    (hPrime : ∀ p ∈ T, p.Prime)
    (hCount : (T.filter (fun p => 10 ^ 45 < p)).card ≤ 6)
    (hSmall : (∏ p ∈ T.filter (fun p => p ≤ 10 ^ 45), p) ≤ 10 ^ 361)
    (hrG : r ∈ T.filter (fun p => 10 ^ 45 < p))
    (hyG : y ∈ T.filter (fun p => 10 ^ 45 < p)) (hry : r ≠ y)
    (hrNoX : ¬ r ∣ (A * B) * (C * D)) (hyNoX : ¬ y ∣ (A * B) * (C * D))
    (hX : (A * B) * (C * D) ∣ ∏ p ∈ T, p)
    (hA : 10 ^ 751 < A) (hB : 10 ^ 751 < B) (hC : 10 ^ 751 < C) (hD : 10 ^ 751 < D) :
    let G := T.filter (fun p => 10 ^ 45 < p)
    ∃ a b c d : ℕ, [r, y, a, b, c, d].Nodup ∧ G = {r, y, a, b, c, d} ∧
      a ∣ A ∧ b ∣ B ∧ c ∣ C ∧ d ∣ D ∧ C ≤ 10 ^ 361 * c ∧ D ≤ 10 ^ 361 * d ∧
      a * b ∣ A * B := by
  let S := T.filter (fun p => p ≤ 10 ^ 45)
  let G := T.filter (fun p => 10 ^ 45 < p)
  let R : Finset ℕ := {r, y}
  let W := T \ R
  let X := (A * B) * (C * D)
  let blocks := [A, B, C, D]
  change G.card ≤ 6 at hCount
  change (∏ p ∈ S, p) ≤ 10 ^ 361 at hSmall
  change ¬ r ∣ X at hrNoX
  change ¬ y ∣ X at hyNoX
  change X ∣ ∏ p ∈ T, p at hX
  change ∃ a b c d : ℕ, [r, y, a, b, c, d].Nodup ∧ G = {r, y, a, b, c, d} ∧
    a ∣ A ∧ b ∣ B ∧ c ∣ C ∧ d ∣ D ∧ C ≤ 10 ^ 361 * c ∧ D ≤ 10 ^ 361 * d ∧
    a * b ∣ A * B
  have hRG : R ⊆ G :=
    Finset.insert_subset hrG (Finset.singleton_subset_iff.mpr hyG)
  have hSW : S ⊆ W := by
    intro p hp
    obtain ⟨hpT, hpSmall⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_sdiff.mpr ⟨hpT, fun hpR => ?_⟩
    exact hpSmall.not_gt (Finset.mem_filter.mp (hRG hpR)).2
  have hWPrime (p : ℕ) (hp : p ∈ W) : p.Prime :=
    hPrime p (Finset.mem_sdiff.mp hp).1
  have hXSupport : T.filter (fun p => p ∣ X) ⊆ W := by
    intro p hp
    obtain ⟨hpT, hpX⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_sdiff.mpr ⟨hpT, fun hpR => ?_⟩
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hpR
    rcases hpR with rfl | rfl
    · exact hrNoX hpX
    · exact hyNoX hpX
  have hXRest : X ∣ ∏ p ∈ W, p := by
    rw [← prime_divisor_filter_product_eq hPrime hX]
    exact Finset.prod_dvd_prod_of_subset _ _ id hXSupport
  have hBlocksDvd : blocks.prod ∣ ∏ p ∈ W, p := by
    simpa only [blocks, X, List.prod_cons, List.prod_nil, Nat.mul_one, Nat.mul_assoc] using hXRest
  have hExponent : (10 : ℕ) ^ 361 ≤ 10 ^ 751 := by decide +kernel
  have hBlocksLarge (M : ℕ) (hM : M ∈ blocks) : (∏ p ∈ S, p) < M := by
    simp only [blocks, List.mem_cons, List.not_mem_nil, or_false] at hM
    apply (hSmall.trans hExponent).trans_lt
    rcases hM with rfl | rfl | rfl | rfl
    · exact hA
    · exact hB
    · exact hC
    · exact hD
  have hOutside : W \ S = G \ R := by
    ext p
    simp only [W, G, S, Finset.mem_sdiff, Finset.mem_filter, not_and, not_le]
    tauto
  have hRCard : R.card = 2 := Finset.card_pair_eq_two_iff.mpr hry
  have hOutsideUpper : (W \ S).card ≤ 4 := by
    rw [hOutside, Finset.card_sdiff_of_subset hRG, hRCard]
    omega
  obtain ⟨V, hV, hVCard, _⟩ :=
    separate_list_factors_outside_prefix hSW hWPrime hBlocksDvd hBlocksLarge
  have hOutsideCard : (W \ S).card = blocks.length := by
    have hLower := Finset.card_le_card hV
    have hLen : blocks.length = 4 := rfl
    omega
  obtain ⟨a, ha, haA, _, _⟩ :=
    saturated_block_outside_factor hSW hWPrime hOutsideCard hBlocksDvd hBlocksLarge
      (a := A) (by simp [blocks])
  obtain ⟨b, hb, hbB, _, _⟩ :=
    saturated_block_outside_factor hSW hWPrime hOutsideCard hBlocksDvd hBlocksLarge
      (a := B) (by simp [blocks])
  obtain ⟨c, hc, hcC, hCofactor, _⟩ :=
    saturated_block_outside_factor hSW hWPrime hOutsideCard hBlocksDvd hBlocksLarge
      (a := C) (by simp [blocks])
  obtain ⟨d, hd, hdD, hDcofactor, _⟩ :=
    saturated_block_outside_factor hSW hWPrime hOutsideCard hBlocksDvd hBlocksLarge
      (a := D) (by simp [blocks])
  let rows := [(a, A), (b, B), (c, C), (d, D)]
  let anchors := [a, b, c, d]
  have hRow (row : ℕ × ℕ) (hRow : row ∈ rows) : row.1 ∈ W \ S ∧ row.1 ∣ row.2 := by
    simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hRow
    rcases hRow with rfl | rfl | rfl | rfl
    · exact ⟨ha, haA⟩
    · exact ⟨hb, hbB⟩
    · exact ⟨hc, hcC⟩
    · exact ⟨hd, hdD⟩
  have hAnchorsNodup : anchors.Nodup := representatives_nodup (blocks := rows) hWPrime
    (fun row hp => ⟨(Finset.mem_sdiff.mp (hRow row hp).1).1, (hRow row hp).2⟩) hBlocksDvd
  have hAnchorMem {p : ℕ} (hp : p ∈ anchors) : p ∈ W \ S := by
    change p ∈ rows.map Prod.fst at hp
    obtain ⟨row, hMem, rfl⟩ := List.mem_map.mp hp
    exact (hRow row hMem).1
  have hAvoidAnchors {p : ℕ} (hp : p ∈ R) : p ∉ anchors := fun hMem =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hAnchorMem hMem)).1).2 hp
  have hrFresh : r ∉ y :: anchors := by
    simp only [List.mem_cons, not_or]
    exact ⟨hry, hAvoidAnchors (by simp [R])⟩
  let tail := r :: y :: anchors
  have hNodup : tail.Nodup :=
    List.nodup_cons.mpr ⟨hrFresh, List.nodup_cons.mpr ⟨hAvoidAnchors (by simp [R]), hAnchorsNodup⟩⟩
  have hTailSubset : tail.toFinset ⊆ G := by
    intro p hp
    simp only [tail, List.mem_toFinset, List.mem_cons] at hp
    rcases hp with rfl | rfl | hp
    · exact hrG
    · exact hyG
    · have hpOut : p ∈ G \ R := hOutside ▸ hAnchorMem hp
      exact (Finset.mem_sdiff.mp hpOut).1
  have hTailCard : tail.toFinset.card = 6 := List.toFinset_card_of_nodup hNodup
  have hTailCover : tail.toFinset = G := by
    apply Finset.eq_of_subset_of_card_le hTailSubset
    rwa [hTailCard]
  have hG : G = {r, y, a, b, c, d} := by
    rw [← hTailCover]
    ext p
    simp only [tail, anchors, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false,
      Finset.mem_insert, Finset.mem_singleton]
  have hSmallPos : 0 < ∏ p ∈ S, p :=
    Finset.prod_pos fun p hp => (hWPrime p (hSW hp)).pos
  have block_bound {M p : ℕ} (hp : p ∈ W \ S) (hDiv : M ∣ p * ∏ q ∈ S, q) :
      M ≤ 10 ^ 361 * p := calc
    _ ≤ p * ∏ q ∈ S, q :=
      Nat.le_of_dvd (Nat.mul_pos (hWPrime p (Finset.mem_sdiff.mp hp).1).pos hSmallPos) hDiv
    _ ≤ p * 10 ^ 361 := Nat.mul_le_mul_left p hSmall
    _ = _ := Nat.mul_comm p _
  exact ⟨a, b, c, d, hNodup, hG, haA, hbB, hcC, hdD, block_bound hc hCofactor,
    block_bound hd hDcofactor, Nat.mul_dvd_mul haA hbB⟩

#print axioms six_large_binary_anchors

end OMA.Erdos1052Z11SixLargeBinaryAnchors
