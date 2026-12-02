import Erdos1052Z11UnlinkedSophieBlockCounts
import Erdos1052Z11ThreeSophieExponents
import Erdos1052Z11SmallBinarySupportAtThreeExponents
import Erdos1052Z11BinarySuccessorFreeSupport
import Erdos1052Z11SophieBudgetFromSupports
import Erdos1052Z11Core45SixLargeTwoNonseedLinks
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11SophieSourceBudget

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991 floor_and_cases_of_balance)
open OMA.Erdos1052Z11Core45SixLargeTwoNonseedLinks
  (core45_six_large_two_nonseed_links_of_binary_support)
open OMA.Erdos1052Z11Core45SixLargeAtTwentyBounds (core45_six_large_at_twenty_bounds)
open OMA.Erdos1052Z11SixLargeAtTwentyExponents (core45_far_six_large_at_twenty_small_product)
open OMA.Erdos1052Z11ExteriorSeedFactors (core45_seed_quotients_dvd_exterior)
open OMA.Erdos1052Z11ExteriorSeedQuotients (coprime_of_mul_dvd_prime_product)
open OMA.Erdos1052Z11FiveLargeBinarySupport (prime_divisor_filter_product_eq)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45
open private free free_data from Erdos1052Z11Core45FarSieveData
open private ordinary_product_budget from Erdos1052Z11SophieBudgetFromSupports

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1200

private theorem block_support_split {H : Finset ℕ} {A D X : ℕ}
    (hPrime : ∀ x ∈ H, x.Prime) (hProd : A * D = X) (hCoprime : Nat.Coprime A D) :
    let U := H.filter (fun x => x ∣ A)
    let V := H.filter (fun x => x ∣ D)
    H.filter (fun x => x ∣ X) = U ∪ V ∧ Disjoint U V := by
  intro U V
  constructor
  · ext x
    simp only [U, V, Finset.mem_filter, Finset.mem_union, ← hProd]
    by_cases hx : x ∈ H
    · simpa only [hx, true_and] using (hPrime x hx).dvd_mul
    · simp only [hx, false_and, or_self]
  · refine Finset.disjoint_left.mpr fun x hxU hxV => ?_
    obtain ⟨hxH, hxA⟩ := Finset.mem_filter.mp hxU
    have hxD := (Finset.mem_filter.mp hxV).2
    exact (hPrime x hxH).not_dvd_one (hCoprime.gcd_eq_one ▸ Nat.dvd_gcd hxA hxD)

/-- If the binary supplier lies in the block with two large primes, the
other block forces a smaller exponent and contains most small binary
factors. In the far profile it contains all small binary factors. -/
theorem core45_binary_link_in_double_sophie_block_at_twenty {n b p q : ℕ} (negative : Bool)
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n ↔ x = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hmCases : padicValNat 2 n = 5314 ∨ padicValNat 2 n = 5318 ∨ padicValNat 2 n = 7522) :
    let P := (n.primeFactors.erase 2).filter (fun x => ¬ x ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let S := T.filter (fun x => x ≤ 10 ^ 45)
    let G := T.filter (fun x => 10 ^ 45 < x)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let X := (2 ^ m + 1) / 5
    let B := G.filter (fun x => x ∣ X)
    let N := G.filter (fun x => ¬ x ∣ 2 ^ m + 1 ∧ ¬ x ∣ 1 + 11 ^ e)
    let L := S.filter (fun x => x ∣ X)
    let I := S.filter (fun x => x ∣ block m (!negative))
    T.card ≤ 20 → G.card = 6 → B.card = 3 → N.card = 2 →
      p ∈ B → q ∈ N → q ∣ p + 1 → p ∣ block m negative →
      (B.filter (fun x => x ∣ block m negative)).card = 2 →
      (m = 5314 ∨ m = 5318) ∧ 3 ≤ I.card ∧ L.card - I.card ≤ 1 ∧
        ∃ u ∈ B, (B.filter (fun x => x ∣ block m (!negative))) = {u} ∧
          11 ^ 100 ∣ u + 1 ∧
          ((∀ c ∈ closePrimes, ¬ c ∣ n) → 4 ≤ I.card ∧ L = I ∧ 11 ^ 156 ∣ u + 1) := by
  intro P T S G m e X B N L I hCount hG hB hN hpB hqN hqDvd hpD hd
  let A := block m (!negative)
  let D := block m negative
  let Y := (1 + 11 ^ e) / 122
  let J := S.filter (fun x => x ∣ Y)
  let U := G.filter (fun x => x ∣ A)
  let V := G.filter (fun x => x ∣ D)
  let K := S.filter (fun x => x ∣ D)
  let s := ∏ x ∈ I, x
  let t := ∏ x ∈ K, x
  let Dfree := ∏ x ∈ free b, x
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  have hST : S ⊆ T := Finset.filter_subset _ _
  have hGT : G ⊆ T := Finset.filter_subset _ _
  have hTPrime (x : ℕ) (hx : x ∈ T) := (hP x (Finset.mem_sdiff.mp hx).1).1
  have hFloor (x : ℕ) (hx : x ∈ T) : exteriorFloor ≤ x :=
    (floor_and_cases_of_balance hP E hm4 he4 hb hCoreP x (Finset.mem_sdiff.mp hx).1
      (Finset.mem_sdiff.mp hx).2).1
  obtain ⟨hBlocks, _, _, hCompPlus, hCompMinus⟩ := normalized_blocks_at_three_exponents hmCases
  have hAD : A * D = X := by
    cases negative
    · exact (Nat.mul_comm _ _).trans hBlocks
    · exact hBlocks
  have hAComp : ¬ A.Prime := by
    cases negative
    · exact hCompMinus
    · exact hCompPlus
  obtain ⟨hXY, hSeedsCoprime⟩ := core45_seed_quotients_dvd_exterior h hS hm4 he4 hb hCore
  change X * Y ∣ ∏ x ∈ T, x at hXY
  change Nat.Coprime X Y at hSeedsCoprime
  have hXDvd : X ∣ ∏ x ∈ T, x := (dvd_mul_right X Y).trans hXY
  have hADDvd : A * D ∣ ∏ x ∈ T, x := hAD.symm ▸ hXDvd
  have hADCoprime := coprime_of_mul_dvd_prime_product hTPrime hADDvd
  obtain ⟨hBPart, hUV⟩ : B = U ∪ V ∧ Disjoint U V :=
    block_support_split (fun x hx => hTPrime x (hGT hx)) hAD hADCoprime
  obtain ⟨hLPart, hIK⟩ : L = I ∪ K ∧ Disjoint I K :=
    block_support_split (fun x hx => hTPrime x (hST hx)) hAD hADCoprime
  have hUFilter : B.filter (fun x => x ∣ A) = U := by
    ext x
    simp only [B, U, Finset.mem_filter]
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx =>
      ⟨⟨hx.1, hx.2.trans (hAD ▸ dvd_mul_right A D)⟩, hx.2⟩⟩
  have hVFilter : B.filter (fun x => x ∣ D) = V := by
    ext x
    simp only [B, V, Finset.mem_filter]
    exact ⟨fun hx => ⟨hx.1.1, hx.2⟩, fun hx =>
      ⟨⟨hx.1, hx.2.trans (hAD ▸ dvd_mul_left D A)⟩, hx.2⟩⟩
  change (B.filter (fun x => x ∣ D)).card = 2 at hd
  rw [hVFilter] at hd
  have hUSum : U.card + V.card = 3 := by rw [← Finset.card_union_of_disjoint hUV, ← hBPart, hB]
  obtain ⟨u, hU⟩ := Finset.card_eq_one.mp (show U.card = 1 by omega)
  have huU : u ∈ U := hU.symm ▸ Finset.mem_singleton_self u
  have huB : u ∈ B := hBPart.symm ▸ Finset.mem_union_left _ huU
  have huG : u ∈ G := (Finset.mem_filter.mp huB).1
  have huT : u ∈ T := hGT huG
  have hpV : p ∈ V := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpB).1, hpD⟩
  have hup : u ≠ p := fun heq => (Finset.disjoint_left.mp hUV huU) (heq ▸ hpV)
  have hSG : Disjoint S G := Finset.disjoint_left.mpr fun _ hxS hxG =>
    (Finset.mem_filter.mp hxG).2.not_ge (Finset.mem_filter.mp hxS).2
  have hTPart : S ∪ G = T := by
    ext x
    simp only [S, G, Finset.mem_union, Finset.mem_filter, ← not_le]
    tauto
  have hFactor := prime_divisor_filter_product_eq hTPrime ((dvd_mul_right A D).trans hADDvd)
  rw [← hTPart, Finset.filter_union] at hFactor
  change (∏ x ∈ I ∪ U, x) = A at hFactor
  have hIU : Disjoint I U := hSG.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.prod_union hIU, hU, Finset.prod_singleton] at hFactor
  have hAShape : A = u * s := hFactor.symm.trans (Nat.mul_comm _ _)
  have hi : 1 ≤ I.card := by
    by_contra! hi
    have hEmpty := Finset.card_eq_zero.mp (show I.card = 0 by omega)
    have hEq : A = u := by simpa only [s, hEmpty, Finset.prod_empty, Nat.mul_one] using hAShape
    exact hAComp (hEq.symm ▸ hTPrime u huT)
  have hIL : I ⊆ L := hLPart.symm ▸ Finset.subset_union_left
  have hILCard : I.card ≤ L.card := Finset.card_le_card hIL
  have hl := core45_small_binary_support_le_five_at_twenty h hS hm4 he4 hb hCore hmCases hCount hG
  change L.card ≤ 5 at hl
  have hsCap : s ≤ 10 ^ (45 * I.card) := calc
    s ≤ (10 ^ 45) ^ I.card := Finset.prod_le_pow_card _ _ _ fun x hx =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    _ = _ := (Nat.pow_mul _ _ _).symm
  have hsPos : 0 < s := Finset.prod_pos fun x hx =>
    (hTPrime x (hST (Finset.mem_filter.mp hx).1)).pos
  have htPos : 0 < t := Finset.prod_pos fun x hx =>
    (hTPrime x (hST (Finset.mem_filter.mp hx).1)).pos
  have hLProd : (∏ x ∈ L, x) = s * t := by rw [hLPart, Finset.prod_union hIK]
  have htCard : K.card = L.card - I.card := by rw [hLPart, Finset.card_union_of_disjoint hIK]; omega
  have htFloor : exteriorFloor ^ (L.card - I.card) ≤ t := by
    rw [← htCard, ← Finset.prod_const (s := K)]
    exact Finset.prod_le_prod' fun x hx => hFloor x (hST (Finset.mem_filter.mp hx).1)
  obtain ⟨r, _, y, hy, _, _, _, _, _, _, _, _, _, hLinks⟩ :=
    core45_six_large_two_nonseed_links_of_binary_support h hS hm4 he4 hb hCore
      hCount hG hN hpB hqN hqDvd
  have huy : u ≠ y := by
    rintro rfl
    have hOne := Nat.dvd_gcd (Finset.mem_filter.mp huB).2 (Finset.mem_filter.mp hy).2
    rw [hSeedsCoprime.gcd_eq_one] at hOne
    exact (hTPrime u huT).not_dvd_one hOne
  have hNoLarge (z : ℕ) (hz : z ∈ G) (hDiv : z ∣ u + 1) : False :=
    (hLinks z hz u huG hDiv).elim (fun hLink => hup hLink.2) (fun hLink => huy hLink.2)
  obtain ⟨a, R, hR, hSucc⟩ := core45_binary_successor_free_support h hS hm4 he4 hb hCore
    huG (Finset.mem_filter.mp huB).2 hNoLarge
  change R ⊆ free b ∪ (S \ (L ∪ J)) at hR
  have haDvd : 11 ^ a ∣ u + 1 := by
    rw [hSucc]
    exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have hFree := (free_data b hb).1
  have hFreeS : Disjoint (free b) S := Finset.disjoint_left.mpr fun x hxF hxS =>
    (Finset.mem_sdiff.mp (hST hxS)).2 (hFree hxF)
  have hFSP : free b ∪ S ⊆ P := Finset.union_subset (hFree.trans hCoreP) (hST.trans Finset.sdiff_subset)
  have hOrdPos (x : ℕ) (hx : x ∈ free b ∪ S) : 0 < x := (hP x (hFSP hx)).1.pos
  have hLJ : Disjoint L J := by
    refine Finset.disjoint_left.mpr fun x hxL hxJ => ?_
    obtain ⟨hxS, hxX⟩ := Finset.mem_filter.mp hxL
    have hxY := (Finset.mem_filter.mp hxJ).2
    exact (hTPrime x (hST hxS)).not_dvd_one (hSeedsCoprime.gcd_eq_one ▸ Nat.dvd_gcd hxX hxY)
  have hOrd := ordinary_product_budget hOrdPos hFreeS
    (Finset.filter_subset _ _) (Finset.filter_subset _ _) hLJ hR
  have hJPos : 0 < ∏ x ∈ J, x := Finset.prod_pos fun x hx =>
    (hTPrime x (hST (Finset.mem_filter.mp hx).1)).pos
  have hBase : (∏ x ∈ R, x) * (s * t) ≤ Dfree * ∏ x ∈ S, x := calc
    _ ≤ (∏ x ∈ R, x) * (s * t) * ∏ x ∈ J, x := Nat.le_mul_of_pos_right _ hJPos
    _ ≤ _ := by rwa [hLProd] at hOrd
  have hSingle {cap : ℕ} (hCapProd : (∏ x ∈ S, x) ≤ 10 ^ cap) :
      A * exteriorFloor ^ (L.card - I.card) < 2 * Dfree * 10 ^ cap * 11 ^ a := calc
    _ ≤ A * t := Nat.mul_le_mul_left _ htFloor
    _ = u * (s * t) := by rw [hAShape, Nat.mul_assoc]
    _ < (u + 1) * (s * t) := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hsPos htPos)
    _ = (2 * 11 ^ a) * ((∏ x ∈ R, x) * (s * t)) := by rw [hSucc, Nat.mul_assoc]
    _ ≤ (2 * 11 ^ a) * (Dfree * 10 ^ cap) := Nat.mul_le_mul_left _
      (hBase.trans (Nat.mul_le_mul_left _ hCapProd))
    _ = _ := by ac_rfl
  have hD := core45_free_product_le b hb
  have h503 := (core45_six_large_at_twenty_bounds h hS hm4 he4 hb hCore hCount hG).1
  obtain ⟨hm, hi3, hDiff, ha100, _⟩ := unlinked_single_block_counts (!negative) hmCases hD
    (le_rfl : (503 : ℕ) ≤ 503) hi hILCard hl hAShape hsCap haDvd (hSingle h503)
  refine ⟨hm, hi3, hDiff, u, huB, hUFilter.trans hU, (pow_dvd_pow 11 ha100).trans haDvd, ?_⟩
  intro hAbsent
  have h445 := (core45_far_six_large_at_twenty_small_product h hS hm4 he4 hb hCore
    hAbsent hCount hG).2
  obtain ⟨_, _, _, _, hFar⟩ := unlinked_single_block_counts (!negative) hmCases hD
    (by decide : (445 : ℕ) ≤ 503) hi hILCard hl hAShape hsCap haDvd (hSingle h445)
  obtain ⟨hi4, hCard, ha156⟩ := hFar le_rfl
  have hEq : L = I := (Finset.eq_of_subset_of_card_le hIL hCard.le).symm
  exact ⟨hi4, hEq, (pow_dvd_pow 11 ha156).trans haDvd⟩

#print axioms core45_binary_link_in_double_sophie_block_at_twenty

end OMA.Erdos1052Z11SophieSourceBudget
