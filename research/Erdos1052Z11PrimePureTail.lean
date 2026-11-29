import Erdos1052Z11FinitePureTailAtLargeFloor
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11PrimePureTail

open scoped BigOperators
open OMA.Erdos1052Z11PureSuccessorsAtSupplyingPair (finitePureCandidates mem_finitePureCandidates)
open OMA.Erdos1052Z11FinitePureTailAtLargeFloor (pureTailBound)
open OMA.Erdos1052Z11PureSuccessorTail (tailDelta pure_successor_prod_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B)
open private B weight_one from Erdos1052Z11Without240283

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- The three pure successor primes in the finite interval. -/
def primePureCandidates : Finset ℕ :=
  {1684930904856882839551, 45546842632128360292351, 96363567882850084585471}

private def compositeDivisor : ℕ → ℕ
  | 1345499989865120018401 => 151
  | 1505680748169532571647 => 89
  | 1885520657412415029247 => 6114551
  | 2109990468618605821951 => 11399
  | 2316779994178213904383 => 43
  | 2361183241434822606847 => 228479
  | 2901236894350583005183 => 14966997583
  | 3914181788698530962623 => 19
  | 4901617177765477351423 => 131
  | 5381999959460480073607 => 1279
  | 6022722992678130286591 => 479
  | 6138154090526853300223 => 43
  | 6739723619427531358207 => 31
  | 7542082629649660116991 => 191
  | 8439961874474423287807 => 23
  | 9444732965739290427391 => 439
  | 11386710658032090073087 => 127
  | 12742289967980176474111 => 17
  | 14259249971681388658687 => 4649
  | 15956802918928206528511 => 17
  | 17520648705972742651903 => 919
  | 17856448263350845964287 => 359
  | 21940604013526283976703 => 240503
  | 29600999777032640404843 => 7001
  | 37068479906851422470143 => 229
  | 46419790309609328082943 => 55001
  | 50969159871920705896447 => 823
  | 57036999886725554634751 => 89
  | 63827211675712826114047 => 135719
  | 71425793053403383857151 => 41
  | 86111999351367681177727 => 39239
  | _ => 1

private theorem finite_composite_check : ∀ p ∈ finitePureCandidates, p ∉ primePureCandidates →
    2 ≤ compositeDivisor p ∧ compositeDivisor p < p ∧ compositeDivisor p ∣ p := by
  decide +kernel

private theorem prime_candidates_subset : primePureCandidates ⊆ finitePureCandidates := by
  decide +kernel

private theorem finite_candidates_ge_two : ∀ p ∈ finitePureCandidates, 2 ≤ p := by
  decide +kernel

/-- A prime surviving the finite sieve must be one of its three prime entries. -/
theorem mem_primePureCandidates {p : ℕ} (hp : p.Prime) (hFinite : p ∈ finitePureCandidates) :
    p ∈ primePureCandidates := by
  by_contra hOut
  obtain ⟨hLo, hHi, hDiv⟩ := finite_composite_check p hFinite hOut
  exact Nat.not_prime_of_dvd_of_lt hDiv hLo hHi hp

/-- Retain only prime entries in the finite product and use the same geometric tail. -/
def primePureTailBound (L : ℕ) : ℚ :=
  (∏ r ∈ primePureCandidates.filter (fun r => L ≤ r), B r) *
    (1 / (1 - tailDelta 100000000000000000000000 23))

private theorem B_ge_one {p : ℕ} (hp : 2 ≤ p) : 1 ≤ B p :=
  (weight_one p).trans (one_add_le_B hp)

private theorem tail_nonneg : (0 : ℚ) ≤ 1 / (1 - tailDelta 100000000000000000000000 23) := by
  decide +kernel

theorem prime_pure_tail_nonneg (L : ℕ) : 0 ≤ primePureTailBound L := by
  unfold primePureTailBound
  refine mul_nonneg (Finset.prod_nonneg fun p hp => zero_le_one.trans (B_ge_one ?_)) tail_nonneg
  exact finite_candidates_ge_two p (prime_candidates_subset (Finset.mem_filter.mp hp).1)

theorem prime_pure_tail_le (L : ℕ) : primePureTailBound L ≤ pureTailBound L := by
  unfold primePureTailBound pureTailBound
  refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod_of_subset_of_one_le ?_ ?_ ?_) tail_nonneg
  · intro p hp
    obtain ⟨hMem, hLo⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨prime_candidates_subset hMem, hLo⟩
  · intro p hp
    exact zero_le_one.trans (B_ge_one (finite_candidates_ge_two p
      (prime_candidates_subset (Finset.mem_filter.mp hp).1)))
  · intro p hp _
    exact B_ge_one (finite_candidates_ge_two p (Finset.mem_filter.mp hp).1)

/-- Every finite set of sufficiently large pure successor primes has the refined product bound. -/
theorem prime_pure_prod_le {L : ℕ} (hL : 1149339649797187947662 ≤ L) (R : Finset ℕ)
    (hR : ∀ p ∈ R, p.Prime ∧ L ≤ p)
    (hShape : ∀ p ∈ R, ∃ a j : ℕ, p + 1 = 2 ^ a * 11 ^ j) :
    (∏ p ∈ R, B p) ≤ primePureTailBound L := by
  let small := R.filter (fun p => p < 100000000000000000000000)
  let large := R.filter (fun p => ¬ p < 100000000000000000000000)
  let finite := primePureCandidates.filter (fun p => L ≤ p)
  have hL2 : 2 ≤ L := (by decide : 2 ≤ 1149339649797187947662).trans hL
  have hSub : small ⊆ finite := by
    intro p hp
    obtain ⟨hpR, hpHi⟩ := Finset.mem_filter.mp hp
    obtain ⟨hPrime, hpLo⟩ := hR p hpR
    exact Finset.mem_filter.mpr ⟨mem_primePureCandidates hPrime
      (mem_finitePureCandidates hPrime (hL.trans hpLo) hpHi (hShape p hpR)), hpLo⟩
  have hFiniteLo (r : ℕ) (hr : r ∈ finite) : 2 ≤ r := hL2.trans (Finset.mem_filter.mp hr).2
  have hSmall : (∏ p ∈ small, B p) ≤ ∏ r ∈ finite, B r :=
    Finset.prod_le_prod_of_subset_of_one_le hSub
      (fun r hr => zero_le_one.trans (B_ge_one (hFiniteLo r (hSub hr))))
      (fun r hr _ => B_ge_one (hFiniteLo r hr))
  have hLarge : (∏ p ∈ large, B p) ≤ 1 / (1 - tailDelta 100000000000000000000000 23) :=
    pure_successor_prod_le (by decide) (fun _ hp => Nat.le_of_not_gt (Finset.mem_filter.mp hp).2)
      (fun p hp => hShape p (Finset.mem_filter.mp hp).1) (by decide +kernel)
  have hLargePos : 0 ≤ ∏ p ∈ large, B p := Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (B_ge_one (hL2.trans (hR p (Finset.mem_filter.mp hp).1).2))
  have hFinitePos : 0 ≤ ∏ p ∈ finite, B p := Finset.prod_nonneg fun p hp =>
    zero_le_one.trans (B_ge_one (hFiniteLo p hp))
  rw [primePureTailBound, ← Finset.prod_filter_mul_prod_filter_not R (fun p => p < 100000000000000000000000) B]
  exact mul_le_mul hSmall hLarge hLargePos hFinitePos

end OMA.Erdos1052Z11PrimePureTail
