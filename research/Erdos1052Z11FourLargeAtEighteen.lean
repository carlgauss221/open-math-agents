import Erdos1052Z11Core45ElevenExponentCases
import Erdos1052Z11SeedRepresentativesAtEighteen
import Erdos1052Z11LowElevenSecondNonseed

namespace OMA.Erdos1052Z11FourLargeAtEighteen

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11SeedRepresentativesAtEighteen (core45_seed_representatives_at_eighteen)
open OMA.Erdos1052Z11LowElevenSecondNonseed (core45_short_eleven_second_large_nonseed_above_five)

private theorem four_large_of_list {T : Finset ℕ} {B r u v w : ℕ}
    (hr : r ∈ T) (hu : u ∈ T) (hv : v ∈ T) (hw : w ∈ T)
    (hDistinct : ([r, u, v, w] : List ℕ).Nodup)
    (hrBig : B < r) (huBig : B < u) (hvBig : B < v) (hwBig : B < w) :
    ∃ H ⊆ T, H.card = 4 ∧ ∀ p ∈ H, B < p := by
  refine ⟨([r, u, v, w] : List ℕ).toFinset, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hr
    · exact hu
    · exact hv
    · exact hw
  · rw [List.toFinset_card_of_nodup hDistinct]
    rfl
  · intro p hp
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact hrBig
    · exact huBig
    · exact hvBig
    · exact hwBig

private theorem replace_fourth {r u v y s : ℕ}
    (hDistinct : ([r, u, v, y] : List ℕ).Nodup)
    (hsr : s ≠ r) (hsu : s ≠ u) (hsv : s ≠ v) : ([r, u, v, s] : List ℕ).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
    and_true, not_or] at hDistinct ⊢
  tauto

/-- With at most eighteen exterior primes, four of them exceed `5 * 10^45`. -/
theorem core45_four_large_at_eighteen {n b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → ∃ H ⊆ T, H.card = 4 ∧ ∀ p ∈ H, 5 * 10 ^ 45 < p := by
  dsimp only
  intro hCount
  obtain ⟨r, hr, u, hu, v, hv, y, hy, hDistinct, hrBig, hrNoBinary, hrNoEleven,
    huBinary, hvBinary, hyEleven, huBig, hvBig, hyBig⟩ :=
    core45_seed_representatives_at_eighteen h hS hm4 he4 hb hCore hCount
  have hrLarge : (5 : ℕ) * 10 ^ 45 < r := (by decide : 5 * 10 ^ 45 ≤ 10 ^ 77).trans_lt hrBig
  have hSeedCut : (5 : ℕ) * 10 ^ 45 ≤ 10 ^ 47 := by decide
  obtain ⟨_, _, heCases⟩ := fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore
  by_cases heHigh : 838 ≤ n.factorization 11
  · exact four_large_of_list hr hu hv hy hDistinct hrLarge (hSeedCut.trans_lt huBig)
      (hSeedCut.trans_lt hvBig) (hSeedCut.trans_lt (hyBig heHigh))
  · have heShort : n.factorization 11 = 382 ∨ n.factorization 11 = 386 := by omega
    obtain ⟨s, hs, hsr, hsu, hsv, _, hsBig, _, _⟩ :=
      core45_short_eleven_second_large_nonseed_above_five h hS hm4 he4 hb hCore heShort hCount
        hr hu hv hy hDistinct hrBig hrNoBinary hrNoEleven huBinary hvBinary hyEleven
    exact four_large_of_list hr hu hv hs (replace_fourth hDistinct hsr hsu hsv) hrLarge
      (hSeedCut.trans_lt huBig) (hSeedCut.trans_lt hvBig) hsBig

#print axioms core45_four_large_at_eighteen

end OMA.Erdos1052Z11FourLargeAtEighteen
