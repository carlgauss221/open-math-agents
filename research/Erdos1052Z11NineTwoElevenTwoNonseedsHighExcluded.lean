import Erdos1052Z11NineTwoElevenTwoNonseedSuccessors
import Erdos1052Z11NineTwoElevenGap7226
import Erdos1052Z11NineTwoElevenTwoNonseedHighArithmetic
import Erdos1052Z11NineTenLargeBinaryCapsAllEleven

namespace OMA.Erdos1052Z11NineTwoElevenTwoNonseedsHighExcluded

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11NineTwoElevenTwoNonseedSuccessors
  (core45_nine_two_eleven_two_nonseed_successors)
open OMA.Erdos1052Z11NineTwoElevenGap7226 (nine_two_eleven_upper_gap_7226)
open OMA.Erdos1052Z11NineTwoElevenTwoNonseedHighArithmetic
  (two_eleven_two_nonseed_high_arithmetic)
open OMA.Erdos1052Z11NineTenLargeBinaryCapsAllEleven
  (core45_nine_ten_large_binary_le_at_twenty)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

/-- Nine large exteriors with two eleven seed factors and two primes
outside both seeds can occur only in the binary window below 11322. -/
theorem core45_nine_two_eleven_two_nonseeds_m_lt_11322 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    let m := padicValNat 2 n
    let e := n.factorization 11
    let E := G.filter (fun p => p ∣ (1 + 11 ^ e) / 122)
    let N := G.filter (fun p => ¬ p ∣ 2 ^ m + 1 ∧ ¬ p ∣ 1 + 11 ^ e)
    T.card ≤ 20 → G.card = 9 → E.card = 2 → N.card = 2 → m < 11322 := by
  intro P T G m e E N hCount hNine hE hN
  by_contra! hmLo
  obtain ⟨r, y, z, A, D, F, k, l, hr, hA, hD, hF, hCap, hBinary, _, hwHi, _, hke,
      heHi, hRaw, hy, hz, hR⟩ :=
    core45_nine_two_eleven_two_nonseed_successors h hS hm4 he4 hb hCore
      hCount hNine hE hN (show 6354 ≤ m by omega)
  have hmHi :=
    (core45_nine_ten_large_binary_le_at_twenty h hS hm4 he4 hb hCore hCount hNine.ge).1
  change m ≤ (if G.card = 9 then 213670 else 394346) at hmHi
  rw [if_pos hNine] at hmHi
  change m ≤ 1264 + m / 4 + padicValNat 2 (r + 1) at hBinary
  change padicValNat 2 (r + 1) ≤ m at hwHi
  have hwLo : 7226 ≤ padicValNat 2 (r + 1) := by omega
  have hGap := nine_two_eleven_upper_gap_7226 heHi he4
  exact two_eleven_two_nonseed_high_arithmetic hr hA hD hF hCap hwLo
    (hwHi.trans hmHi) hke hRaw hy hz hR hGap

#print axioms core45_nine_two_eleven_two_nonseeds_m_lt_11322

end OMA.Erdos1052Z11NineTwoElevenTwoNonseedsHighExcluded
