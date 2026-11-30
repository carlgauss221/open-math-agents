import Erdos1052Z11HighBinaryIndexSuccessors
import Erdos1052Z11UpperBinaryIndexSuccessors
import Erdos1052Z11Core45BinaryHalfPrimeDivisors
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11HigherBinaryHalfIndices

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11BinarySmallFactorExclusions (small_binary_divisor_has_core_factor)
open OMA.Erdos1052Z11BinaryIndexSuccessor (binary_seed_dvd_of_odd_index)
open OMA.Erdos1052Z11Core45BinaryHalfPrimeDivisors
  (core45_binary_half_prime_ge_1213 core45_binary_2426_and_half_prime_or_ge_2942738)
open OMA.Erdos1052Z11HighBinaryIndexSuccessors
  (core45_binary_not_dvd_1499 core45_binary_not_dvd_1741 core45_binary_not_dvd_1979)
open OMA.Erdos1052Z11UpperBinaryIndexSuccessors
  (core45_binary_not_dvd_2267 core45_binary_not_dvd_2477)
open private balance_of_n_with_core from Erdos1052Z11WeightedExteriorAfterCore45

set_option maxRecDepth 24000
set_option maxHeartbeats 11000000
set_option exponentiation.threshold 5000

-- Small factors from a bounded modular scan and FactorDB, grouped by
-- index intervals of width 258. Five indices use separate successor arguments.
private def witnessPage (j : Fin 5) : List (ℕ × ℕ) :=
  match j.val with
  | 0 => [(1213, 25893760589), (1217, 116833), (1223, 44029), (1229, 9833),
      (1231, 34469), (1237, 3265681), (1249, 529577), (1259, 28277141),
      (1277, 61297), (1279, 4290691997), (1283, 35564761), (1289, 10313),
      (1291, 15493), (1297, 5189), (1301, 947129), (1303, 67757),
      (1307, 109789), (1319, 31657), (1321, 592880653), (1327, 5309),
      (1361, 157877), (1367, 82021), (1373, 2061411217), (1381, 17036017),
      (1399, 1163969), (1409, 11273), (1423, 5693), (1427, 713501),
      (1429, 5717), (1433, 110366155999741), (1439, 34537), (1447, 4946504506549),
      (1451, 133493), (1453, 5813), (1459, 30277164043193)]
  | 1 => [(1471, 23537), (1481, 3424073), (1483, 26071141), (1487, 11897),
      (1489, 59561), (1493, 47777), (1511, 18133), (1523, 108020109149),
      (1531, 55117), (1543, 6173), (1549, 6197), (1553, 16733127737),
      (1559, 34925072803457), (1567, 6269), (1571, 691241), (1579, 6317),
      (1583, 5654477), (1597, 6389), (1601, 12809), (1607, 668513),
      (1609, 19309), (1613, 13309353353), (1619, 12953), (1621, 26675177),
      (1627, 45557), (1637, 15381253), (1657, 26513), (1663, 6653),
      (1667, 38180969), (1669, 603008777268061313), (1693, 10381477), (1697, 13577),
      (1699, 20389), (1709, 205081), (1721, 96377), (1723, 136992911173)]
  | 2 => [(1733, 1060597), (1747, 27953), (1753, 7013), (1759, 1259804876441),
      (1777, 7109), (1783, 171169), (1787, 1329529), (1789, 1867717),
      (1801, 23233706849), (1811, 14489), (1823, 58337), (1831, 95213),
      (1847, 88657), (1861, 290317), (1867, 44809), (1871, 22453),
      (1873, 44953), (1877, 1734302953), (1879, 7517), (1889, 45337),
      (1901, 4884847621), (1907, 1807837), (1913, 1591150987961), (1931, 23173),
      (1933, 533509), (1949, 5769041), (1951, 54629), (1973, 23677)]
  | 3 => [(1987, 7949), (1993, 1299437), (1997, 3276805409), (1999, 189513197),
      (2003, 250739578049), (2011, 24133), (2017, 8069), (2027, 16217),
      (2029, 8117), (2039, 24469), (2053, 45092093), (2063, 173293),
      (2069, 41381), (2081, 41621), (2083, 1674733), (2087, 92053397),
      (2089, 83561), (2099, 92357), (2111, 16889), (2113, 189662881),
      (2129, 104043371587201), (2131, 33584561), (2137, 641101), (2141, 20014069),
      (2143, 8573), (2153, 51673), (2161, 14170964957), (2179, 409199473997),
      (2203, 26437), (2207, 17657), (2213, 79669), (2221, 35537),
      (2237, 393713), (2239, 626921), (2243, 71777)]
  | 4 => [(2251, 837373), (2269, 63533), (2273, 27277), (2281, 164233),
      (2287, 180361969), (2293, 9173), (2297, 275641), (2309, 2493721),
      (2311, 64709), (2333, 27997), (2339, 28069), (2341, 1161137),
      (2347, 628997), (2351, 253909), (2357, 174483997), (2371, 493169),
      (2377, 237701), (2381, 1490734577), (2383, 9533), (2389, 28669),
      (2393, 20464937), (2399, 28789), (2411, 18233804717), (2417, 48341),
      (2423, 174457), (2437, 9749), (2441, 380797), (2447, 254489),
      (2459, 147541), (2467, 88813), (2473, 4540429)]
  | _ => []

-- A common multiple of all primes in either core. Verifying one gcd per row
-- avoids unfolding the core definitions inside each row check.
private def commonCoreProduct : ℕ := 5271091684424999644315690560375792367480716677419058167817270738457117927906797201593269782456868840809891598572585654502222611645443136093737704501807358308492547015353321202203811553452297591081921724382991714624482209072615039895805424718608514572678409441081882477034114909549131124878633756316332706765590957402281434620045362287502540504662489870891261620349129605

private theorem core_prime_dvd_common_product :
    ∀ b ∈ partners, ∀ p ∈ coreWith2179742219647188991 b, p ∣ commonCoreProduct := by
  decide +kernel

private theorem checked_witnesses (j : Fin 5) :
    ∀ x ∈ witnessPage j, 1 < x.2 ∧ x.2 < 25364273089539473407 ∧
      x.2 ∣ (2 : ℕ) ^ (2 * x.1) + 1 ∧ x.2.Coprime commonCoreProduct := by
  fin_cases j <;> decide +kernel

private def exceptionalIndices : List ℕ := [1499, 1741, 1979, 2267, 2477]

private theorem prime_coprime_primorial {q : ℕ} (hq : q.Prime) (hqLarge : 47 < q) :
    q.Coprime 614889782588491410 := by
  let S : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}
  have hProduct : (∏ p ∈ S, p) = 614889782588491410 := by decide +kernel
  rw [← hProduct]
  apply Nat.Coprime.prod_right
  intro p hp
  have hSmall : ∀ p ∈ S, 0 < p ∧ p ≤ 47 := by decide +kernel
  obtain ⟨hpPos, hpLe⟩ := hSmall p hp
  exact hq.coprime_iff_not_dvd.mpr
    (fun hDiv => (not_le_of_gt (hpLe.trans_lt hqLarge)) (Nat.le_of_dvd hpPos hDiv))

-- The finite check only needs modular arithmetic on the integer indices.
-- A prime in this interval is coprime to the product of the primes up to 47.
private theorem index_interval_checked (j : Fin 5) :
    ((List.range' (1213 + 258 * j.val) 258).all fun q =>
      if q.Coprime 614889782588491410 then
        (exceptionalIndices ++ (witnessPage j).map Prod.fst).contains q
      else true) = true := by
  fin_cases j <;> decide +kernel

/-- Every prime divisor of half the binary exponent in either core is at least 2503. -/
theorem core45_binary_half_prime_ge_2503 {n b q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hq : q.Prime) (hqDiv : q ∣ padicValNat 2 n / 2) :
    2503 ≤ q := by
  by_cases hqLarge : 2503 ≤ q
  · exact hqLarge
  have hqSmall := core45_binary_half_prime_ge_1213 h hS hm4 he4 hb hCore hq hqDiv
  let j : Fin 5 := ⟨(q - 1213) / 258, by omega⟩
  have hInRange : q ∈ List.range' (1213 + 258 * j.val) 258 := by
    rw [List.mem_range'_1]
    dsimp [j]
    omega
  have hInList := List.all_eq_true.mp (index_interval_checked j) q hInRange
  rw [if_pos (prime_coprime_primorial hq (by omega))] at hInList
  have hCases := List.mem_append.mp (List.contains_iff_mem.mp hInList)
  have hqOdd : Odd q := hq.odd_of_ne_two (by omega)
  have hHalfDiv : padicValNat 2 n / 2 ∣ padicValNat 2 n := ⟨2, by omega⟩
  have hqDvd := hqDiv.trans hHalfDiv
  rcases hCases with hExceptional | hWitness
  · simp only [exceptionalIndices, List.mem_cons, List.not_mem_nil, or_false] at hExceptional
    rcases hExceptional with rfl | rfl | rfl | rfl | rfl
    · exact (core45_binary_not_dvd_1499 h hS hm4 he4 hb hCore hqDvd).elim
    · exact (core45_binary_not_dvd_1741 h hS hm4 he4 hb hCore hqDvd).elim
    · exact (core45_binary_not_dvd_1979 h hS hm4 he4 hb hCore hqDvd).elim
    · exact (core45_binary_not_dvd_2267 h hS hm4 he4 hb hCore hqDvd).elim
    · exact (core45_binary_not_dvd_2477 h hS hm4 he4 hb hCore hqDvd).elim
  obtain ⟨row, hRow, hIndex⟩ := List.mem_map.mp hWitness
  obtain ⟨hd, hdSmall, hdSeed, hdRel⟩ := checked_witnesses j row hRow
  rw [hIndex] at hdSeed
  have hSeed := hdSeed.trans (binary_seed_dvd_of_odd_index hm4 hqOdd hqDvd)
  obtain ⟨hP, E, hCoreP⟩ := balance_of_n_with_core h hS hb hCore
  obtain ⟨p, hpCore, hpPrime, hpDvd⟩ :=
    small_binary_divisor_has_core_factor hP E hm4 he4 hb hCoreP hd hdSmall hSeed
  have hpRel := (hdRel.coprime_dvd_right (core_prime_dvd_common_product b hb p hpCore)).symm
  exact ((hpPrime.coprime_iff_not_dvd.mp hpRel) hpDvd).elim

/-- The two cores require a binary exponent of at least 5006, or at least
twice 2503 squared if its half is composite. -/
theorem core45_binary_5006_and_half_prime_or_ge_12530018 {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    5006 ≤ padicValNat 2 n ∧ ((padicValNat 2 n / 2).Prime ∨ 12530018 ≤ padicValNat 2 n) := by
  let m := padicValNat 2 n / 2
  change _ ∧ (m.Prime ∨ _)
  have hLo := (core45_binary_2426_and_half_prime_or_ge_2942738 h hS hm4 he4 hb hCore).1
  have hmPos : 0 < m := by dsimp [m]; omega
  have hm1 : m ≠ 1 := by dsimp [m]; omega
  obtain ⟨q, hq, hqDiv⟩ := Nat.exists_prime_and_dvd hm1
  have hqLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hq hqDiv
  have hmLo := hqLo.trans (Nat.le_of_dvd hmPos hqDiv)
  refine ⟨by dsimp [m] at hmLo; omega, ?_⟩
  by_cases hmPrime : m.Prime
  · exact Or.inl hmPrime
  right
  obtain ⟨k, hk⟩ := hqDiv
  have hkOne : k ≠ 1 := by
    intro h1
    apply hmPrime
    rwa [hk, h1, mul_one]
  have hkPos : 0 < k := by
    by_contra! hz
    have hkZero : k = 0 := by omega
    simp [hkZero] at hk
    omega
  obtain ⟨r, hr, hrDiv⟩ := Nat.exists_prime_and_dvd hkOne
  have hrDivM : r ∣ m := by rw [hk]; exact hrDiv.mul_left q
  have hrLo := core45_binary_half_prime_ge_2503 h hS hm4 he4 hb hCore hr hrDivM
  have hkLo := hrLo.trans (Nat.le_of_dvd hkPos hrDiv)
  have hProduct : 2503 * 2503 ≤ m := by
    rw [hk]
    exact Nat.mul_le_mul hqLo hkLo
  dsimp [m] at hProduct
  omega

end OMA.Erdos1052Z11HigherBinaryHalfIndices
