import Erdos1052Z11EightExteriorBinaryData
import Erdos1052Z11FifthPrefixGapSieve
import Erdos1052Z11FifthPrefixGapBands
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11EightExteriorSixGapSieve

open scoped BigOperators
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (coreWith2179742219647188991)
open OMA.Erdos1052Z11ExteriorSeedBounds (seedRatio seedRatio_nonneg)
open OMA.Erdos1052Z11WeightedSecondExteriorAfterCore45 (weightedSecondPairs)
open OMA.Erdos1052Z11SecondCoreSieve (secondCandidates)
open OMA.Erdos1052Z11ShortFourthExterior (shortFourthCandidates)
open OMA.Erdos1052Z11FifthCoreSieve (fifthCoreFloor)
open OMA.Erdos1052Z11EightExteriorBinaryData (eightFifthCandidates eightSixthCandidates)
open OMA.Erdos1052Z11SingleExteriorGapData (coreProducts)
open private fourProducts product_ratio weight_ratio seedNum seedDen from Erdos1052Z11FifthPrefixGapSieve
open private free from Erdos1052Z11Core45FarSieveData
open private compatible from Erdos1052Z11FarExteriorPairsAfterCore45
open private far_floor from Erdos1052Z11SuppliesFirstShape
open OMA.Erdos1052Z11ThirdExteriorCaps (second_data)
open OMA.Erdos1052Z11FourthExteriorCaps (third_data)
open private five_weights_antitone from Erdos1052Z11FifthPrefixGapBands
open private W weight_one from Erdos1052Z11Without240283
open private weight_antitone_of_pos from Erdos1052Z11SingleExteriorGap

set_option maxRecDepth 30000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 512

private def capNum : ℕ := 2 * 10 ^ 26 - 9
private def capDen : ℕ := 10 ^ 26
private def scaledNum (A : ℕ) : ℕ := seedNum * capDen * A
private def scaledDen (B : ℕ) : ℕ := seedDen * capNum * B

private def fiveProducts (b p q r s t : ℕ) : ℕ × ℕ :=
  ((fourProducts b p q r s).1 * (t + 1), (fourProducts b p q r s).2 * t)

private def integerGap (A B u : ℕ) : Prop :=
  2 * (B * u) ≤ A * (u + 1) ∨ scaledNum (A * (u + 1)) ≤ scaledDen (B * u)

private theorem integer_gap_of_thresholds {A B u : ℕ} (hFive : A < 2 * B)
    (h : u ≤ A / (2 * B - A) ∨
      (0 < scaledDen B - scaledNum A ∧ (scaledNum A - 1) / (scaledDen B - scaledNum A) < u)) :
    integerGap A B u := by
  rcases h with hUpper | ⟨hDiff, hLower⟩
  · have hMul := (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt hFive)).mp hUpper
    have hSum : 2 * B = A + (2 * B - A) := by omega
    left
    calc
      2 * (B * u) = (A + (2 * B - A)) * u := by rw [← hSum]; ring
      _ = A * u + u * (2 * B - A) := by ring
      _ ≤ A * u + A := Nat.add_le_add_left hMul _
      _ = A * (u + 1) := by ring
  · have hPred := (Nat.div_lt_iff_lt_mul hDiff).mp hLower
    have hMul : scaledNum A ≤ u * (scaledDen B - scaledNum A) := by omega
    have hSum : scaledDen B = scaledNum A + (scaledDen B - scaledNum A) := by omega
    right
    simp only [scaledNum, scaledDen, ← mul_assoc]
    change scaledNum A * (u + 1) ≤ scaledDen B * u
    calc
      scaledNum A * (u + 1) = scaledNum A * u + scaledNum A := by ring
      _ ≤ scaledNum A * u + u * (scaledDen B - scaledNum A) := Nat.add_le_add_left hMul _
      _ = (scaledNum A + (scaledDen B - scaledNum A)) * u := by ring
      _ = scaledDen B * u := by rw [← hSum]

private theorem rational_low {A B : ℕ} (hB : 0 < B) (h : scaledNum A ≤ scaledDen B) :
    seedRatio 382 78 * ((A : ℚ) / B) ≤ 2 - 9 / (10 : ℚ) ^ 26 := by
  have hSeed : seedRatio 382 78 = (seedNum : ℚ) / seedDen := by decide +kernel
  have hCap : (2 : ℚ) - 9 / (10 : ℚ) ^ 26 = (capNum : ℚ) / capDen := by decide +kernel
  have hDen : (0 : ℚ) < B := by exact_mod_cast hB
  have hSeedDen : (0 : ℚ) < seedDen := by decide
  have hCapDen : (0 : ℚ) < capDen := by decide
  rw [hSeed, hCap, div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hSeedDen hDen) hCapDen).mpr
  have hCross : (seedNum * A) * capDen ≤ capNum * (seedDen * B) := by
    simpa only [scaledNum, scaledDen, mul_assoc, mul_left_comm, mul_comm] using h
  exact_mod_cast hCross

private theorem ratio_weight {A B u : ℕ} (hu : 0 < u) :
    ((A : ℚ) / B) * W u = (((A * (u + 1) : ℕ) : ℚ) / ((B * u : ℕ) : ℚ)) := by
  rw [weight_ratio hu, div_mul_div_comm]
  simp only [Nat.cast_mul]

private def fifthLower (s : ℕ) : ℕ := max s 117845041088275939327
private def sixthLower (s : ℕ) : ℕ := max s 177917354031751407391

private def belowFour (A B s : ℕ) : Prop :=
  scaledNum (A * (fifthLower s + 1) * (sixthLower s + 1)) ≤ scaledDen (B * fifthLower s * sixthLower s)

private def belowFive (A B t : ℕ) : Prop :=
  scaledNum (A * (sixthLower t + 1)) ≤ scaledDen (B * sixthLower t)

private instance (A B s : ℕ) : Decidable (belowFour A B s) := by unfold belowFour; infer_instance
private instance (A B t : ℕ) : Decidable (belowFive A B t) := by unfold belowFive; infer_instance

private theorem fifth_lower_pos (s : ℕ) : 0 < fifthLower s :=
  (by decide : 0 < 117845041088275939327).trans_le (le_max_right _ _)

private theorem sixth_lower_pos (s : ℕ) : 0 < sixthLower s :=
  (by decide : 0 < 177917354031751407391).trans_le (le_max_right _ _)

private theorem below_four_sound {A B s t u : ℕ} (hB : 0 < B)
    (ht : fifthLower s ≤ t) (hu : sixthLower s ≤ u) (h : belowFour A B s) :
    seedRatio 382 78 * (((A : ℚ) / B) * W t * W u) ≤ 2 - 9 / (10 : ℚ) ^ 26 := by
  have htp := fifth_lower_pos s
  have hup := sixth_lower_pos s
  have hLow := rational_low (mul_pos (mul_pos hB htp) hup) h
  rw [← ratio_weight hup, ← ratio_weight htp] at hLow
  have hRat : 0 ≤ (A : ℚ) / B := by positivity
  have hW (x : ℕ) : 0 ≤ W x := zero_le_one.trans (weight_one x)
  have hProd := mul_le_mul (mul_le_mul_of_nonneg_left (weight_antitone_of_pos htp ht) hRat)
    (weight_antitone_of_pos hup hu) (hW u) (mul_nonneg hRat (hW _))
  exact (mul_le_mul_of_nonneg_left hProd (seedRatio_nonneg _ _)).trans hLow

private theorem below_five_sound {A B t u : ℕ} (hB : 0 < B)
    (hu : sixthLower t ≤ u) (h : belowFive A B t) :
    seedRatio 382 78 * (((A : ℚ) / B) * W u) ≤ 2 - 9 / (10 : ℚ) ^ 26 := by
  have hup := sixth_lower_pos t
  have hLow := rational_low (mul_pos hB hup) h
  rw [← ratio_weight hup] at hLow
  have hRat : 0 ≤ (A : ℚ) / B := by positivity
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (weight_antitone_of_pos hup hu) hRat)
    (seedRatio_nonneg _ _)).trans hLow

private theorem six_weights_antitone {b p q r s t u lp lq lr ls lt lu : ℕ}
    (hlp : 0 < lp) (hp : lp ≤ p) (hlq : 0 < lq) (hq : lq ≤ q)
    (hlr : 0 < lr) (hr : lr ≤ r) (hls : 0 < ls) (hs : ls ≤ s)
    (hlt : 0 < lt) (ht : lt ≤ t) (hlu : 0 < lu) (hu : lu ≤ u) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W p * W q * W r * W s * W t * W u ≤
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W lp * W lq * W lr * W ls * W lt * W lu := by
  have hW (x : ℕ) : 0 ≤ W x := zero_le_one.trans (weight_one x)
  have hBase : 0 ≤ seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) :=
    mul_nonneg (seedRatio_nonneg _ _) (Finset.prod_nonneg fun x _ => hW x)
  exact mul_le_mul (five_weights_antitone (b := b) hlp hp hlq hq hlr hr hls hs hlt ht)
    (weight_antitone_of_pos hlu hu) (hW u)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hBase (hW lp))
      (hW lq)) (hW lr)) (hW ls)) (hW lt))

private theorem gap_of_band {b p q r s t u : ℕ} (hb : b ∈ partners)
    (hpFloor : 58922351164924629223 ≤ p) (hqFloor : 62331255119565671263 ≤ q)
    (hrFloor : 70243201813508792023 ≤ r) (huFloor : 177917354031751407391 ≤ u)
    (hpq : p < q) (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u)
    (hBand : 120000000000000000000 ≤ p ∨ 160000000000000000000 ≤ q ∨
      260000000000000000000 ≤ r ∨ 1900000000000000000000 ≤ s) :
    seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
      W p * W q * W r * W s * W t * W u ≤ 2 - 9 / (10 : ℚ) ^ 26 := by
  have checked : ∀ b ∈ partners,
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 120000000000000000000 * W 120000000000000000000 * W 120000000000000000000 *
        W 120000000000000000000 * W 120000000000000000000 * W 177917354031751407391 ≤ 2 - 9 / (10 : ℚ) ^ 26) ∧
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 58922351164924629223 * W 160000000000000000000 * W 160000000000000000000 *
        W 160000000000000000000 * W 160000000000000000000 * W 177917354031751407391 ≤ 2 - 9 / (10 : ℚ) ^ 26) ∧
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 58922351164924629223 * W 62331255119565671263 * W 260000000000000000000 *
        W 260000000000000000000 * W 260000000000000000000 * W 260000000000000000000 ≤ 2 - 9 / (10 : ℚ) ^ 26) ∧
      (seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) *
        W 58922351164924629223 * W 62331255119565671263 * W 70243201813508792023 *
        W 1900000000000000000000 * W 1900000000000000000000 * W 1900000000000000000000 ≤ 2 - 9 / (10 : ℚ) ^ 26) := by
    decide +kernel
  obtain ⟨hpCap, hqCap, hrCap, hsCap⟩ := checked b hb
  rcases hBand with hp | hq | hr | hs
  · have hq := hp.trans hpq.le
    have hr := hq.trans hqr.le
    have hs := hr.trans hrs.le
    exact (six_weights_antitone (b := b) (by decide) hp (by decide) hq
      (by decide) hr (by decide) hs (by decide) (hs.trans hst.le) (by decide) huFloor).trans hpCap
  · have hr := hq.trans hqr.le
    have hs := hr.trans hrs.le
    exact (six_weights_antitone (b := b) (by decide) hpFloor (by decide) hq
      (by decide) hr (by decide) hs (by decide) (hs.trans hst.le) (by decide) huFloor).trans hqCap
  · have hs := hr.trans hrs.le
    have ht := hs.trans hst.le
    exact (six_weights_antitone (b := b) (by decide) hpFloor (by decide) hqFloor
      (by decide) hr (by decide) hs (by decide) ht (by decide) (ht.trans htu.le)).trans hrCap
  · have ht := hs.trans hst.le
    exact (six_weights_antitone (b := b) (by decide) hpFloor (by decide) hqFloor
      (by decide) hrFloor (by decide) hs (by decide) ht (by decide) (ht.trans htu.le)).trans hsCap

section
open private candidateList from Erdos1052Z11Core45FarSieveTable

private def firstList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun p => decide (p < 120000000000000000000))
end

section
open private candidateList from Erdos1052Z11SecondCoreSieve

private def secondList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun q => decide (q < 160000000000000000000))

private def thirdList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun r => decide (r < 260000000000000000000))

private def fourthList (b : ℕ) : List ℕ :=
  (candidateList b).filter (fun s => decide (fifthCoreFloor b ≤ s ∧ s < 1900000000000000000000))
end

private def fifthList (b : ℕ) : List ℕ :=
  if b = 57541523965341613 then
    [117845041088275939327, 177917354031751407391, 202913604079687311403, 222800780807521697791,
      314422407899058274303, 342821937246779184127, 383634630657928331263, 421232720687428272127,
      487300670404803166207, 498650091216252698623, 527497616439822516223, 574669824898593973831,
      648147725985517666303, 842465452428012702013, 921302829984080986111, 935394667426513682431,
      942757631008264484863, 1149339649797187947661, 1197513616878056488663, 1360574061077725959937,
      1371287748987116736511, 1534538522631621049663, 1545350439897193424527, 1684930904856882839551,
      1729323243444820508671, 1994594657339799240703, 2190080839788595206463, 2450808588881491496767,
      2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391,
      5185181805469602894847, 6493253910922105192447, 6586324892829310687651, 7542082625862726303871,
      8439961874473915773151, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777,
      10953302443211727306751, 11514279657385052751871, 13479447061990845223993, 17383762203182467708417,
      17520646718308761651703, 17856397159012483403551, 18505519322966204489971, 19606468684492554823507,
      27869410607018449829887, 28518499930082815921663, 30168330516741023596543, 35041293895100411982967,
      39212932150208625594367, 45363262387468670484607, 45546842034530097485311, 45546842632128360292351,
      52312028114205820387327, 53917788955420250865421, 57036999860165631842623, 60336654983836014215167,
      60336660955433136406351]
  else
    [177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303,
      342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207,
      527497616439822516223, 574669824898593973831, 648147725985517666303, 891203123142730227457,
      921302829984080986111, 935394667426513682431, 942757631008264484863, 1149339649797187947661,
      1197513616878056488663, 1360574061077725959937, 1371287748987116736511, 1534538522631621049663,
      1545350439897193424527, 1684930904856882839551, 1729323243444820508671, 1994594657339799240703,
      2190080839788595206463, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871,
      4633559988187553595391, 5185181805469602894847, 6493253910922105192447, 6586324892829310687651,
      7542082625862726303871, 8439961874473915773151, 9803234355530954362111, 10884592478940280645777,
      10953302443211727306751, 10970302006087645134847, 11514279657385052751871, 17383762203182467708417,
      17520646718308761651703, 17856397159012483403551, 18505519322966204489971, 19606468684492554823507,
      27869410607018449829887, 28518499930082815921663, 35041293895100411982967, 39212932150208625594367,
      43881208024350580539391, 45363262387468670484607, 45546842034530097485311, 45546842632128360292351,
      52312028114205820387327, 53917788955420250865421, 57036999860165631842623, 60336654983836014215167,
      60336660955433136406351]

private def sixthList (b : ℕ) : List ℕ :=
  if b = 57541523965341613 then
    [177917354031751407391, 202913604079687311403, 222800780807521697791, 314422407899058274303,
      342821937246779184127, 383634630657928331263, 421232720687428272127, 487300670404803166207,
      498650091216252698623, 527497616439822516223, 574669824898593973831, 648147725985517666303,
      842465452428012702013, 921302829984080986111, 935394667426513682431, 942757631008264484863,
      1149339649797187947661, 1197513616878056488663, 1360574061077725959937, 1371287748987116736511,
      1534538522631621049663, 1545350439897193424527, 1684930904856882839551, 1729323243444820508671,
      1994594657339799240703, 2190080839788595206463, 2450808588881491496767, 2721148123422585257983,
      3011361496229313396223, 4380161736887551497871, 4633559988187553595391, 5185181805469602894847,
      6493253910922105192447, 6586324892829310687651, 7542082625862726303871, 8439961874473915773151,
      9194717198377503581287, 9803234355525965987071, 9803234355530954362111, 10884592478940280645777,
      10953302443211727306751, 11514279657385052751871, 13479447061990845223993, 17383762203182467708417,
      17520646718308761651703, 17856397159012483403551, 18505519322966204489971, 19606468684492554823507,
      27869410607018449829887, 28518499930082815921663, 30168330516741023596543, 35041293895100411982967,
      39212932150208625594367, 45363262387468670484607, 45546842034530097485311, 45546842632128360292351,
      52312028114205820387327, 53917788955420250865421, 57036999860165631842623, 60336654983836014215167,
      60336660955433136406351, 71425588636049933614207, 87762156118087246450687, 87762416054060474957647,
      91093684069060194970621, 96363567882850084585471, 101141889185838745468927, 103892062574753683079167,
      107835577906855462346497, 114073671855294082177663, 114073999773451109268991, 117926762237962366222207,
      140165173746470093213623, 148273919618275713844207, 156608692452209862791167, 165925815675259499577343,
      202283778371677490937853, 228147346695684972445471, 235853524475924732444413, 239461034749679768948911,
      241345950371531281301503, 249497943131077687665343, 255308116139494302809983, 264999785091355018394623,
      271981677421906042716751, 296547835363798594927867, 296547839236551427688413, 331851631195988541304831,
      331851635537959957370323, 331851635704416170934271, 371358321973635051420991, 371358322303947430166527,
      407753232717003907530751, 415567061348713106505727, 442706750321874050220031, 456295952696918576534533,
      540157559966330609481727, 543963354843812085433501, 560660694985880372854783, 571404709088399468910847,
      593095670727597189855691, 627406998753661823172607, 658515961526949865406407, 663703262391977082609661,
      742716643947270102843391, 742716644607516903211183, 753362440862735168443087, 770908455605585512674931,
      791219425227363033347071, 836992449827293126197247, 855944496988117465063423, 884853459267654991628287,
      885413500643748100440061]
  else
    [202913604079687311403, 222800780807521697791, 314422407899058274303, 342821937246779184127,
      383634630657928331263, 421232720687428272127, 487300670404803166207, 527497616439822516223,
      574669824898593973831, 648147725985517666303, 891203123142730227457, 921302829984080986111,
      935394667426513682431, 942757631008264484863, 1149339649797187947661, 1197513616878056488663,
      1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527,
      1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463,
      2721148123422585257983, 3011361496229313396223, 4380161736887551497871, 4633559988187553595391,
      5185181805469602894847, 6493253910922105192447, 6586324892829310687651, 7542082625862726303871,
      8439961874473915773151, 9194717198377503581287, 9803234355530954362111, 10884592478940280645777,
      10953302443211727306751, 10970302006087645134847, 11514279657385052751871, 17383762203182467708417,
      17520646718308761651703, 17856397159012483403551, 18505519322966204489971, 19606468684492554823507,
      27869410607018449829887, 28518499930082815921663, 35041293895100411982967, 39212932150208625594367,
      43881208024350580539391, 45363262387468670484607, 45546842034530097485311, 45546842632128360292351,
      52312028114205820387327, 53917788955420250865421, 57036999860165631842623, 60336654983836014215167,
      60336660955433136406351, 71425588636049933614207, 87762156118087246450687, 91093684069060194970621,
      96363567882850084585471, 101141889185838745468927, 103892062574753683079167, 114073671855294082177663,
      114073999773451109268991, 117926762237962366222207, 140165173746470093213623, 156608692452209862791167,
      165925815675259499577343, 202283778371677490937853, 228147346695684972445471, 235853524475924732444413,
      239461034749679768948911, 241345950371531281301503, 249497943131077687665343, 255308116139494302809983,
      264999785091355018394623, 271981677421906042716751, 313703467884924846486031, 331851631195988541304831,
      331851635537959957370323, 371358321973635051420991, 371358322303947430166527, 407753232717003907530751,
      415567061348713106505727, 442706750321874050220031, 456295952696918576534533, 540157559966330609481727,
      543963354843812085433501, 560660694985880372854783, 571404709088399468910847, 593095678509320931910591,
      627406935769849692972061, 658515961526949865406407, 663703262391977082609661, 742716643947270102843391,
      753362440862735168443087, 770908455605585512674931, 785683723539058710806527, 791219425227363033347071,
      836992449827293126197247, 855944496988117465063423, 884853459267654991628287, 885413500643748100440061]

private theorem list_eq {b : ℕ} (hb : b ∈ partners) :
    (fifthList b).toFinset = eightFifthCandidates b ∧ (sixthList b).toFinset = eightSixthCandidates b := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl <;> decide +kernel

private theorem candidate_floors {b t u : ℕ} (hb : b ∈ partners)
    (ht : t ∈ eightFifthCandidates b) (hu : u ∈ eightSixthCandidates b) :
    117845041088275939327 ≤ t ∧ 177917354031751407391 ≤ u := by
  have h : ∀ b ∈ partners,
      (∀ t ∈ eightFifthCandidates b, 117845041088275939327 ≤ t) ∧
      (∀ u ∈ eightSixthCandidates b, 177917354031751407391 ≤ u) := by
    decide +kernel
  exact ⟨(h b hb).1 t ht, (h b hb).2 u hu⟩

private def independent (b : ℕ) (S : Finset ℕ) : Prop :=
  ∀ c ∈ free b, ((S.filter fun x => c ∣ x + 1).card ≤ 1)

private instance (b : ℕ) (S : Finset ℕ) : Decidable (independent b S) := by
  unfold independent
  infer_instance

private theorem independent_subset {b : ℕ} {S T : Finset ℕ} (hSub : S ⊆ T)
    (hDisjoint : ∀ c ∈ free b, ∀ x ∈ T, ∀ y ∈ T, c ∣ x + 1 → c ∣ y + 1 → x = y) :
    independent b S := by
  intro c hc
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxS, hxDiv⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hyDiv⟩ := Finset.mem_filter.mp hy
  exact hDisjoint c hc x (hSub hxS) y (hSub hyS) hxDiv hyDiv

private def sliceFive (b p q r s t : ℕ) : Bool :=
  if s < t ∧ independent b {p, q, r, s, t} then
    let A := (fiveProducts b p q r s t).1
    let B := (fiveProducts b p q r s t).2
    if 2 * B ≤ A ∨ belowFive A B t then true else
      let high := A / (2 * B - A)
      let step := scaledDen B - scaledNum A
      let low := (scaledNum A - 1) / step
      (sixthList b).all fun u =>
        if t < u then
          decide ((u ≤ high ∨ (0 < step ∧ low < u)) ∨ ¬ independent b {p, q, r, s, t, u})
        else true
  else true

private def sliceFour (b p q r s : ℕ) : Bool :=
  if r < s ∧ independent b {p, q, r, s} then
    if belowFour (fourProducts b p q r s).1 (fourProducts b p q r s).2 s then true else
      (fifthList b).all (sliceFive b p q r s)
  else true

private def row (b p : ℕ) : Bool :=
  (secondList b).all fun q =>
    if compatible b p q then
      (thirdList b).all fun r =>
        if q < r ∧ independent b {p, q, r} then
          (fourthList b).all (sliceFour b p q r)
        else true
    else true

private theorem row_checked {b : ℕ} (hb : b ∈ partners) (i : Fin (firstList b).length) :
    row b ((firstList b).get i) = true := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  rcases hb with rfl | rfl
  all_goals fin_cases i <;> decide +kernel

/-- A gap below abundance two for six ordered exterior primes in the short tables. -/
theorem six_prefix_gap {b p q r s t u : ℕ} (hb : b ∈ partners)
    (hPair : (p, q) ∈ weightedSecondPairs b)
    (hrList : r ∈ secondCandidates b) (hsList : s ∈ shortFourthCandidates b)
    (ht : t ∈ eightFifthCandidates b) (hu : u ∈ eightSixthCandidates b)
    (hsFloor : fifthCoreFloor b ≤ s) (hqr : q < r) (hrs : r < s) (hst : s < t) (htu : t < u)
    (hDisjoint : ∀ c ∈ free b, ∀ x ∈ ({p, q, r, s, t, u} : Finset ℕ),
      ∀ y ∈ ({p, q, r, s, t, u} : Finset ℕ), c ∣ x + 1 → c ∣ y + 1 → x = y) :
    2 ≤ (∏ x ∈ coreWith2179742219647188991 b, W x) * W p * W q * W r * W s * W t * W u ∨
      seedRatio 382 78 * (∏ x ∈ coreWith2179742219647188991 b, W x) * W p * W q * W r * W s *
        W t * W u ≤ 2 - 9 / (10 : ℚ) ^ 26 := by
  obtain ⟨hPairCases, _, hqWeighted⟩ := Finset.mem_filter.mp hPair
  obtain ⟨hProduct, hCompat⟩ := Finset.mem_filter.mp hPairCases
  obtain ⟨hpFar, hqSecond⟩ := Finset.mem_product.mp hProduct
  have hpq := (show compatible b p q from hCompat).1
  have hsSecond := (Finset.mem_filter.mp hsList).1
  have htList : t ∈ fifthList b := List.mem_toFinset.mp ((list_eq hb).1.symm ▸ ht)
  have huList : u ∈ sixthList b := List.mem_toFinset.mp ((list_eq hb).2.symm ▸ hu)
  have hInd3 : independent b {p, q, r} :=
    independent_subset (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto) hDisjoint
  have hInd4 : independent b {p, q, r, s} :=
    independent_subset (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto) hDisjoint
  have hInd5 : independent b {p, q, r, s, t} :=
    independent_subset (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      tauto) hDisjoint
  have hInd6 : independent b {p, q, r, s, t, u} := independent_subset (fun _ hx => hx) hDisjoint
  have hpFloor := far_floor b hb p hpFar
  have hpPos : 0 < p := (by decide : 0 < 58922351164924629223).trans_le hpFloor
  have hqPos := hpPos.trans hpq
  have hrPos := hqPos.trans hqr
  have hsPos := hrPos.trans hrs
  have htPos := hsPos.trans hst
  have huPos := htPos.trans htu
  let A4 := (fourProducts b p q r s).1
  let B4 := (fourProducts b p q r s).2
  let A5 := (fiveProducts b p q r s t).1
  let B5 := (fiveProducts b p q r s t).2
  have hCorePos : 0 < (coreProducts b).2 := by
    have h : ∀ b ∈ partners, 0 < (coreProducts b).2 := by decide +kernel
    exact h b hb
  have hB4 : 0 < B4 := mul_pos (mul_pos (mul_pos (mul_pos hCorePos hpPos) hqPos) hrPos) hsPos
  have hB5 : 0 < B5 := mul_pos hB4 htPos
  let raw5 := (∏ x ∈ coreWith2179742219647188991 b, W x) * W p * W q * W r * W s * W t
  have hRaw5 : raw5 = (A5 : ℚ) / B5 := product_ratio hb hpPos hqPos hrPos hsPos htPos
  have hRaw6 : raw5 * W u = (((A5 * (u + 1) : ℕ) : ℚ) / ((B5 * u : ℕ) : ℚ)) := by
    rw [hRaw5, ratio_weight huPos]
  suffices h : 2 ≤ raw5 * W u ∨ seedRatio 382 78 * (raw5 * W u) ≤ 2 - 9 / (10 : ℚ) ^ 26 by
    simpa only [raw5, mul_assoc] using h
  obtain ⟨htFloor, huFloor⟩ := candidate_floors hb ht hu
  have hqFloor := (second_data hb hqSecond hqWeighted).1
  have hrFloor : 70243201813508792023 ≤ r := by
    by_cases h : r < 4000000000000000000000
    · exact (third_data hb hrList h (hqFloor.trans_lt hqr)).2
    · omega
  by_cases hBand : 120000000000000000000 ≤ p ∨ 160000000000000000000 ≤ q ∨
      260000000000000000000 ≤ r ∨ 1900000000000000000000 ≤ s
  · right
    simpa only [raw5, mul_assoc] using gap_of_band hb hpFloor hqFloor hrFloor huFloor hpq hqr hrs hst htu hBand
  push Not at hBand
  obtain ⟨hpHi, hqHi, hrHi, hsHi⟩ := hBand
  have hp : p ∈ firstList b := List.mem_filter.mpr ⟨List.mem_toFinset.mp hpFar, decide_eq_true hpHi⟩
  have hq : q ∈ secondList b := List.mem_filter.mpr ⟨List.mem_toFinset.mp hqSecond, decide_eq_true hqHi⟩
  have hr : r ∈ thirdList b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hrList, decide_eq_true hrHi⟩
  have hs : s ∈ fourthList b :=
    List.mem_filter.mpr ⟨List.mem_toFinset.mp hsSecond, decide_eq_true ⟨hsFloor, hsHi⟩⟩
  by_cases hFour : belowFour A4 B4 s
  · right
    rw [hRaw5]
    have hF : ((A4 : ℚ) / B4) * W t = (A5 : ℚ) / B5 := ratio_weight htPos
    rw [← hF]
    exact below_four_sound hB4 (max_le hst.le htFloor) (max_le (hst.trans htu).le huFloor) hFour
  by_cases hFive : belowFive A5 B5 t
  · right
    rw [hRaw5]
    exact below_five_sound hB5 (max_le htu.le huFloor) hFive
  have hDen : (0 : ℚ) < ((B5 * u : ℕ) : ℚ) := by exact_mod_cast Nat.mul_pos hB5 huPos
  by_cases hAbove : 2 * B5 ≤ A5
  · left
    rw [hRaw6]
    apply (le_div_iff₀ hDen).mpr
    have hInt : 2 * (B5 * u) ≤ A5 * (u + 1) := by
      simpa only [mul_assoc] using Nat.mul_le_mul hAbove (Nat.le_succ u)
    exact_mod_cast hInt
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
  have hRow := row_checked hb i
  rw [hi] at hRow
  have hQ := List.all_eq_true.mp hRow q hq
  rw [if_pos hCompat] at hQ
  have hR := List.all_eq_true.mp hQ r hr
  have hRC : q < r ∧ independent b {p, q, r} := ⟨hqr, hInd3⟩
  rw [if_pos hRC] at hR
  have hS := List.all_eq_true.mp hR s hs
  have hSC : r < s ∧ independent b {p, q, r, s} := ⟨hrs, hInd4⟩
  simp only [sliceFour, if_pos hSC, if_neg (show ¬ belowFour (fourProducts b p q r s).1
    (fourProducts b p q r s).2 s from hFour)] at hS
  have hT := List.all_eq_true.mp hS t htList
  have hTC : s < t ∧ independent b {p, q, r, s, t} := ⟨hst, hInd5⟩
  have hSkip : ¬ (2 * (fiveProducts b p q r s t).2 ≤ (fiveProducts b p q r s t).1 ∨
      belowFive (fiveProducts b p q r s t).1 (fiveProducts b p q r s t).2 t) :=
    fun h => h.elim hAbove hFive
  simp only [sliceFive, if_pos hTC, if_neg hSkip] at hT
  have hU := List.all_eq_true.mp hT u huList
  rw [if_pos htu] at hU
  have hThresholds : (u ≤ A5 / (2 * B5 - A5) ∨
      (0 < scaledDen B5 - scaledNum A5 ∧ (scaledNum A5 - 1) / (scaledDen B5 - scaledNum A5) < u)) ∨
      ¬ independent b {p, q, r, s, t, u} := of_decide_eq_true hU
  have hInt := integer_gap_of_thresholds (lt_of_not_ge hAbove) (hThresholds.resolve_right (not_not_intro hInd6))
  rcases hInt with hHigh | hLow
  · left
    rw [hRaw6]
    exact (le_div_iff₀ hDen).mpr (by exact_mod_cast hHigh)
  · right
    rw [hRaw6]
    exact rational_low (Nat.mul_pos hB5 huPos) hLow

end OMA.Erdos1052Z11EightExteriorSixGapSieve
