import Erdos1052Z11FarNineCatalogData
import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11DivisorsAfter2179742219647188991
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11ShortElevenPrefixNondivisibility

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeTree farNinePrimeList)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeTree nearNinePrimeList)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3
  nearNinePrimeTreePart4 nearNinePrimeTreePart5 nearNinePrimeTreePart6
  nearNinePrimeTreePart7 nearNinePrimeTreePart8 from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 9000000
set_option exponentiation.threshold 1024

private def y382 : ℕ := 531674583791758944183285278787289074980194243442477556282039805871991725116115649785964566329336508743961711075162000899422699567331244688259232617049108317978127632692895977799043720590322967588265431981878805335720162051318587786063400123810882322860326512170699543803362882825148699090171013266293786770835146366799906600703951425128091964065812128638782003283478183325930501173495611489011401
private def y386 : ℕ := 7784247581295142701787479766724699346785023918241313901525344797771830847425049228516307215627815824520343411851446855168447744365296753480803424746215994883517766670256690010955799113162918568459794189646687588920278892593355443775754241212715128088998040464691212020825035967443002103379193805231807332111797377956317432540906552815300394445887555375400407310073404082074948467681149247810615921921

private theorem y382_value : (1 + 11 ^ (382 : ℕ)) / 122 = y382 := by decide +kernel
private theorem y386_value : (1 + 11 ^ (386 : ℕ)) / 122 = y386 := by decide +kernel

private def shortElevenCell (p : ℕ) : Bool :=
  decide (y382 % p ≠ 0) && decide (y386 % p ≠ 0)

private def shortElevenTreeCheck : CoreTree → Bool
  | .leaf values => values.all shortElevenCell
  | .branch _ _ left right => shortElevenTreeCheck left && shortElevenTreeCheck right

private theorem short_cell_of_mem {tree : CoreTree} (hCheck : shortElevenTreeCheck tree = true)
    {p : ℕ} (hp : p ∈ tree.toList) : shortElevenCell p = true := by
  induction tree with
  | leaf values => exact List.all_eq_true.mp hCheck p hp
  | branch size pivot left right ihLeft ihRight =>
    obtain ⟨hLeft, hRight⟩ := Bool.and_eq_true_iff.mp hCheck
    rcases List.mem_append.mp hp with hMem | hMem
    · exact ihLeft hLeft hMem
    · exact ihRight hRight hMem

private theorem short_not_dvd_of_cell {p e : ℕ} (hCell : shortElevenCell p = true)
    (heShort : e = 382 ∨ e = 386) : ¬ p ∣ (1 + 11 ^ e) / 122 := by
  obtain ⟨h382, h386⟩ := Bool.and_eq_true_iff.mp hCell
  rcases heShort with rfl | rfl
  · rw [y382_value, Nat.dvd_iff_mod_eq_zero]
    exact of_decide_eq_true h382
  · rw [y386_value, Nat.dvd_iff_mod_eq_zero]
    exact of_decide_eq_true h386

private theorem short_checked_branch {size pivot : ℕ} {left right : CoreTree}
    (hLeft : shortElevenTreeCheck left = true) (hRight : shortElevenTreeCheck right = true) :
    shortElevenTreeCheck (.branch size pivot left right) = true :=
  Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

private theorem far_tree_checked : shortElevenTreeCheck farNinePrimeTree = true := by
  decide +kernel

private theorem near_part_1_checked : shortElevenTreeCheck nearNinePrimeTreePart1 = true := by
  decide +kernel

private theorem near_part_2_checked : shortElevenTreeCheck nearNinePrimeTreePart2 = true := by
  decide +kernel

private theorem near_part_3_checked : shortElevenTreeCheck nearNinePrimeTreePart3 = true := by
  decide +kernel

private theorem near_part_4_checked : shortElevenTreeCheck nearNinePrimeTreePart4 = true := by
  decide +kernel

private theorem near_part_5_checked : shortElevenTreeCheck nearNinePrimeTreePart5 = true := by
  decide +kernel

private theorem near_part_6_checked : shortElevenTreeCheck nearNinePrimeTreePart6 = true := by
  decide +kernel

private theorem near_part_7_checked : shortElevenTreeCheck nearNinePrimeTreePart7 = true := by
  decide +kernel

private theorem near_part_8_checked : shortElevenTreeCheck nearNinePrimeTreePart8 = true := by
  decide +kernel

private theorem near_tree_checked : shortElevenTreeCheck nearNinePrimeTree = true :=
  @short_checked_branch 7150 52976280099104918601852716301048997 _ _
    (@short_checked_branch 3575 155584290694644343131942246416383 _ _
      (@short_checked_branch 1787 555744822012244173745307767807 _ _
        near_part_1_checked
        near_part_2_checked)
      (@short_checked_branch 1788 3919552781254213051187031355534927 _ _
        near_part_3_checked
        near_part_4_checked))
    (@short_checked_branch 3575 2759365161742270170970266233944408063 _ _
      (@short_checked_branch 1787 439898402831351004766838391299663251 _ _
        near_part_5_checked
        near_part_6_checked)
      (@short_checked_branch 1788 12820296468332833691689467445196020543 _ _
        near_part_7_checked
        near_part_8_checked))

private theorem close_cells_checked : ∀ c ∈ closePrimes, shortElevenCell c = true := by
  decide +kernel

/-- The far prefix catalog excludes divisors of either short eleven quotient. -/
theorem far_nine_prime_not_dvd_short_eleven {p e : ℕ}
    (hp : p ∈ farNinePrimeList) (heShort : e = 382 ∨ e = 386) :
    ¬ p ∣ (1 + 11 ^ e) / 122 :=
  short_not_dvd_of_cell (short_cell_of_mem far_tree_checked hp) heShort

/-- The near prefix catalog excludes divisors of either short eleven quotient. -/
theorem near_nine_prime_not_dvd_short_eleven {p e : ℕ}
    (hp : p ∈ nearNinePrimeList) (heShort : e = 382 ∨ e = 386) :
    ¬ p ∣ (1 + 11 ^ e) / 122 :=
  short_not_dvd_of_cell (short_cell_of_mem near_tree_checked hp) heShort

/-- Both close primes are absent from either short eleven quotient. -/
theorem close_prime_not_dvd_short_eleven {p e : ℕ}
    (hp : p ∈ closePrimes) (heShort : e = 382 ∨ e = 386) :
    ¬ p ∣ (1 + 11 ^ e) / 122 :=
  short_not_dvd_of_cell (close_cells_checked p hp) heShort

#print axioms far_nine_prime_not_dvd_short_eleven
#print axioms near_nine_prime_not_dvd_short_eleven
#print axioms close_prime_not_dvd_short_eleven

end OMA.Erdos1052Z11ShortElevenPrefixNondivisibility
