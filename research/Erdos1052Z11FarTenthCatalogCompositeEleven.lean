import Erdos1052Z11FarTenthShapeWindow
import Erdos1052Z11NearCoreOnlyCompositeElevenSoundness

namespace OMA.Erdos1052Z11FarTenthCatalogCompositeEleven

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarTenthShapeCatalog
open OMA.Erdos1052Z11CompositeElevenHalfDataAtTwenty (compositeElevenHalfIndicesAtTwenty)
open OMA.Erdos1052Z11ElevenGcdResidueCheck (elevenGcdResidueCheck)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenRows
  (compositeElevenIndexProduct coreOnlyCompositeElevenCheck)
open OMA.Erdos1052Z11NearCoreOnlyCompositeElevenSoundness
  (not_dvd_composite_eleven_of_checked_candidate)

set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def check (p : ℕ) : Bool := elevenGcdResidueCheck compositeElevenIndexProduct p

private theorem core_check_of_residue_check {p : ℕ} (hCheck : check p = true) :
    coreOnlyCompositeElevenCheck p = true := by
  unfold coreOnlyCompositeElevenCheck
  split
  · rfl
  · split
    · exact hCheck
    · rfl

private theorem branch_checked (tree left right : CoreTree) (size pivot : ℕ)
    (hTree : tree = CoreTree.branch size pivot left right)
    (hLeft : left.toList.all check = true) (hRight : right.toList.all check = true) :
    tree.toList.all check = true := by
  subst tree
  change (left.toList ++ right.toList).all check = true
  simp only [List.all_append, hLeft, hRight, Bool.true_and]

private theorem block00_checked : farTenthShapeDataBlock0.toList.all check = true := by
  decide +kernel

private theorem block01_checked : farTenthShapeDataBlock1.toList.all check = true := by
  decide +kernel

private theorem block02_checked : farTenthShapeDataBlock2.toList.all check = true := by
  decide +kernel

private theorem block03_checked : farTenthShapeDataBlock3.toList.all check = true := by
  decide +kernel

private theorem block04_checked : farTenthShapeDataBlock4.toList.all check = true := by
  decide +kernel

private theorem block05_checked : farTenthShapeDataBlock5.toList.all check = true := by
  decide +kernel

private theorem block06_checked : farTenthShapeDataBlock6.toList.all check = true := by
  decide +kernel

private theorem block07_checked : farTenthShapeDataBlock7.toList.all check = true := by
  decide +kernel

private theorem block08_checked : farTenthShapeDataBlock8.toList.all check = true := by
  decide +kernel

private theorem block09_checked : farTenthShapeDataBlock9.toList.all check = true := by
  decide +kernel

private theorem block10_checked : farTenthShapeDataBlock10.toList.all check = true := by
  decide +kernel

private theorem block11_checked : farTenthShapeDataBlock11.toList.all check = true := by
  decide +kernel

private theorem block12_checked : farTenthShapeDataBlock12.toList.all check = true := by
  decide +kernel

private theorem block13_checked : farTenthShapeDataBlock13.toList.all check = true := by
  decide +kernel

private theorem block14_checked : farTenthShapeDataBlock14.toList.all check = true := by
  decide +kernel

private theorem block15_checked : farTenthShapeDataBlock15.toList.all check = true := by
  decide +kernel

private theorem block16_checked : farTenthShapeDataBlock16.toList.all check = true := by
  decide +kernel

private theorem block17_checked : farTenthShapeDataBlock17.toList.all check = true := by
  decide +kernel

private theorem block18_checked : farTenthShapeDataBlock18.toList.all check = true := by
  decide +kernel

private theorem block19_checked : farTenthShapeDataBlock19.toList.all check = true := by
  decide +kernel

private theorem block20_checked : farTenthShapeDataBlock20.toList.all check = true := by
  decide +kernel

private theorem block21_checked : farTenthShapeDataBlock21.toList.all check = true := by
  decide +kernel

private theorem block22_checked : farTenthShapeDataBlock22.toList.all check = true := by
  decide +kernel

private theorem block23_checked : farTenthShapeDataBlock23.toList.all check = true := by
  decide +kernel

private theorem block24_checked : farTenthShapeDataBlock24.toList.all check = true := by
  decide +kernel

private theorem block25_checked : farTenthShapeDataBlock25.toList.all check = true := by
  decide +kernel

private theorem block26_checked : farTenthShapeDataBlock26.toList.all check = true := by
  decide +kernel

private theorem block27_checked : farTenthShapeDataBlock27.toList.all check = true := by
  decide +kernel

private theorem block28_checked : farTenthShapeDataBlock28.toList.all check = true := by
  decide +kernel

private theorem block29_checked : farTenthShapeDataBlock29.toList.all check = true := by
  decide +kernel

private theorem block30_checked : farTenthShapeDataBlock30.toList.all check = true := by
  decide +kernel

private theorem block31_checked : farTenthShapeDataBlock31.toList.all check = true := by
  decide +kernel

private theorem block32_checked : farTenthShapeDataBlock32.toList.all check = true := by
  decide +kernel

private theorem block33_checked : farTenthShapeDataBlock33.toList.all check = true := by
  decide +kernel

private theorem block34_checked : farTenthShapeDataBlock34.toList.all check = true := by
  decide +kernel

private theorem block35_checked : farTenthShapeDataBlock35.toList.all check = true := by
  decide +kernel

private theorem block36_checked : farTenthShapeDataBlock36.toList.all check = true := by
  decide +kernel

private def branch00 : CoreTree := .branch 2048 1979011154100525515871 farTenthShapeDataBlock0 farTenthShapeDataBlock1

private theorem branch00_checked : branch00.toList.all check = true :=
  branch_checked branch00 farTenthShapeDataBlock0 farTenthShapeDataBlock1 2048 1979011154100525515871 rfl
    block00_checked block01_checked

private def branch01 : CoreTree := .branch 2048 120672976769057854062463 farTenthShapeDataBlock2 farTenthShapeDataBlock3

private theorem branch01_checked : branch01.toList.all check = true :=
  branch_checked branch01 farTenthShapeDataBlock2 farTenthShapeDataBlock3 2048 120672976769057854062463 rfl
    block02_checked block03_checked

private def branch02 : CoreTree := .branch 4096 20740667882181818667007 branch00 branch01

private theorem branch02_checked : branch02.toList.all check = true :=
  branch_checked branch02 branch00 branch01 4096 20740667882181818667007 rfl
    branch00_checked branch01_checked

private def branch03 : CoreTree := .branch 2048 1571367446346392433373183 farTenthShapeDataBlock4 farTenthShapeDataBlock5

private theorem branch03_checked : branch03.toList.all check = true :=
  branch_checked branch03 farTenthShapeDataBlock4 farTenthShapeDataBlock5 2048 1571367446346392433373183 rfl
    block04_checked block05_checked

private def branch04 : CoreTree := .branch 2048 21238504683785680611966975 farTenthShapeDataBlock7 farTenthShapeDataBlock8

private theorem branch04_checked : branch04.toList.all check = true :=
  branch_checked branch04 farTenthShapeDataBlock7 farTenthShapeDataBlock8 2048 21238504683785680611966975 rfl
    block07_checked block08_checked

private def branch05 : CoreTree := .branch 3072 10038511847735077893029887 farTenthShapeDataBlock6 branch04

private theorem branch05_checked : branch05.toList.all check = true :=
  branch_checked branch05 farTenthShapeDataBlock6 branch04 3072 10038511847735077893029887 rfl
    block06_checked branch04_checked

private def branch06 : CoreTree := .branch 5120 4206870398127152111363743 branch03 branch05

private theorem branch06_checked : branch06.toList.all check = true :=
  branch_checked branch06 branch03 branch05 5120 4206870398127152111363743 rfl
    branch03_checked branch05_checked

private def branch07 : CoreTree := .branch 9216 482691907076231416249855 branch02 branch06

private theorem branch07_checked : branch07.toList.all check = true :=
  branch_checked branch07 branch02 branch06 9216 482691907076231416249855 rfl
    branch02_checked branch06_checked

private def branch08 : CoreTree := .branch 2048 83020440615525505820354167 farTenthShapeDataBlock9 farTenthShapeDataBlock10

private theorem branch08_checked : branch08.toList.all check = true :=
  branch_checked branch08 farTenthShapeDataBlock9 farTenthShapeDataBlock10 2048 83020440615525505820354167 rfl
    block09_checked block10_checked

private def branch09 : CoreTree := .branch 2048 259393692121570468394172411 farTenthShapeDataBlock11 farTenthShapeDataBlock12

private theorem branch09_checked : branch09.toList.all check = true :=
  branch_checked branch09 farTenthShapeDataBlock11 farTenthShapeDataBlock12 2048 259393692121570468394172411 rfl
    block11_checked block12_checked

private def branch10 : CoreTree := .branch 4096 151832057239396423378470783 branch08 branch09

private theorem branch10_checked : branch10.toList.all check = true :=
  branch_checked branch10 branch08 branch09 4096 151832057239396423378470783 rfl
    branch08_checked branch09_checked

private def branch11 : CoreTree := .branch 2048 679632149606511790625128447 farTenthShapeDataBlock13 farTenthShapeDataBlock14

private theorem branch11_checked : branch11.toList.all check = true :=
  branch_checked branch11 farTenthShapeDataBlock13 farTenthShapeDataBlock14 2048 679632149606511790625128447 rfl
    block13_checked block14_checked

private def branch12 : CoreTree := .branch 2048 2429319899175414822992432335 farTenthShapeDataBlock16 farTenthShapeDataBlock17

private theorem branch12_checked : branch12.toList.all check = true :=
  branch_checked branch12 farTenthShapeDataBlock16 farTenthShapeDataBlock17 2048 2429319899175414822992432335 rfl
    block16_checked block17_checked

private def branch13 : CoreTree := .branch 3072 1670157263019339853666381855 farTenthShapeDataBlock15 branch12

private theorem branch13_checked : branch13.toList.all check = true :=
  branch_checked branch13 farTenthShapeDataBlock15 branch12 3072 1670157263019339853666381855 rfl
    block15_checked branch12_checked

private def branch14 : CoreTree := .branch 5120 1106239516795141371816853261 branch11 branch13

private theorem branch14_checked : branch14.toList.all check = true :=
  branch_checked branch14 branch11 branch13 5120 1106239516795141371816853261 rfl
    branch11_checked branch13_checked

private def branch15 : CoreTree := .branch 9216 425541888306191085892268031 branch10 branch14

private theorem branch15_checked : branch15.toList.all check = true :=
  branch_checked branch15 branch10 branch14 9216 425541888306191085892268031 rfl
    branch10_checked branch14_checked

private def branch16 : CoreTree := .branch 18432 42477009370165269879501631 branch07 branch15

private theorem branch16_checked : branch16.toList.all check = true :=
  branch_checked branch16 branch07 branch15 18432 42477009370165269879501631 rfl
    branch07_checked branch15_checked

private def branch17 : CoreTree := .branch 2048 5139718131399245416602533887 farTenthShapeDataBlock18 farTenthShapeDataBlock19

private theorem branch17_checked : branch17.toList.all check = true :=
  branch_checked branch17 farTenthShapeDataBlock18 farTenthShapeDataBlock19 2048 5139718131399245416602533887 rfl
    block18_checked block19_checked

private def branch18 : CoreTree := .branch 2048 10279435235653217369654246911 farTenthShapeDataBlock20 farTenthShapeDataBlock21

private theorem branch18_checked : branch18.toList.all check = true :=
  branch_checked branch18 farTenthShapeDataBlock20 farTenthShapeDataBlock21 2048 10279435235653217369654246911 rfl
    block20_checked block21_checked

private def branch19 : CoreTree := .branch 4096 7417523790639563283937779711 branch17 branch18

private theorem branch19_checked : branch19.toList.all check = true :=
  branch_checked branch19 branch17 branch18 4096 7417523790639563283937779711 rfl
    branch17_checked branch18_checked

private def branch20 : CoreTree := .branch 2048 19282719561527219899870261503 farTenthShapeDataBlock22 farTenthShapeDataBlock23

private theorem branch20_checked : branch20.toList.all check = true :=
  branch_checked branch20 farTenthShapeDataBlock22 farTenthShapeDataBlock23 2048 19282719561527219899870261503 rfl
    block22_checked block23_checked

private def branch21 : CoreTree := .branch 2048 43496457595049236356609173487 farTenthShapeDataBlock25 farTenthShapeDataBlock26

private theorem branch21_checked : branch21.toList.all check = true :=
  branch_checked branch21 farTenthShapeDataBlock25 farTenthShapeDataBlock26 2048 43496457595049236356609173487 rfl
    block25_checked block26_checked

private def branch22 : CoreTree := .branch 3072 33943494730081706097825349401 farTenthShapeDataBlock24 branch21

private theorem branch22_checked : branch22.toList.all check = true :=
  branch_checked branch22 farTenthShapeDataBlock24 branch21 3072 33943494730081706097825349401 rfl
    block24_checked branch21_checked

private def branch23 : CoreTree := .branch 5120 25261131139081852573573709791 branch20 branch22

private theorem branch23_checked : branch23.toList.all check = true :=
  branch_checked branch23 branch20 branch22 5120 25261131139081852573573709791 rfl
    branch20_checked branch22_checked

private def branch24 : CoreTree := .branch 9216 14134223449023173883274656823 branch19 branch23

private theorem branch24_checked : branch24.toList.all check = true :=
  branch_checked branch24 branch19 branch23 9216 14134223449023173883274656823 rfl
    branch19_checked branch23_checked

private def branch25 : CoreTree := .branch 2048 73486926950056295841629077495 farTenthShapeDataBlock27 farTenthShapeDataBlock28

private theorem branch25_checked : branch25.toList.all check = true :=
  branch_checked branch25 farTenthShapeDataBlock27 farTenthShapeDataBlock28 2048 73486926950056295841629077495 rfl
    block27_checked block28_checked

private def branch26 : CoreTree := .branch 2048 151937783881488616339782029311 farTenthShapeDataBlock30 farTenthShapeDataBlock31

private theorem branch26_checked : branch26.toList.all check = true :=
  branch_checked branch26 farTenthShapeDataBlock30 farTenthShapeDataBlock31 2048 151937783881488616339782029311 rfl
    block30_checked block31_checked

private def branch27 : CoreTree := .branch 3072 119615258326386590714218184703 farTenthShapeDataBlock29 branch26

private theorem branch27_checked : branch27.toList.all check = true :=
  branch_checked branch27 farTenthShapeDataBlock29 branch26 3072 119615258326386590714218184703 rfl
    block29_checked branch26_checked

private def branch28 : CoreTree := .branch 5120 95518652116171992843677335551 branch25 branch27

private theorem branch28_checked : branch28.toList.all check = true :=
  branch_checked branch28 branch25 branch27 5120 95518652116171992843677335551 rfl
    branch25_checked branch27_checked

private def branch29 : CoreTree := .branch 2048 237361440507524610678808444443 farTenthShapeDataBlock32 farTenthShapeDataBlock33

private theorem branch29_checked : branch29.toList.all check = true :=
  branch_checked branch29 farTenthShapeDataBlock32 farTenthShapeDataBlock33 2048 237361440507524610678808444443 rfl
    block32_checked block33_checked

private def branch30 : CoreTree := .branch 1882 427560302254873008847930877385 farTenthShapeDataBlock35 farTenthShapeDataBlock36

private theorem branch30_checked : branch30.toList.all check = true :=
  branch_checked branch30 farTenthShapeDataBlock35 farTenthShapeDataBlock36 1882 427560302254873008847930877385 rfl
    block35_checked block36_checked

private def branch31 : CoreTree := .branch 2906 359723109243826866510104625151 farTenthShapeDataBlock34 branch30

private theorem branch31_checked : branch31.toList.all check = true :=
  branch_checked branch31 farTenthShapeDataBlock34 branch30 2906 359723109243826866510104625151 rfl
    block34_checked branch30_checked

private def branch32 : CoreTree := .branch 4954 293947674452757248923288813567 branch29 branch31

private theorem branch32_checked : branch32.toList.all check = true :=
  branch_checked branch32 branch29 branch31 4954 293947674452757248923288813567 rfl
    branch29_checked branch31_checked

private def branch33 : CoreTree := .branch 10074 191037301732797726003027771135 branch28 branch32

private theorem branch33_checked : branch33.toList.all check = true :=
  branch_checked branch33 branch28 branch32 10074 191037301732797726003027771135 rfl
    branch28_checked branch32_checked

private def branch34 : CoreTree := .branch 19290 56536899471689974209729881727 branch24 branch33

private theorem branch34_checked : branch34.toList.all check = true :=
  branch_checked branch34 branch24 branch33 19290 56536899471689974209729881727 rfl
    branch24_checked branch33_checked

private theorem far_tenth_catalog_checked : farTenthShapeList.all check = true :=
  branch_checked farTenthShapeTree branch16 branch34 37722 3533556216982421560716230655 rfl
    branch16_checked branch34_checked

/-- A prime in the far tenth exterior list divides no eleven seed at a
composite half-index from the bounded catalog. -/
theorem far_tenth_catalog_not_dvd_composite_eleven {p t : ℕ}
    (hp : p.Prime) (hCat : p ∈ farTenthShapeList)
    (ht : t ∈ compositeElevenHalfIndicesAtTwenty) : ¬ p ∣ 1 + 11 ^ (2 * t) := by
  have hRange : farTenthShapeFloor ≤ p ∧ p < farTenthShapeLimit :=
    (CoreTree.valid_spec far_tenth_shape_tree_valid).2.2 p hCat
  have hLo : 25364273089539473407 ≤ p :=
    (by decide : 25364273089539473407 ≤ farTenthShapeFloor).trans hRange.1
  have hHi : p ≤ 10 ^ 45 - 36 :=
    hRange.2.le.trans (by decide : farTenthShapeLimit ≤ 10 ^ 45 - 36)
  have hCheck := List.all_eq_true.mp far_tenth_catalog_checked p hCat
  exact not_dvd_composite_eleven_of_checked_candidate hp hLo hHi ht
    (core_check_of_residue_check hCheck)

#print axioms far_tenth_catalog_not_dvd_composite_eleven

end OMA.Erdos1052Z11FarTenthCatalogCompositeEleven
