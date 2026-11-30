import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCert00
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCert01
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCert02
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCert03
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCert04
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCert05
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCert06
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCert07
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCert08
import Erdos1052Z11NearExactTwelveEighthBroadCatalogOmittedCert09

namespace OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog

set_option maxRecDepth 32000
set_option maxHeartbeats 0

theorem w_omitted_tree_checked : wOmittedTree.checked = true := by
  simp only [wOmittedTree, OmissionTree.checked, Bool.and_self,
    wOmittedChunk00_checked, wOmittedChunk01_checked, wOmittedChunk02_checked, wOmittedChunk03_checked,
    wOmittedChunk04_checked, wOmittedChunk05_checked, wOmittedChunk06_checked, wOmittedChunk07_checked,
    wOmittedChunk08_checked, wOmittedChunk09_checked, wOmittedChunk10_checked, wOmittedChunk11_checked,
    wOmittedChunk12_checked, wOmittedChunk13_checked, wOmittedChunk14_checked, wOmittedChunk15_checked,
    wOmittedChunk16_checked, wOmittedChunk17_checked, wOmittedChunk18_checked, wOmittedChunk19_checked,
    wOmittedChunk20_checked, wOmittedChunk21_checked, wOmittedChunk22_checked, wOmittedChunk23_checked,
    wOmittedChunk24_checked, wOmittedChunk25_checked, wOmittedChunk26_checked, wOmittedChunk27_checked,
    wOmittedChunk28_checked, wOmittedChunk29_checked, wOmittedChunk30_checked, wOmittedChunk31_checked,
    wOmittedChunk32_checked, wOmittedChunk33_checked, wOmittedChunk34_checked, wOmittedChunk35_checked,
    wOmittedChunk36_checked]

theorem w_omits_prime (x : ℕ) (hx : x.Prime) : wOmittedTree.contains x = false :=
  OmissionTree.omits_prime_eq_false w_omitted_tree_checked x hx

#print axioms w_omits_prime

end OMA.Erdos1052Z11NearExactTwelveEighthBroadCatalog
