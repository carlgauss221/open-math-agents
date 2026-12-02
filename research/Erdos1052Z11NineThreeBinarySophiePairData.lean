import Erdos1052Z11NineThreeBinarySophiePairDataPart00
import Erdos1052Z11NineThreeBinarySophiePairDataPart01
import Erdos1052Z11NineThreeBinarySophiePairDataPart02
import Erdos1052Z11NineThreeBinarySophiePairDataPart03
import Erdos1052Z11NineThreeBinarySophiePairDataPart04
import Erdos1052Z11NineThreeBinarySophiePairDataPart05
import Erdos1052Z11NineThreeBinarySophiePairDataPart06
import Erdos1052Z11NineThreeBinarySophiePairDataPart07

namespace OMA.Erdos1052Z11NineThreeBinarySophiePairData

open OMA.Erdos1052Z11NineThreeBinarySophiePairCheck (PairBlock)

set_option Elab.async false
set_option maxRecDepth 20000

/-- Paired successor witnesses at 1222 distinct half-indices. -/
def pairedSophieRows : PairBlock 2503 106836 1222 :=
  (((pairedRowsPart00).append (pairedRowsPart01) (by decide) (by decide)).append ((pairedRowsPart02).append (pairedRowsPart03) (by decide) (by decide)) (by decide) (by decide)).append (((pairedRowsPart04).append (pairedRowsPart05) (by decide) (by decide)).append ((pairedRowsPart06).append (pairedRowsPart07) (by decide) (by decide)) (by decide) (by decide)) (by decide) (by decide)

def pairedSophieIndices : Finset ℕ := pairedSophieRows.indexSet

theorem paired_sophie_indices_card : pairedSophieIndices.card = 1222 :=
  pairedSophieRows.indexSet_card

#print axioms paired_sophie_indices_card

end OMA.Erdos1052Z11NineThreeBinarySophiePairData
