import Erdos1052Z11NearFourPairLinkFirstChecks00
import Erdos1052Z11NearFourPairLinkFirstChecks01
import Erdos1052Z11NearFourPairLinkFirstChecks02
import Erdos1052Z11NearFourPairLinkFirstChecks03
import Erdos1052Z11NearFourPairLinkFirstChecks04
import Erdos1052Z11NearFourPairLinkFirstChecks05
import Erdos1052Z11NearFourPairLinkFirstChecks06
import Erdos1052Z11NearFourPairLinkFirstChecks07
import Erdos1052Z11NearFourPairLinkFirstChecks08
import Erdos1052Z11NearFourPairLinkFirstChecks09
import Erdos1052Z11NearFourPairLinkFirstChecks10
import Erdos1052Z11NearFourPairLinkSecondChecks00
import Erdos1052Z11NearFourPairLinkSecondChecks01
import Erdos1052Z11NearFourPairLinkSecondChecks02
import Erdos1052Z11NearFourPairLinkSecondChecks03
import Erdos1052Z11NearFourPairLinkSecondChecks04
import Erdos1052Z11NearFourPairLinkSecondChecks05
import Erdos1052Z11NearFourPairLinkSecondChecks06
import Erdos1052Z11NearFourPairLinkSecondChecks07
import Erdos1052Z11NearFourPairLinkSecondChecks08
import Erdos1052Z11NearFourPairLinkSecondChecks09
import Erdos1052Z11NearFourPairLinkSecondChecks10
import Erdos1052Z11NearFourPairLinkSecondChecks11

namespace OMA.Erdos1052Z11NearFourPairLinkChecks

private theorem leafChecks {test : Nat → Bool} {xs : List Nat} (h : xs.all test = true) :
    (NearLinkParts.leaf xs).check test = true := h

private theorem joinChecks {test : Nat → Bool} {cut : Nat} {left right : NearLinkParts}
    (hLeft : left.check test = true) (hRight : right.check test = true) :
    (NearLinkParts.branch cut left right).check test = true := by
  simp only [NearLinkParts.check, hLeft, hRight, Bool.and_self]

theorem firstParts_checked : firstParts.check (nearLinkCheckOddPart firstRows) = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (leafChecks firstPart00_checked)
    (joinChecks (leafChecks firstPart01_checked)
    (leafChecks firstPart02_checked)))
    (joinChecks (leafChecks firstPart03_checked)
    (joinChecks (leafChecks firstPart04_checked)
    (leafChecks firstPart05_checked))))
    (joinChecks (joinChecks (leafChecks firstPart06_checked)
    (joinChecks (leafChecks firstPart07_checked)
    (leafChecks firstPart08_checked)))
    (joinChecks (joinChecks (leafChecks firstPart09_checked)
    (leafChecks firstPart10_checked))
    (joinChecks (leafChecks firstPart11_checked)
    (leafChecks firstPart12_checked)))))
    (joinChecks (joinChecks (joinChecks (leafChecks firstPart13_checked)
    (joinChecks (leafChecks firstPart14_checked)
    (leafChecks firstPart15_checked)))
    (joinChecks (joinChecks (leafChecks firstPart16_checked)
    (leafChecks firstPart17_checked))
    (joinChecks (leafChecks firstPart18_checked)
    (leafChecks firstPart19_checked))))
    (joinChecks (joinChecks (leafChecks firstPart20_checked)
    (joinChecks (leafChecks firstPart21_checked)
    (leafChecks firstPart22_checked)))
    (joinChecks (joinChecks (leafChecks firstPart23_checked)
    (leafChecks firstPart24_checked))
    (joinChecks (leafChecks firstPart25_checked)
    (leafChecks firstPart26_checked))))))
    (joinChecks (joinChecks (joinChecks (joinChecks (leafChecks firstPart27_checked)
    (joinChecks (leafChecks firstPart28_checked)
    (leafChecks firstPart29_checked)))
    (joinChecks (joinChecks (leafChecks firstPart30_checked)
    (leafChecks firstPart31_checked))
    (joinChecks (leafChecks firstPart32_checked)
    (leafChecks firstPart33_checked))))
    (joinChecks (joinChecks (leafChecks firstPart34_checked)
    (joinChecks (leafChecks firstPart35_checked)
    (leafChecks firstPart36_checked)))
    (joinChecks (joinChecks (leafChecks firstPart37_checked)
    (leafChecks firstPart38_checked))
    (joinChecks (leafChecks firstPart39_checked)
    (leafChecks firstPart40_checked)))))
    (joinChecks (joinChecks (joinChecks (leafChecks firstPart41_checked)
    (joinChecks (leafChecks firstPart42_checked)
    (leafChecks firstPart43_checked)))
    (joinChecks (joinChecks (leafChecks firstPart44_checked)
    (leafChecks firstPart45_checked))
    (joinChecks (leafChecks firstPart46_checked)
    (leafChecks firstPart47_checked))))
    (joinChecks (joinChecks (leafChecks firstPart48_checked)
    (joinChecks (leafChecks firstPart49_checked)
    (leafChecks firstPart50_checked)))
    (joinChecks (joinChecks (leafChecks firstPart51_checked)
    (leafChecks firstPart52_checked))
    (joinChecks (leafChecks firstPart53_checked)
    (leafChecks firstPart54_checked)))))))

theorem secondParts_checked : secondParts.check (nearLinkCheckOddPart secondRows) = true :=
  (joinChecks (joinChecks (joinChecks (joinChecks (joinChecks (leafChecks secondPart00_checked)
    (joinChecks (leafChecks secondPart01_checked)
    (leafChecks secondPart02_checked)))
    (joinChecks (joinChecks (leafChecks secondPart03_checked)
    (leafChecks secondPart04_checked))
    (joinChecks (leafChecks secondPart05_checked)
    (leafChecks secondPart06_checked))))
    (joinChecks (joinChecks (leafChecks secondPart07_checked)
    (joinChecks (leafChecks secondPart08_checked)
    (leafChecks secondPart09_checked)))
    (joinChecks (joinChecks (leafChecks secondPart10_checked)
    (leafChecks secondPart11_checked))
    (joinChecks (leafChecks secondPart12_checked)
    (leafChecks secondPart13_checked)))))
    (joinChecks (joinChecks (joinChecks (leafChecks secondPart14_checked)
    (joinChecks (leafChecks secondPart15_checked)
    (leafChecks secondPart16_checked)))
    (joinChecks (joinChecks (leafChecks secondPart17_checked)
    (leafChecks secondPart18_checked))
    (joinChecks (leafChecks secondPart19_checked)
    (leafChecks secondPart20_checked))))
    (joinChecks (joinChecks (leafChecks secondPart21_checked)
    (joinChecks (leafChecks secondPart22_checked)
    (leafChecks secondPart23_checked)))
    (joinChecks (joinChecks (leafChecks secondPart24_checked)
    (leafChecks secondPart25_checked))
    (joinChecks (leafChecks secondPart26_checked)
    (leafChecks secondPart27_checked))))))
    (joinChecks (joinChecks (joinChecks (joinChecks (leafChecks secondPart28_checked)
    (joinChecks (leafChecks secondPart29_checked)
    (leafChecks secondPart30_checked)))
    (joinChecks (joinChecks (leafChecks secondPart31_checked)
    (leafChecks secondPart32_checked))
    (joinChecks (leafChecks secondPart33_checked)
    (leafChecks secondPart34_checked))))
    (joinChecks (joinChecks (leafChecks secondPart35_checked)
    (joinChecks (leafChecks secondPart36_checked)
    (leafChecks secondPart37_checked)))
    (joinChecks (joinChecks (leafChecks secondPart38_checked)
    (leafChecks secondPart39_checked))
    (joinChecks (leafChecks secondPart40_checked)
    (leafChecks secondPart41_checked)))))
    (joinChecks (joinChecks (joinChecks (leafChecks secondPart42_checked)
    (joinChecks (leafChecks secondPart43_checked)
    (leafChecks secondPart44_checked)))
    (joinChecks (joinChecks (leafChecks secondPart45_checked)
    (leafChecks secondPart46_checked))
    (joinChecks (leafChecks secondPart47_checked)
    (leafChecks secondPart48_checked))))
    (joinChecks (joinChecks (leafChecks secondPart49_checked)
    (joinChecks (leafChecks secondPart50_checked)
    (leafChecks secondPart51_checked)))
    (joinChecks (joinChecks (leafChecks secondPart52_checked)
    (leafChecks secondPart53_checked))
    (joinChecks (leafChecks secondPart54_checked)
    (leafChecks secondPart55_checked)))))))

end OMA.Erdos1052Z11NearFourPairLinkChecks
