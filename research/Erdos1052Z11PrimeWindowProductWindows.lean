import Erdos1052Z11PrimeWindowProductBinary00
import Erdos1052Z11PrimeWindowProductBinary01
import Erdos1052Z11PrimeWindowProductBinary02
import Erdos1052Z11PrimeWindowProductBinary03
import Erdos1052Z11PrimeWindowProductEleven00
import Erdos1052Z11PrimeWindowProductEleven01
import Erdos1052Z11PrimeWindowProductEleven02
import Erdos1052Z11PrimeWindowProductEleven03
import Erdos1052Z11PrimeWindowProductEleven04
import Erdos1052Z11PrimeWindowProductEleven05
import Erdos1052Z11PrimeWindowProductEleven06
import Erdos1052Z11PrimeWindowProductEleven07
import Erdos1052Z11PrimeWindowProductEleven08

namespace OMA.Erdos1052Z11PrimeWindowDivisorProduct

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private def binaryPrimeWindowProductLeft : PrimeWindowDivisorProduct 2503 56000 :=
  PrimeWindowDivisorProduct.append
    (start := 2503) (left := 28000) (right := 28000) (middle := 30503) (length := 56000)
    binaryPrimeProductPart00 binaryPrimeProductPart01 rfl rfl

private def binaryPrimeWindowProductRight : PrimeWindowDivisorProduct 58503 48333 :=
  PrimeWindowDivisorProduct.append
    (start := 58503) (left := 28000) (right := 20333) (middle := 86503) (length := 48333)
    binaryPrimeProductPart02 binaryPrimeProductPart03 rfl rfl

def binaryPrimeWindowProduct : PrimeWindowDivisorProduct 2503 104333 :=
  PrimeWindowDivisorProduct.append
    (start := 2503) (left := 56000) (right := 48333) (middle := 58503) (length := 104333)
    binaryPrimeWindowProductLeft binaryPrimeWindowProductRight rfl rfl

#print axioms binaryPrimeWindowProduct

private def elevenPrimeWindowProductLeftLeft : PrimeWindowDivisorProduct 191 56000 :=
  PrimeWindowDivisorProduct.append
    (start := 191) (left := 28000) (right := 28000) (middle := 28191) (length := 56000)
    elevenPrimeProductPart00 elevenPrimeProductPart01 rfl rfl

private def elevenPrimeWindowProductLeftRight : PrimeWindowDivisorProduct 56191 56000 :=
  PrimeWindowDivisorProduct.append
    (start := 56191) (left := 28000) (right := 28000) (middle := 84191) (length := 56000)
    elevenPrimeProductPart02 elevenPrimeProductPart03 rfl rfl

private def elevenPrimeWindowProductLeft : PrimeWindowDivisorProduct 191 112000 :=
  PrimeWindowDivisorProduct.append
    (start := 191) (left := 56000) (right := 56000) (middle := 56191) (length := 112000)
    elevenPrimeWindowProductLeftLeft elevenPrimeWindowProductLeftRight rfl rfl

private def elevenPrimeWindowProductRightLeft : PrimeWindowDivisorProduct 112191 56000 :=
  PrimeWindowDivisorProduct.append
    (start := 112191) (left := 28000) (right := 28000) (middle := 140191) (length := 56000)
    elevenPrimeProductPart04 elevenPrimeProductPart05 rfl rfl

private def elevenPrimeWindowProductRightRightRight : PrimeWindowDivisorProduct 196191 49627 :=
  PrimeWindowDivisorProduct.append
    (start := 196191) (left := 28000) (right := 21627) (middle := 224191) (length := 49627)
    elevenPrimeProductPart07 elevenPrimeProductPart08 rfl rfl

private def elevenPrimeWindowProductRightRight : PrimeWindowDivisorProduct 168191 77627 :=
  PrimeWindowDivisorProduct.append
    (start := 168191) (left := 28000) (right := 49627) (middle := 196191) (length := 77627)
    elevenPrimeProductPart06 elevenPrimeWindowProductRightRightRight rfl rfl

private def elevenPrimeWindowProductRight : PrimeWindowDivisorProduct 112191 133627 :=
  PrimeWindowDivisorProduct.append
    (start := 112191) (left := 56000) (right := 77627) (middle := 168191) (length := 133627)
    elevenPrimeWindowProductRightLeft elevenPrimeWindowProductRightRight rfl rfl

def elevenPrimeWindowProduct : PrimeWindowDivisorProduct 191 245627 :=
  PrimeWindowDivisorProduct.append
    (start := 191) (left := 112000) (right := 133627) (middle := 112191) (length := 245627)
    elevenPrimeWindowProductLeft elevenPrimeWindowProductRight rfl rfl

#print axioms elevenPrimeWindowProduct

end OMA.Erdos1052Z11PrimeWindowDivisorProduct
