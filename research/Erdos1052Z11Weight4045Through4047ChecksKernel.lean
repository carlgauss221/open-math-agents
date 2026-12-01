import Erdos1052Z11Weight4048And4049ChecksKernel
import Erdos1052Z11ExteriorCatalogAt4045Data

namespace OMA.Erdos1052Z11Weight4045Through4047Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11ExteriorCatalogAt4045Data (exteriorPrimeCatalog4045)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11Weight4048And4049Checks (weight4048And4049ComplementCheck)

set_option exponentiation.threshold 7000

theorem weight_4045_through_4047_cases {w : ℕ} (hw : 4045 ≤ w ∧ w ≤ 4047) :
    w = 4045 ∨ w = 4046 ∨ w = 4047 := by omega

def weight4045Through4047Cap (w : ℕ) : ℕ :=
  if w = 4045 then 72665015272394467828206
  else if w = 4046 then 13861786944977818917589 else 3098369687402927235422

def weight4045Through4047Divisors (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4045 then
    [(1,31),(121,4111),(14641,7),(1771561,17),(214358881,23),(907039141,191),
     (2147477503,5),(2147483647,17),(2618044087,11),(3429742051,11),(16240345087,11),
     (25937424601,7),(27437936767,11),(109751736061,23)]
  else if w = 4046 then
    [(11,9547),(161051,7),(19487171,43),(2357947691,131),(9977430551,13),
     (23622252533,641),(37727162561,13)]
  else
    [(1,7),(121,17),(14641,5233),(1771561,7),(907039141,7),(2147477503,23),
     (2147483647,5),(2618044087,5),(3429742051,7),(16240345087,5),(25937424601,23),
     (27437936767,5)]

def weight4045Through4047FermatRows (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4046 then [(1331,2),(23622320117,2),(28798484957,2)]
  else if w = 4047 then [(214358881,2)] else []

def weight4045Through4047DivisorCheck (w q : ℕ) : Bool :=
  let r := nonseedValue2362 w q
  (weight4045Through4047Divisors w).any fun (s, d) => decide (s = q ∧ 1 < d ∧ d < r ∧ d ∣ r)

def weight4045Through4047Fits (w q : ℕ) : Bool :=
  decide (q ≤ weight4045Through4047Cap w ∧ nonseedValue2362 w q % 3 = 1)

def weight4045Through4047CoreCheck (w : ℕ) : Bool :=
  (List.range 23).all fun j => farTwoFreeMultiplierList.all fun A =>
    let q := 11 ^ j * A
    if weight4045Through4047Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q) ||
        (weight4045Through4047DivisorCheck w q ||
          ((weight4045Through4047FermatRows w).map Prod.fst).contains q)
    else true

def weight4045Through4047ExteriorCheck (w start count : ℕ) : Bool :=
  (List.range' start count).all fun j => exteriorPrimeCatalog4045.all fun d =>
    let q := 11 ^ j * d
    if weight4045Through4047Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q)
    else true

end OMA.Erdos1052Z11Weight4045Through4047Checks
