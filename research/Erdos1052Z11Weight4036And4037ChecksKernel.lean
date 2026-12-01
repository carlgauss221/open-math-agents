import Erdos1052Z11Weight4048And4049ChecksKernel
import Erdos1052Z11ThreeFreeMultipliers

namespace OMA.Erdos1052Z11Weight4036And4037Checks

open OMA.Erdos1052Z11ThreeFreeMultipliers (farThreeFreeMultiplierList)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)
open OMA.Erdos1052Z11Weight4048And4049Checks (weight4048And4049ComplementCheck)

set_option exponentiation.threshold 7000

theorem weight_4036_4037_cases {w : ℕ} (hw : 4036 ≤ w ∧ w ≤ 4037) :
    w = 4036 ∨ w = 4037 := by omega

def weight4036And4037Cap (w : ℕ) : ℕ :=
  if w = 4036 then 10515774820564765099490072723 else 2406029856610282077760558322

def weight4036And4037Divisors (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4036 then
    [(11,5),(1331,5),(161051,5),(19487171,5),(2357947691,5),(9977430551,5),
     (23622252533,13),(23622320117,7),(28798484957,7),(37727162561,5),(178643795957,7),(285311670611,5),
     (301817304437,53),(1207269096671,5),(2858292556493,41),(4564986669881,5),(21615899310797,23),(21615899312117,2179),
     (22866405852917,7),(34522712143931,5),(36519893836877,13)]
  else
    [(1,23),(121,7),(14641,257),(1771561,17),(214358881,7),(907039141,11),
     (2147477503,5),(2147483647,17),(2618044087,173),(16240345087,37),(25937424601,241),(109751736061,7),
     (165030587263,5),(259844777863,5),(259845521287,7),(316783334527,7),(414998788171,7),(1965081755527,7),
     (1965081755647,23),(2078764168447,23),(3138428376721,3863),(13279960063381,13),(19968701058823,5),(31441218121423,5),
     (31441308075727,19)]

def weight4036And4037FermatRows (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4036 then [(1815336459893,2),(2858300734157,2),(3484616679797,2)]
  else [(3429742051,2),(27437936767,2),(3319990348807,2)]

def weight4036And4037DivisorCheck (w q : ℕ) : Bool :=
  let r := nonseedValue2362 w q
  (weight4036And4037Divisors w).any fun (s, d) => decide (s = q ∧ 1 < d ∧ d < r ∧ d ∣ r)

def weight4036And4037Fits (w q : ℕ) : Bool :=
  decide (q ≤ weight4036And4037Cap w ∧ nonseedValue2362 w q % 3 = 1)

def weight4036And4037CoreCheck (w : ℕ) : Bool :=
  (List.range 27).all fun j => farThreeFreeMultiplierList.all fun A =>
    let q := 11 ^ j * A
    if weight4036And4037Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q) ||
        (weight4036And4037DivisorCheck w q ||
          ((weight4036And4037FermatRows w).map Prod.fst).contains q)
    else true

def weight4036And4037ExteriorCheck (w : ℕ) (catalog : List ℕ) : Bool :=
  catalog.all fun d => (List.range 9).all fun j =>
    let q := 11 ^ j * d
    if weight4036And4037Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q)
    else true

theorem weight_4036_4037_exterior_check_take_drop {w n : ℕ} {catalog : List ℕ}
    (hTake : weight4036And4037ExteriorCheck w (catalog.take n) = true)
    (hDrop : weight4036And4037ExteriorCheck w (catalog.drop n) = true) :
    weight4036And4037ExteriorCheck w catalog = true := by
  unfold weight4036And4037ExteriorCheck at *
  rw [← List.take_append_drop n catalog, List.all_append, hTake, hDrop]
  rfl

end OMA.Erdos1052Z11Weight4036And4037Checks
