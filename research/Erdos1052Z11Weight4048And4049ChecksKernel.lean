import Erdos1052Z11SingleNonseedCandidatesAt2362Base

namespace OMA.Erdos1052Z11Weight4048And4049Checks

open OMA.Erdos1052Z11FarNineCatalogData (farTwoFreeMultiplierList)
open OMA.Erdos1052Z11OddPartBoundsAt2362 (elevenSeed2362 oddPartLimit2362)
open OMA.Erdos1052Z11SingleNonseedCandidatesAt2362 (nonseedValue2362)

set_option exponentiation.threshold 7000

def weight4048And4049Cap (w : ℕ) : ℕ :=
  if w = 4048 then 1549184843701463617711 else 241167077249648952964

def weight4048And4049Divisors (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4048 then
    [(11,5),(1331,5),(161051,5),(19487171,5),(2357947691,5),(9977430551,5)]
  else
    [(121,7),(14641,47),(214358881,7),(2147477503,5),(2147483647,19),(2618044087,31)]

def weight4048And4049FermatRows (w : ℕ) : List (ℕ × ℕ) :=
  if w = 4049 then [(1,3),(1771561,2),(907039141,2),(3429742051,2)] else []

def weight4048And4049ComplementCheck (r : ℕ) : Bool :=
  decide (0 < r ∧ 0 < elevenSeed2362 % r ∧ elevenSeed2362 < r * r ∧
    ¬ (r - elevenSeed2362 % r) ∣ elevenSeed2362)

def weight4048And4049DivisorCheck (w q : ℕ) : Bool :=
  let r := nonseedValue2362 w q
  (weight4048And4049Divisors w).any fun (s, d) => decide (s = q ∧ 1 < d ∧ d < r ∧ d ∣ r)

def weight4048And4049Fits (w q : ℕ) : Bool :=
  decide (q ≤ weight4048And4049Cap w ∧ nonseedValue2362 w q % 3 = 1)

def weight4048And4049CoreCheck (w start count : ℕ) : Bool :=
  (List.range' start count).all fun j => farTwoFreeMultiplierList.all fun A =>
    let q := 11 ^ j * A
    if weight4048And4049Fits w q then
      weight4048And4049ComplementCheck (nonseedValue2362 w q) ||
        (weight4048And4049DivisorCheck w q ||
          ((weight4048And4049FermatRows w).map Prod.fst).contains q)
    else true

def weight4048And4049ExteriorFloor : ℕ := 25364273089539473407
def weight4048And4049ExteriorCap : ℕ := 241167077249648952964

def weight4048And4049Transforms : List (ℕ × ℕ) :=
  [(1,0),(2,1),(4,3),(8,7),(8,1)]

def weight4048And4049ExteriorPart (w p : ℕ) : ℕ :=
  if w = 4048 then 11 * p else p

def weight4048And4049BaseExponents (oddPart : ℕ) : List ℕ :=
  List.range' 1 (min 67 ((weight4048And4049ExteriorCap + 1) / oddPart).log2)

def weight4048And4049ExteriorCheck (w start count : ℕ) : Bool :=
  (List.range' start count).all fun j => farTwoFreeMultiplierList.all fun A =>
    let oddPart := 11 ^ j * A
    (weight4048And4049BaseExponents oddPart).all fun a =>
      let base := 2 ^ a * oddPart - 1
      if weight4048And4049ExteriorFloor ≤ base then
        weight4048And4049Transforms.all fun (c, d) =>
          let p := c * base - d
          let q := weight4048And4049ExteriorPart w p
          if weight4048And4049ExteriorFloor ≤ p ∧ p ≤ weight4048And4049ExteriorCap then
            if weight4048And4049Fits w q then
              weight4048And4049ComplementCheck (nonseedValue2362 w q)
            else true
          else true
      else true

end OMA.Erdos1052Z11Weight4048And4049Checks
