import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NineSingleElevenFermatIndices

def singleElevenFermatIndicesLow : List ℕ :=
  [379, 421, 457, 587, 647, 673, 839, 953, 1283, 1361, 1613, 1709, 1723, 1787, 1861, 1973, 1997, 2207, 2269, 2657, 2851, 2857, 2879, 2897, 2939, 2999, 3163, 3343, 3347, 3391, 3571, 3727, 3919, 3923]

def singleElevenFermatIndicesHigh : List ℕ :=
  [3931, 4003, 4159, 4201, 4357, 4441, 4451, 4481]

def singleElevenFermatIndices : List ℕ :=
  singleElevenFermatIndicesLow ++ singleElevenFermatIndicesHigh

theorem single_eleven_fermat_indices_length : singleElevenFermatIndices.length = 42 := by
  decide +kernel

end OMA.Erdos1052Z11NineSingleElevenFermatIndices
