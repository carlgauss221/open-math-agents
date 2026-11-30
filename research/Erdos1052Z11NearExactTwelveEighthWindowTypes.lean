import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NearExactTwelveEighthTraversal

structure EighthWindowTail where
  s : ℕ
  t : ℕ
  u : ℕ
  lo : ℕ
  hi : ℕ

structure EighthWindowBlock where
  p : ℕ
  q : ℕ
  r : ℕ
  tails : List EighthWindowTail

end OMA.Erdos1052Z11NearExactTwelveEighthTraversal
