import Mathlib.Data.List.Basic

namespace OMA.Erdos1052Z11NearExactTenSeventhThresholds

structure SeventhCutoffRow where
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  floor : ℕ
  critical : ℕ
  gap : ℕ

structure SeventhExceptionBlock where
  p : ℕ
  q : ℕ
  rows : List SeventhCutoffRow

end OMA.Erdos1052Z11NearExactTenSeventhThresholds
