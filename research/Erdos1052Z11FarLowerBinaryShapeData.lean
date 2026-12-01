import Erdos1052Z11FarShortCappedPowers

namespace OMA.Erdos1052Z11FarLowerBinaryShapeChecks

open OMA.Erdos1052Z11FarShortCappedPowers (cappedPowerMultiples)

/-- The half-index list used by the evaluator. Its project-catalog equality is checked in the proof module. -/
def lowerBinaryShapeIndices : List ℕ := [
    2657, 2659, 2897, 2971, 3011, 3041, 3083, 3217, 3251, 3761, 4019, 4153,
    4243, 4339, 4561, 5081, 5147, 5227, 5323, 5419, 5827, 5939, 6067, 6163,
    6299, 6323, 6529, 6553, 6563, 6569, 6619, 6691, 6961, 7211, 7219, 7243,
    7321, 7433, 7529, 7561, 7691, 7699, 7817, 7873, 8089, 8171, 8377, 8707,
    8803, 8923, 8929, 9041, 9049, 9403, 9419, 9473, 9497, 9539, 9697, 9769,
    9817, 9851, 9859, 9907, 10193, 10513, 10529, 10651, 10667, 10889, 10891, 10979,
    11027, 11321, 11939, 11969, 11971, 12043, 12161, 12203, 12409, 12457, 12539, 12553,
    12569, 12713, 12763, 12953, 12979, 13003, 13009, 13033, 13049, 13121, 13163, 13259
  ]

/-- The product is evaluated once from the exact list of surviving half-indices. -/
private def lowerBinaryIndexProduct : ℕ := 0x19e8015b6c86e3cc8510d332ef3d2ebe4cd5c607cdc5c6e7eb0f9a6a49b0ee9956d6946222f39f30fd36a5a6dcf0b81acb4bf18cba258544aa94e3e0284a77488e4a892701dec9eac4e5237152b1a591811948df17f5bbd7e8bcf890ee931f558e120f2f1e409978561d9f06f3d791edd2f1d572cc86cba2a9b137c6839cf2494b826a48fbd0e8dff75fcad37f3df991bcc5d2955631cf1ca89b5a3

private def lowerBinarySquarePower (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, d =>
    let x := lowerBinarySquarePower m a fuel (d / 2)
    (x * x * (if d % 2 = 1 then a else 1)) % m

private def lowerBinarySeedCheck (q t : ℕ) : Bool :=
  decide ((lowerBinarySquarePower q 2 15 (2 * t) + 1) % q ≠ 0)

private def lowerBinaryCandidateCheck (q : ℕ) : Bool :=
  if 58922351164924629223 ≤ q ∧ (q - 1) % 4 = 0 then
    let g := ((q - 1) / 4).gcd lowerBinaryIndexProduct
    if g = 1 then true
    else if g ≤ 13259 then lowerBinarySeedCheck q g
    else lowerBinaryShapeIndices.all fun t =>
      if g % t = 0 then lowerBinarySeedCheck q t else true
  else true

/-- Check the bounded successor shapes for every surviving half-index. -/
def lowerBinaryMultiplierCheck (maxPower M : ℕ) : Bool :=
  (cappedPowerMultiples 11 (10 ^ 34 + 1) (min (maxPower + 1) 33) (2 * M)).all
    fun X => lowerBinaryCandidateCheck (X - 1)

end OMA.Erdos1052Z11FarLowerBinaryShapeChecks
