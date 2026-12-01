import Erdos1052Z11FarShortCappedPowers

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeCheck

open OMA.Erdos1052Z11FarShortCappedPowers (cappedPowerMultiples)

/-- The half-index list used by the evaluator. Its project-catalog equality is checked in the proof module. -/
def highElevenHalfIndices : List ℕ := [
    4129, 4153, 4157, 4159, 4177, 4201, 4217, 4219, 4229, 4231, 4253, 4271,
    4289, 4327, 4337, 4339, 4357, 4363, 4391, 4421, 4441, 4451, 4481, 4483,
    4519, 4547, 4637, 4639, 4657, 4673, 4723, 4751, 4787, 4793, 4831, 4937,
    5009, 5021, 5059, 5077, 5081, 5099, 5101, 5153, 5171, 5179, 5189, 5209,
    5227, 5233, 5279, 5297, 5303, 5309, 5333, 5393, 5399, 5431, 5519, 5521,
    5557, 5639, 5641, 5651, 5657, 5701, 5711, 5737, 5801, 5807, 5821, 5839,
    5851, 5857, 5867, 5897, 5903, 5927, 6011, 6029, 6043, 6053, 6067, 6073,
    6091, 6133, 6151, 6163, 6173, 6199, 6203, 6263, 6271, 6287, 6301, 6311,
    6337, 6361, 6379, 6389, 6397, 6427, 6451, 6481, 6491, 6529, 6547, 6551,
    6553, 6563, 6581, 6599, 6607, 6637, 6689, 6691, 6709, 6733, 6763, 6791,
    6793, 6803, 6823, 6827, 6863, 6869, 6883, 6907, 6911, 6917, 6947, 6967,
    6971, 6983, 6991, 7001, 7019, 7039, 7043, 7127, 7159, 7187, 7207, 7213,
    7247, 7283, 7309, 7321, 7349, 7351, 7369, 7393, 7411, 7451, 7487, 7499,
    7541, 7559, 7583, 7603, 7723, 7727, 7741, 7759, 7789, 7793, 7841, 7877,
    7883, 7901, 7907, 7919, 7949, 7963, 8039, 8053, 8089, 8093, 8111, 8123,
    8147, 8179, 8219, 8221, 8231, 8237, 8269, 8291, 8293, 8317, 8329, 8369,
    8377, 8387, 8389, 8419, 8447, 8461, 8513, 8521, 8543, 8597, 8629, 8693,
    8699, 8707, 8747, 8753, 8779, 8783, 8821, 8831, 8861, 8863, 8887, 8923,
    8951, 8969, 9049, 9059, 9103, 9127, 9133, 9137, 9161, 9181, 9203, 9241,
    9281, 9311, 9341, 9343, 9377, 9391, 9403, 9431
  ]

/-- The product is evaluated once from the exact list of surviving half-indices. -/
private def highElevenIndexProduct : ℕ := 0x1baf220a997f417ea32b59faf84e6418b2c215b802f4aa7b8207e65dfdf98dadd56b89779ec3268ce7d9aff27487fabdf7927302368400df123219f14236cc7fadb392f9c6a0083bce2e884785408edbe233d103d5e62bdd8d6d1eab67598f83a9aa066c30df04ce1972defbce915e3a916cc91d04742df2571198eb9ac0d42e5571fd7741bc48087ff56a0b0e06daace66dbc3983a20474440c536ced3ef59d33f24a5de0526598ffb1a8ac0829effab5756aaeac3b08b5ac8d29a86a6ab2a69fd1afb3cb76d8ea616f1217b6886455b8cdb577da196253a3b921cc36eeeb796b5ea5149df7dc8c9319c5687ea98dc51380cedc9cc8580adb7a2bc0f99c23c193dfbd93cdc0a6c24ed9cbd41b35b23b06d086dae22ab299474b81174a905e874c2483eebfd1b6e5748ad1b9e0f8f4c94e6a5e6ae4cc0b98674d06abf25221652510edd9d8c110a5df960ccaccbe2b541daa07df8f583c5a2fd68bca273fa1d77034921b02700c8867894a79aeb3ff3a100b4876ae853

private def highElevenSquarePower (m a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | fuel + 1, d =>
    let x := highElevenSquarePower m a fuel (d / 2)
    (x * x * (if d % 2 = 1 then a else 1)) % m

private def highElevenSeedCheck (q t : ℕ) : Bool :=
  decide ((1 + highElevenSquarePower q 11 15 (2 * t)) % q ≠ 0)

private def highElevenCandidateCheck (q : ℕ) : Bool :=
  if 58922351164924629223 ≤ q ∧ (q - 1) % 4 = 0 then
    let g := ((q - 1) / 4).gcd highElevenIndexProduct
    if g = 1 then true
    else if g ≤ 9439 then highElevenSeedCheck q g
    else highElevenHalfIndices.all fun t =>
      if g % t = 0 then highElevenSeedCheck q t else true
  else true

/-- Check the bounded successor shapes for every surviving half-index. -/
def highElevenMultiplierCheck (maxPower M : ℕ) : Bool :=
  (cappedPowerMultiples 11 (10 ^ 34 + 1) (min (maxPower + 1) 33) (2 * M)).all
    fun X => highElevenCandidateCheck (X - 1)

end OMA.Erdos1052Z11FarThreeNonseedHighShapeCheck
