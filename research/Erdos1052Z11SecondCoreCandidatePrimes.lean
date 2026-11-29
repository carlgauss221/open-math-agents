import Erdos1052Z11Core45FarCandidatePrimes

namespace OMA.Erdos1052Z11SecondCoreCandidatePrimes

/-- The surviving values in the second exterior windows, with the first extra prime
not dividing their successors. -/
def survivorPrimes : Finset ℕ :=
  {62331255119565671263, 70243201813508792023, 81018465710462545231, 104485412229994807747,
    111400390403704158943, 117845041088275939327, 177917354031751407391, 202913604079687311403,
    222800780807521697791, 314422407899058274303, 342821937246779184127, 383634630657928331263,
    421232720687428272127, 487300670404803166207, 498650091216252698623, 527497616439822516223,
    574669824898593973831, 648147725985517666303, 842465452428012702013, 891203123142730227457,
    921302829984080986111, 935394667426513682431, 942757631008264484863, 1197513616878056488663,
    1360574061077725959937, 1371287748987116736511, 1534538522631621049663, 1545350439897193424527,
    1684930904856882839551, 1729323243444820508671, 1994594657339799240703, 2190080839788595206463,
    2450808588881491496767, 2721148123422585257983, 3011361496229313396223, 4380161736887551497871,
    4633559988187553595391, 5185181805469602894847, 6493253910922105192447, 6586324892829310687651}

/-- Every surviving value is prime by a previously checked certificate. -/
theorem prime_of_mem_survivorPrimes {q : ℕ} (hq : q ∈ survivorPrimes) : q.Prime := by
  simp only [survivorPrimes, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core45FarCandidatePrimes.prime_of_mem_farSurvivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)
  · exact Erdos1052Z11Core46CandidatePrimes.prime_of_mem_survivorPrimes (by decide +kernel)

end OMA.Erdos1052Z11SecondCoreCandidatePrimes
