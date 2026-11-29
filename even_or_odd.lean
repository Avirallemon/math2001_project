import parity
import remainders_by_2

theorem even_or_odd (n : ℕ)
: is_even n ∨ is_odd n := by
  unfold is_even
  unfold is_odd
  exact remainders_by_2 n
