import natural_numbers
import peano

theorem ne_succ ( n : ℕ )
: n ≠ n.succ := by
  induction n using ℕ.rec
  case zero =>
    exact zero_not_succ 0
  case succ n ih =>
    intro h
    apply ih
    exact succ_inj h
