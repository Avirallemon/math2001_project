import natural_numbers
import functions
import plus_comm
import succ_inj

/-
private def g : ℕ → ℕ
| a => 1 + a
-/

private def g ( n : ℕ ) := n + 1

example : injective g := by
  unfold injective
  intro a b h
  unfold g at h
  rewrite [plus_comm a 1, plus_comm b 1] at h
  change a.succ = b.succ at h
  exact succ_inj h
