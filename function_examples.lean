import natural_numbers
import functions
import plus_comm
import succ_inj


private def f : ℕ × ℕ → ℕ
| ⟨ a, b ⟩ => a + b


example : ¬ injective f := by
  intro h
  have heq : f (1, 2) = f (2, 1) := by
    change 1 + 2 = 2 + 1
    rw [plus_comm]
  have hpair := h (1, 2) (2, 1) heq
  cases hpair

example : surjective f := by
  intro n
  apply Exists.intro (n, 0)
  rw [f]
  exact plus_zero n

private def g : ℕ → ℕ
| a => 1 + a

example : injective g := by
  intro a b h
  change a.succ = b.succ at h
  apply succ_inj
  exact h
