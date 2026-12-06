import natural_numbers
import functions
import plus_comm
import succ_inj

private def g : ℕ → ℕ
| a => 1 + a

example : ¬ surjective g := by
  intro h
  obtain ⟨a, ha⟩ := h 0
  cases a with
| zero => contradiction
| succ a => contradiction
