import natural_numbers
import plus_assoc
import plus_comm

theorem le_trans ( m n p : ℕ ) ( h₁ : m ≤ n ) (h₂ : n ≤ p) : m ≤ p := by
  apply Exists.elim h₁
  intro a ha
  apply Exists.elim h₂
  intro b hb
  exists b + a
  rw [← hb]
  rw [← ha]
  rw [plus_assoc]
