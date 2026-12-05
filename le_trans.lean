import natural_numbers
import plus_assoc
import plus_comm

theorem le_trans ( m n p : ℕ ) ( h₁ : m ≤ n ) (h₂ : n ≤ p) : m ≤ p := by
  unfold le at h₁ h₂
  unfold le
  cases h₁ with
  | intro k₁ hk₁ =>
  cases h₂ with
  | intro k₂ hk₂ =>
    apply Exists.intro (k₂ + k₁)
    rewrite [← plus_assoc, hk₁, hk₂]
    rfl
