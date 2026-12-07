import natural_numbers
import nat_pairs_represent_same_integer
import plus

open _root_ renaming nat_pairs_represent_same_integer → R

theorem nat_pairs_represent_same_integer_is_transitive { x y z : ℕ × ℕ } : R x y → R y z → R x z := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  rcases z with ⟨e, f⟩
  intro hxy hyz
  unfold R at *
  dsimp at *
  rcases hxy with ⟨n₁, h1⟩
  rcases hyz with ⟨n₂, h2⟩
  exists c + d + n₁ + n₂
  calc
    a + f + (c + d + n₁ + n₂) = (a + d + n₁) + (c + f + n₂) := by
      simp only [← plus_assoc]
      rw [plus_assoc f c, plus_comm f c, ← plus_assoc c f]
      rw [plus_assoc f d, plus_comm f d, ← plus_assoc d f]
      rw [plus_assoc n₁ c, plus_comm n₁ c, ← plus_assoc c n₁]
      rw [plus_assoc d c, plus_comm d c, ← plus_assoc c d]
      rw [plus_assoc f n₁, plus_comm f n₁, ← plus_assoc n₁ f]
    _ = (b + c + n₁) + (d + e + n₂) := by
      rw [h1, h2]
     _ = b + e + (c + d + n₁ + n₂) := by
      simp only [plus_assoc]
      rw [← plus_assoc (b + c) n₁ d, plus_comm n₁ d, plus_assoc (b + c) d n₁]
      rw [← plus_assoc (b + c + d) n₁ e, plus_comm n₁ e, plus_assoc (b + c + d) e n₁]
      rw [← plus_assoc b e c, plus_comm e c, plus_assoc b c e]
      rw [← plus_assoc (b + c) e d, plus_comm e d, plus_assoc (b + c) d e]
