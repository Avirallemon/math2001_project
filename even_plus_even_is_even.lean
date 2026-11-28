import even_plus_is_same_parity

theorem even_plus_even_is_even (m n : ℕ)
: is_even m ∧ is_even n → is_even (m + n)
:= by
  intro h
  have hm := h.left
  have hn := h.right
  have hp := even_plus_is_same_parity m n hm
  unfold is_even
  rewrite [hp]
  exact hn
