import even_plus_is_same_parity

theorem even_plus_odd_is_odd (m n : ℕ)
: is_even m ∧ is_odd n → is_odd (m + n)
:= by
  intro h
  obtain ⟨ hm, hn ⟩ := h
  
  sorry
