import even_plus_is_same_parity
import times_right_distrib

theorem even_plus_even_is_even (m n : ℕ)
: is_even m ∧ is_even n → is_even (m + n)
:= by
<<<<<<< HEAD
  intro h
  have hm := h.left
  have hn := h.right
  unfold is_even
  unfold is_even at hm hn
  unfold divides at hm hn
  unfold divides
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hn
  apply Exists.intro (a+b)
  rewrite [times_right_distrib]
  rewrite [ha]
  rewrite [hb]
  rfl
=======
  intro evenEven
  have ⟨ mEven, nEven ⟩ := evenEven
  rewrite [is_even, divides] at mEven nEven
  /- This proof has an error here.  It is 
  possible that you were working with a different
  version of the definition of evenness from
  what is currently in the repository. -/
  rewrite [is_even, divides]
  apply Exists.intro 0
  have ⟨ k, mDef ⟩ := mEven
  have ⟨ k2, nDef ⟩ := nEven
  rewrite [← nDef, ← mDef]
  sorry
>>>>>>> dbcd00f977126c14e024b5f3f7f8ac58e845f7e1
