

open Classical
#print choice
#print Nonempty
#print indefiniteDescription
example { S : Type } { P : S → Prop } { Q : Prop }
( h : ∃ (x : S), P x ) ( h' : ∀ (x : S), ( P x → Q ) )
: Q := by
  /-need to use := choose and
  := choose_spec at somepoint in the proof-/
  
  sorry
