import OMAReductions.R_OeisA945_every_prime_occurs_R1

/-!
# OeisA945.every_prime_occurs, primes up to 7

The Euclid–Mullin sequence starts `2, 3, 7, 43, 13, 53, 5`, so `2, 3, 5, 7` occur.
-/

open OMA.R_OeisA945_every_prime_occurs_R1

theorem OMA.solution : OMA.R_OeisA945_every_prime_occurs_R1.H1 := by
  intro p hp hp7
  interval_cases p
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact ⟨1, by norm_num, by norm_num [OeisA945.a, OeisA945.b]⟩
  · exact ⟨2, by norm_num, by norm_num [OeisA945.a, OeisA945.b]⟩
  · exact absurd hp (by decide)
  · exact ⟨7, by norm_num, by norm_num [OeisA945.a, OeisA945.b]⟩
  · exact absurd hp (by decide)
  · exact ⟨3, by norm_num, by norm_num [OeisA945.a, OeisA945.b]⟩
