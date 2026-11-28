import OMAReductions.R_OeisA227923_conjecture_4_R1

/-! Finite verification for OeisA227923.conjecture_4.R1 (range 2..1001). -/

set_option maxHeartbeats 2000000 in
private lemma solA227923c4_c0 : ∀ n : ℕ, 2 ≤ n → n ≤ 101 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 1, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 3, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 8, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 8, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 17, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 18, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 18, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 22, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 22, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 14, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 29, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 29, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 28, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 32, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 28, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 32, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 32, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 29, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 39, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 39, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 38, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 42, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 43, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 44, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 44, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 43, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 44, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 44, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 43, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 44, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 43, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 52, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 8, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 52, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 52, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 44, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 59, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 59, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 58, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 59, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 59, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 64, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 64, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 58, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 64, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 64, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 38, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 64, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 58, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 64, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 59, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 74, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 74, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 58, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 77, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 77, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 58, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 77, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 77, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 74, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 77, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 84, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 84, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 58, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 84, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 84, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 58, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 84, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 77, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 84, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 93, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 94, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 94, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 93, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 94, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 98, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 99, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 99, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c4_c1 : ∀ n : ℕ, 102 ≤ n → n ≤ 201 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨4, 98, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 99, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 99, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 98, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 99, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 98, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 107, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 108, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 109, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 109, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 108, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 109, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 109, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 77, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 107, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 109, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 109, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 93, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 107, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 107, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 108, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 109, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 94, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 94, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 107, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 108, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 108, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 143, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 143, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 137, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 143, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 147, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 147, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 143, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 147, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 147, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 147, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 113, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 147, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 143, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 157, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 158, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 158, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 157, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 158, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 162, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 163, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 163, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 162, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 163, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 163, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 162, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 169, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 169, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 163, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 169, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 169, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 143, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 169, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 163, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 169, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 157, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 158, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 162, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 163, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 182, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 183, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 184, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 184, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 183, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 184, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 184, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 183, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 184, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 183, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 184, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 162, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 163, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 182, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 183, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 197, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 198, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 198, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 197, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c4_c2 : ∀ n : ℕ, 202 ≤ n → n ≤ 301 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨4, 198, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 198, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 203, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 204, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 204, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 203, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 204, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 204, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 203, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 204, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 203, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 204, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 213, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 214, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 214, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 213, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 217, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 217, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 213, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 217, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 217, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 214, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 217, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 203, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 217, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 213, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 227, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 228, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 228, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 227, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 228, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 228, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 227, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 228, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 227, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 228, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 198, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 238, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 239, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 239, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 238, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 239, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 239, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 238, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 239, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 238, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 247, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 248, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 249, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 249, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 248, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 249, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 249, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 248, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 249, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 248, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 249, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 227, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 259, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 259, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 248, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 259, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 259, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82, 183, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 259, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 248, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 267, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 249, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 248, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 267, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 238, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 267, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 267, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 183, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 184, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 247, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 248, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 267, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c4_c3 : ∀ n : ℕ, 302 ≤ n → n ≤ 401 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨74, 228, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 204, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 197, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 198, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 267, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 238, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 312, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 312, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 312, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 312, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 317, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 317, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 317, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 317, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 268, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 333, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 333, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 333, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 333, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 317, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 333, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 312, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 333, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 344, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 344, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 333, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 344, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 333, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 344, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 344, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 344, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 317, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 333, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 368, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 368, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 368, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 368, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 373, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 373, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 373, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 373, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 378, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 378, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨114, 267, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 378, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 378, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 344, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 378, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 378, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 373, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 389, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 389, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 378, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 392, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 392, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 373, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 392, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 392, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 389, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 392, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 399, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 399, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c4_c4 : ∀ n : ℕ, 402 ≤ n → n ≤ 501 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨29, 373, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 402, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 403, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 403, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 402, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 403, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 403, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 399, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 373, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 403, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 403, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 389, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 378, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨175, 248, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 402, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 378, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨247, 183, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 403, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 402, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 403, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 368, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 402, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 403, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 448, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 448, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 448, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 448, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 399, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82, 378, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 389, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 448, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 424, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 448, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 399, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 448, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 473, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 473, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 402, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 473, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 473, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 473, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 473, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 483, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 484, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 484, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 483, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 484, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 484, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 483, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 484, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 483, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 484, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c4_c5 : ∀ n : ℕ, 502 ≤ n → n ≤ 601 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨9, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨175, 329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 483, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 484, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 403, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 402, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 484, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 473, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 483, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 484, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 494, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 534, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 534, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨135, 402, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 534, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 534, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 534, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 542, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 542, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 473, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 542, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 542, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 534, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 542, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 542, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 443, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 534, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 542, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨242, 318, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨114, 448, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 542, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 534, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 493, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 542, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 542, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 577, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 577, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 473, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 577, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 577, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 577, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨252, 333, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 577, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 588, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 589, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 589, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 588, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 589, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 589, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 588, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 589, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 588, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 589, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 577, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c4_c6 : ∀ n : ℕ, 602 ≤ n → n ≤ 701 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨14, 588, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 589, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 577, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 577, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 589, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 612, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 612, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 612, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 612, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 612, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 588, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 612, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 514, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 577, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 612, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 612, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 627, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 627, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 588, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 627, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 627, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 627, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 627, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 612, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 627, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 627, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 603, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 612, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 652, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 653, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 654, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 654, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 653, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 654, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 654, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 653, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 654, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 653, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 654, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨110, 554, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 652, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 653, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 667, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 669, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 669, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 669, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 669, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 669, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 669, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨410, 269, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 679, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 679, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 679, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 679, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 653, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 679, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 679, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 689, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 689, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 689, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 689, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 689, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 689, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 669, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 679, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c4_c7 : ∀ n : ℕ, 702 ≤ n → n ≤ 801 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨14, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 702, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 702, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 633, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 702, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 702, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 689, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 702, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 652, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 714, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 714, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 702, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 714, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 714, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 714, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 652, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 714, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 653, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 679, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 714, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 714, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 702, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 732, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 732, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 732, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 732, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 732, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 668, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 732, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 702, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 742, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 742, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 742, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 742, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 714, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 742, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 689, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 742, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 714, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 742, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 667, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 709, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 742, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 773, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 774, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 774, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 773, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 774, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 774, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 773, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 753, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 773, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 774, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 743, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 742, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 773, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 773, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 774, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 688, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 798, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 799, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 799, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c4_c8 : ∀ n : ℕ, 802 ≤ n → n ≤ 901 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨4, 798, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 799, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 799, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 798, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 799, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 798, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 799, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨242, 568, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 798, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 812, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 812, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 773, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 812, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 812, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 799, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 812, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 798, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 812, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 773, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 822, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 822, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 822, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 812, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 834, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 834, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 834, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 834, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 798, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 834, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 834, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 822, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 799, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 847, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 847, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 847, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 847, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 834, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 847, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 847, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 858, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 858, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 847, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 858, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 858, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 834, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 858, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 847, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 858, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 847, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 822, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 858, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 872, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 872, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 872, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 872, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 779, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 872, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 879, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 879, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 822, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 879, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 883, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 884, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 884, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 883, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 884, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 884, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 883, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 884, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 883, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 884, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 879, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 847, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 883, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 897, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 898, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 899, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 899, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c4_c9 : ∀ n : ℕ, 902 ≤ n → n ≤ 1001 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 5).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨4, 898, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 899, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 899, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 898, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 899, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 898, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 899, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 879, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 897, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 898, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 912, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 912, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 884, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 883, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 899, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 898, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 884, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 912, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 898, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 899, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 917, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 898, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 912, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 942, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 942, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 942, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 942, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 899, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 942, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 823, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 942, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 952, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 952, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 952, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 952, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 898, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 952, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 952, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨135, 828, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 942, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82, 883, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 952, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 952, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 967, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 968, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 968, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 967, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 968, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 968, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 967, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 974, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 974, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 968, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 977, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 977, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82, 898, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 977, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 977, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 974, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 983, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 983, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 977, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 983, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 983, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 974, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 983, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 977, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 983, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 974, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 952, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82, 913, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 977, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 983, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 997, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 997, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 968, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 997, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA227923_conjecture_4_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 101
  · exact solA227923c4_c0 n (by omega) hb0
  · have hb0 : 101 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 201
    · exact solA227923c4_c1 n (by omega) hb1
    · have hb1 : 201 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 301
      · exact solA227923c4_c2 n (by omega) hb2
      · have hb2 : 301 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 401
        · exact solA227923c4_c3 n (by omega) hb3
        · have hb3 : 401 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 501
          · exact solA227923c4_c4 n (by omega) hb4
          · have hb4 : 501 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 601
            · exact solA227923c4_c5 n (by omega) hb5
            · have hb5 : 601 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 701
              · exact solA227923c4_c6 n (by omega) hb6
              · have hb6 : 701 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 801
                · exact solA227923c4_c7 n (by omega) hb7
                · have hb7 : 801 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 901
                  · exact solA227923c4_c8 n (by omega) hb8
                  · have hb8 : 901 < n := not_le.mp hb8
                    exact solA227923c4_c9 n (by omega) hle
