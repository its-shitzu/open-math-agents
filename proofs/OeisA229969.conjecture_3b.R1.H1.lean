import OMAReductions.R_OeisA229969_conjecture_3b_R1

/-! Finite verification for OeisA229969.conjecture_3b.R1 (range 3..1002). -/

set_option maxHeartbeats 2000000 in
private lemma solA229969c3b_c0 : ∀ n : ℕ, 3 ≤ n → n ≤ 102 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 1, 1, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 6, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 5, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 8, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 9, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 9, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 11, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 9, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 11, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 14, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 15, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 15, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 9, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 20, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 21, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 23, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 23, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 26, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 21, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 26, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 29, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 26, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 33, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 29, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 35, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 35, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 33, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 39, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 39, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 41, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 26, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 44, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 39, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 26, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 33, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 48, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 48, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 50, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 51, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 39, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 53, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 54, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 50, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 56, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 51, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 56, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 51, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 54, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 56, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 48, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 63, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 56, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 65, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 63, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 63, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 68, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 51, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 74, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 75, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 41, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 75, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 78, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 78, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 63, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 81, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 75, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 83, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 78, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 83, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 86, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 83, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 89, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 86, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 63, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 89, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 95, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 95, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 98, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3b_c1 : ∀ n : ℕ, 103 ≤ n → n ≤ 202 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 6, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 105, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 105, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 105, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 105, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 81, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 111, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 44, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 113, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 116, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 111, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 119, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 105, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 125, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 111, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 125, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 128, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 128, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 131, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 131, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 134, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 134, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 140, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 141, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 141, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 146, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 146, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 141, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 141, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 146, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 153, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 153, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 155, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 153, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 158, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 155, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 155, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 155, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 165, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 165, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 165, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 168, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 168, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 168, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 168, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 155, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 173, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 174, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 173, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 176, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 174, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 174, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 179, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 174, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 176, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 153, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 183, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 183, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 153, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 186, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 183, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 186, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 189, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 189, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 191, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 189, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 183, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 194, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 165, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 191, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 165, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 189, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 200, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3b_c2 : ∀ n : ℕ, 203 ≤ n → n ≤ 302 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 3, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 200, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 204, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 209, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, 116, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 204, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, 189, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 215, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 215, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 219, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 219, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 221, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 39, 183, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 221, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 224, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, 131, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 219, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 224, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 230, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 231, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 230, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 233, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 204, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 233, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 186, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 233, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 239, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 231, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 221, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 243, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 231, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 245, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 243, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 245, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 243, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 249, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 249, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 251, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 219, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 243, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 254, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 51, 204, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 221, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 249, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 254, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 260, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 245, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 231, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 260, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 231, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 249, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 249, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 273, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 273, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 120, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 273, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 278, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 273, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 278, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 281, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 273, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 273, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 284, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 285, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 281, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 273, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 288, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 288, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 273, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 288, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 285, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 293, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 219, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 293, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 296, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 288, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 296, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 299, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3b_c3 : ∀ n : ℕ, 303 ≤ n → n ≤ 402 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 2, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 303, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 303, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 288, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 308, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 309, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 309, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 309, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 308, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 309, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 315, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 309, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 303, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 99, 221, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 320, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 321, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 308, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 323, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 321, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 20, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 326, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 78, 249, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 323, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 329, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 303, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 285, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 321, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 338, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 303, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 338, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 341, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 39, 303, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 338, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 345, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 345, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 39, 309, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 35, 315, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 350, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 345, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 345, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 354, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 350, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 141, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 303, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 354, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 359, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 39, 321, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 341, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 354, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 363, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 363, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 363, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 363, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 363, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 369, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 41, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 371, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 99, 273, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 369, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 354, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 375, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 375, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 371, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 380, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 375, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 380, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 369, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 384, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 380, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 386, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 114, 273, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 380, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 375, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 375, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 371, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 90, 303, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 393, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 386, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 363, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 393, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 398, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 393, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 398, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3b_c4 : ∀ n : ℕ, 403 ≤ n → n ≤ 502 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 8, 393, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 393, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 393, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 404, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 405, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 405, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 78, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 405, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 405, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 410, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 411, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 405, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 413, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 411, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 413, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 419, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 411, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 411, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 393, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 393, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 405, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 426, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 428, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 429, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 426, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 431, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 20, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 426, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 315, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 386, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 429, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 440, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 428, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 443, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 443, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 141, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 63, 384, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 39, 411, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, 426, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 75, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 453, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 29, 426, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 455, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 453, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 455, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 453, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 459, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 440, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 429, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 459, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 464, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 39, 426, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 431, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 459, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 468, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 468, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 470, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 156, 315, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 464, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 473, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 459, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 470, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 476, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 459, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 476, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 429, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 459, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 431, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 120, 363, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 483, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 483, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 485, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 453, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 483, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 488, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 483, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 485, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 491, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 483, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 488, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 459, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 495, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 476, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 495, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 483, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3b_c5 : ∀ n : ℕ, 503 ≤ n → n ≤ 602 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 96, 405, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 63, 440, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 483, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 504, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 504, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 506, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 506, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 509, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 506, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 515, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 519, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, 495, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 81, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 519, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 524, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 519, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 530, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 530, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 534, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 534, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 519, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 29, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 519, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 519, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 534, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 543, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 545, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 545, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 548, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 543, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 551, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 534, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 551, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 554, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 219, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 506, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 558, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 561, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 558, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 543, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 564, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 558, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 561, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 558, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 564, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 561, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 564, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 561, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 558, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 564, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 575, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 35, 543, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 20, 561, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 581, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 564, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, 558, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 585, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 585, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 585, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 585, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 590, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 138, 453, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 590, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 593, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 585, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 593, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 596, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 564, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 585, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 585, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 600, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3b_c6 : ∀ n : ℕ, 603 ≤ n → n ≤ 702 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 56, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 585, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 483, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 596, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 585, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 600, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 608, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 600, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 596, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 611, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 564, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 608, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 614, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 611, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 48, 575, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 624, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 593, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 624, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 629, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 629, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 600, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 53, 585, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 638, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 641, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 641, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 644, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 645, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 596, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 648, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 648, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 650, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 651, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 648, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 653, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 653, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 114, 543, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 650, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 659, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 651, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 648, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 663, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 651, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 651, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 645, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 659, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 153, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 663, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 653, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 111, 561, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 663, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 51, 624, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 641, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 663, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 39, 641, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 680, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 663, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 653, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 683, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 651, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 683, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 686, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 39, 648, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 680, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 686, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 69, 624, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 663, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 56, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 663, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 680, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 699, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 699, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3b_c7 : ∀ n : ℕ, 703 ≤ n → n ≤ 802 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 51, 651, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 699, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 699, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 704, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 651, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 686, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 699, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 680, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 48, 663, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 711, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 713, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 716, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 699, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 716, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 719, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 711, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 723, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 719, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 725, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 729, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 729, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 723, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 735, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, 600, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 735, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 735, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 740, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 741, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 740, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 743, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 741, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 746, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 90, 659, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 749, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 735, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 176, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 135, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 663, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 755, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 743, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 746, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 761, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 761, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 765, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 765, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 765, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 765, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 755, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 765, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 771, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 765, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 774, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 765, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 776, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 729, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 776, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 779, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 771, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 774, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 783, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 779, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 785, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 783, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 774, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 783, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 789, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 785, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 791, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 63, 729, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 779, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 69, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 765, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, 771, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 99, 699, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 798, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 789, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 800, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3b_c8 : ∀ n : ℕ, 803 ≤ n → n ≤ 902 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 18, 783, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 800, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 803, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 806, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 800, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 809, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 791, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 813, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 813, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 809, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 818, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 798, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 818, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 771, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 813, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 818, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 776, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 813, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 831, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 29, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 833, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 833, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 831, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 831, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 831, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 791, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 831, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 846, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 818, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 848, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 846, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 111, 741, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 848, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 854, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 81, 774, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 296, 561, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 860, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 854, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 860, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 866, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 866, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 81, 789, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 870, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 111, 761, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 39, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 873, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 78, 798, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 873, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 873, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 879, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 879, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 873, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 870, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 879, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 888, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 29, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 870, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 891, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 44, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 893, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 35, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3b_c9 : ∀ n : ℕ, 903 ≤ n → n ≤ 1002 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 3} : Finset ℕ) ∧
      (2 * x + 1).Prime ∧ (2 * y + 1).Prime ∧ (2 * z + 1).Prime ∧
      (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 11, 891, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 888, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 888, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 905, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 905, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 905, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 911, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 39, 873, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 893, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 915, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 111, 806, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 105, 813, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 915, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 51, 870, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 915, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 29, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 923, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 915, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 905, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 891, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 879, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 14, 915, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 41, 891, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 933, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 933, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 935, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 923, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 938, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 939, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 933, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 81, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 933, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 939, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 944, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 135, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 11, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 939, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 944, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 950, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 950, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 953, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 78, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 938, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 956, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 63, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 956, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 939, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 939, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 26, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 956, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 965, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 965, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 120, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 39, 933, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 35, 939, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 974, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 956, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 974, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 210, 771, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 21, 965, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 986, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 939, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 15, 974, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 989, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 99, 891, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 986, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 99, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 993, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 9, 986, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 996, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 993, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 998, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 999, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 8, 993, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 102
  · exact solA229969c3b_c0 n (by omega) hb0
  · have hb0 : 102 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 202
    · exact solA229969c3b_c1 n (by omega) hb1
    · have hb1 : 202 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 302
      · exact solA229969c3b_c2 n (by omega) hb2
      · have hb2 : 302 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 402
        · exact solA229969c3b_c3 n (by omega) hb3
        · have hb3 : 402 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 502
          · exact solA229969c3b_c4 n (by omega) hb4
          · have hb4 : 502 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 602
            · exact solA229969c3b_c5 n (by omega) hb5
            · have hb5 : 602 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 702
              · exact solA229969c3b_c6 n (by omega) hb6
              · have hb6 : 702 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 802
                · exact solA229969c3b_c7 n (by omega) hb7
                · have hb7 : 802 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 902
                  · exact solA229969c3b_c8 n (by omega) hb8
                  · have hb8 : 902 < n := not_le.mp hb8
                    exact solA229969c3b_c9 n (by omega) hle
