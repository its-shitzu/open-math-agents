import OMAReductions.R_OeisA229969_conjecture_3a_R1

/-! Finite verification for OeisA229969.conjecture_3a.R1 (range 7..1006). -/

set_option maxHeartbeats 2000000 in
private lemma solA229969c3a_c0 : ∀ n : ℕ, 7 ≤ n → n ≤ 106 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 2, 3, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 6, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 6, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 7, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 9, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 10, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 7, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 10, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 10, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 12, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 10, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 16, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 16, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 15, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 19, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 19, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 21, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 21, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 22, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 24, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 21, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 24, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 21, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 19, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 27, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 31, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 34, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 31, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 37, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 40, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 40, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 42, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 45, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 27, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 45, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 37, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 42, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 49, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 49, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 45, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 40, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 54, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 55, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 55, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 52, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 57, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 57, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 57, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 57, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 55, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 57, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 54, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 52, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 64, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 12, 55, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 55, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 66, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 45, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 75, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 76, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 76, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 76, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 79, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 79, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 75, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 82, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 79, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 45, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 79, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 76, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 84, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 84, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 91, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 91, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 91, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 75, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 82, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 97, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 97, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3a_c1 : ∀ n : ℕ, 107 ≤ n → n ≤ 206 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 15, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 100, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 87, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 79, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 106, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 106, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 82, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 24, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 115, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 115, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 117, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 115, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 121, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 121, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 121, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 129, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 129, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 136, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 69, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 136, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 139, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 139, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 142, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 136, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 34, 115, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 147, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 147, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 147, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 147, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 154, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 154, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 147, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 27, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 141, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 159, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 159, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 157, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 159, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 154, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 166, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 159, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 159, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 169, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 169, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 159, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 166, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 175, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 175, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 142, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 169, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 174, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 174, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 177, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 184, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 184, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 159, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 187, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 147, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 169, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 27, 166, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 184, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 175, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 201, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 201, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3a_c2 : ∀ n : ℕ, 207 ≤ n → n ≤ 306 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 15, 190, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 192, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 205, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 187, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 205, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 199, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 192, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 211, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 211, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 211, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 220, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 66, 157, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 222, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 220, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 220, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 220, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 229, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 231, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 159, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 234, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 229, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 37, 201, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 234, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 232, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 240, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 232, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 244, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 244, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 244, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 220, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 255, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 255, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 240, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 255, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 231, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 271, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 271, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 255, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 274, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 84, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 55, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 271, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 279, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 279, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 51, 232, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 274, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 279, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 286, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 279, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 286, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 289, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 289, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 285, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 285, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 285, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 285, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 297, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 297, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3a_c3 : ∀ n : ℕ, 307 ≤ n → n ≤ 406 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 3, 301, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 297, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 286, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 304, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 55, 255, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 301, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 301, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 96, 217, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 240, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 304, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 84, 234, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 309, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 309, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 316, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 321, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 322, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 324, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 321, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 322, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 316, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 327, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 327, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 322, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 331, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 339, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 96, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 337, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 331, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 342, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 331, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 346, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 55, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 327, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 342, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 307, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 351, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 351, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 351, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 355, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 355, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 337, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 346, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 327, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 351, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 364, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 69, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 364, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 351, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 367, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 370, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 372, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 364, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 355, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 351, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 364, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 370, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 339, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 379, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 367, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 309, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 135, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 364, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 385, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 381, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 381, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 387, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 385, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 385, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 381, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 385, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 387, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 387, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 376, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 355, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 69, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 385, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 399, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 399, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 387, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 381, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3a_c4 : ∀ n : ℕ, 407 ≤ n → n ≤ 506 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 75, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 399, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 376, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 387, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 406, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 406, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 405, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 406, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 370, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 411, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 412, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16, 399, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 415, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 412, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 412, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 412, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 415, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 415, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 339, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 70, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 411, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 429, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 429, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 411, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 427, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 429, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 429, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 439, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 430, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 31, 412, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 442, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 439, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 444, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 195, 255, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 429, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 439, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 439, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 454, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 430, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 454, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 430, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 460, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 442, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 454, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 51, 415, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 465, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 454, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 465, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 465, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 460, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 471, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 471, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 55, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 469, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 474, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 442, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 225, 255, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 471, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 477, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 477, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 474, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 474, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 474, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 484, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 477, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 474, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 135, 355, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 489, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 489, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 489, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 492, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 489, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 492, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 496, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 489, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 492, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 471, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 499, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 489, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3a_c5 : ∀ n : ℕ, 507 ≤ n → n ≤ 606 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 45, 460, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 496, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 225, 285, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 507, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 477, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 511, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 511, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 489, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 517, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 499, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 511, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 195, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 526, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 526, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 112, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 70, 465, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 535, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 535, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 57, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 535, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 532, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 535, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 544, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 547, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 549, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 549, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 271, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 135, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 552, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 549, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 549, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 552, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 559, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 55, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 559, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 210, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 562, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 562, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 52, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 55, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 552, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 577, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 559, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 69, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 594, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 594, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 591, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 591, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 135, 465, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 597, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 597, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 597, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 601, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3a_c6 : ∀ n : ℕ, 607 ≤ n → n ≤ 706 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 7, 597, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 597, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 601, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 55, 552, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 195, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 607, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 609, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 609, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 609, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 607, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 597, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 619, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 607, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 135, 489, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 70, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 619, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 625, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 625, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 625, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 562, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 255, 385, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 640, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 640, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 642, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 642, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 640, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 646, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 640, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 84, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 645, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 649, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 609, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 654, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 654, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 646, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 645, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 654, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 661, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 654, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 654, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 649, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 597, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 661, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 661, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 664, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 661, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 664, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 69, 609, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 664, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 681, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 55, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 684, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 645, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 664, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 687, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 681, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 687, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 691, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 691, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 691, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 684, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 687, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 37, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 684, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 180, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 691, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 681, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 154, 549, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16, 687, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3a_c7 : ∀ n : ℕ, 707 ≤ n → n ≤ 806 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 45, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 705, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 681, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 705, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 687, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 705, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 187, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 712, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 651, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 31, 687, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 705, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 717, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 717, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 717, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 717, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 724, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 715, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 715, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 730, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 727, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 730, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 724, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 736, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 730, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 195, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 712, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 741, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 705, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 741, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 741, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 742, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 747, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 742, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 27, 727, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 747, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 747, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 745, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 747, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 645, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 762, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 762, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 762, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 762, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 745, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 775, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 766, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 772, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 777, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 772, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 772, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 762, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 784, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 775, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 777, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 790, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 31, 762, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 790, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 777, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 790, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 799, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 772, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3a_c8 : ∀ n : ℕ, 807 ≤ n → n ≤ 906 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 55, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 52, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 805, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 180, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 807, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 805, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 807, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 814, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 805, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 819, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 819, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 811, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 210, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 807, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 819, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 819, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 807, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 805, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 27, 805, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 819, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 745, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16, 819, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 835, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 811, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 27, 811, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 829, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 835, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 819, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 835, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 829, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 832, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 37, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 847, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 807, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 847, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 847, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 855, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 855, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 69, 790, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 832, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 832, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 862, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 37, 832, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 867, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 871, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 24, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 874, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 874, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 874, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 154, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 880, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 880, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16, 867, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 871, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 874, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, 855, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 54, 835, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 867, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 889, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 889, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 775, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 895, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 895, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 877, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 901, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c3a_c9 : ∀ n : ℕ, 907 ≤ n → n ≤ 1006 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 3, 4} : Finset ℕ) ∧
      (2 * x - 1).Prime ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 3, 901, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 129, 777, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 877, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 906, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 895, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 867, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 906, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 901, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 195, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 55, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 906, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 69, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 916, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 117, 805, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 175, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 916, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 924, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 924, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 916, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 855, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 916, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 931, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 924, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 924, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 931, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 924, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 937, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 934, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 135, 807, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 327, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 195, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 916, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 934, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 951, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 951, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 937, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 957, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 951, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 129, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 957, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 951, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 55, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 924, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 16, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 231, 742, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 112, 862, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 957, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 34, 951, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 951, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 49, 939, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 976, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 987, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 990, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 987, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 987, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 994, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 994, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 994, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 190, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 990, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 999, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 976, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 37, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_3a_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 106
  · exact solA229969c3a_c0 n (by omega) hb0
  · have hb0 : 106 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 206
    · exact solA229969c3a_c1 n (by omega) hb1
    · have hb1 : 206 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 306
      · exact solA229969c3a_c2 n (by omega) hb2
      · have hb2 : 306 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 406
        · exact solA229969c3a_c3 n (by omega) hb3
        · have hb3 : 406 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 506
          · exact solA229969c3a_c4 n (by omega) hb4
          · have hb4 : 506 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 606
            · exact solA229969c3a_c5 n (by omega) hb5
            · have hb5 : 606 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 706
              · exact solA229969c3a_c6 n (by omega) hb6
              · have hb6 : 706 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 806
                · exact solA229969c3a_c7 n (by omega) hb7
                · have hb7 : 806 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 906
                  · exact solA229969c3a_c8 n (by omega) hb8
                  · have hb8 : 906 < n := not_le.mp hb8
                    exact solA229969c3a_c9 n (by omega) hle
