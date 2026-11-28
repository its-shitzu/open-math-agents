import OMAReductions.R_OeisA229969_conjecture_4_R1

/-! Finite verification for OeisA229969.conjecture_4.R1 (range 5..1004). -/

set_option maxHeartbeats 2000000 in
private lemma solA229969c4_c0 : ∀ n : ℕ, 5 ≤ n → n ≤ 104 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 1, 1, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 2, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 3, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 1, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 5, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 5, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 7, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 6, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 5, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 10, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 4, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 11, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 10, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 4, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 15, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 17, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 16, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 19, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 20, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 19, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 23, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 20, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 24, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 26, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 23, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 26, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 29, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 27, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 24, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 35, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 36, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 35, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 24, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 8, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 39, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 47, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 46, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 21, 26, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 50, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 37, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 55, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 50, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 59, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 35, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 46, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 64, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 26, 42, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 63, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 65, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 49, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 72, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 71, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 67, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 71, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 68, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 65, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 60, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 78, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 75, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 85, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 75, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 85, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 80, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 83, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 91, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 88, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 75, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 89, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 96, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 84, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 96, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c4_c1 : ∀ n : ℕ, 105 ≤ n → n ≤ 204 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 9, 93, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 82, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 104, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 104, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 95, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 111, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 111, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 112, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 113, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 116, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 119, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 119, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 121, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 113, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 121, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 124, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 62, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 48, 80, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 126, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 90, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 102, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 117, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 130, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 119, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 130, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 139, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 30, 109, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 130, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 141, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 144, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 140, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 120, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 149, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 33, 119, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 145, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 5, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 121, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 128, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 156, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 148, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 155, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 26, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 139, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 161, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 156, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 160, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 26, 140, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 152, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 165, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 163, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 170, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 167, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 172, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 33, 141, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 170, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 163, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 176, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 140, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 176, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 173, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 181, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 11, 171, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 169, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 185, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 105, 85, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 189, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 172, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 158, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 160, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 195, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 56, 142, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 196, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 195, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 196, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c4_c2 : ∀ n : ℕ, 205 ≤ n → n ≤ 304 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 3, 199, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 168, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 198, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 200, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 204, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 203, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 203, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 75, 132, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 44, 167, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 198, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 195, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 213, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 215, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 214, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 41, 178, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 215, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 214, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 41, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 219, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 130, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 224, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 222, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 226, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 218, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 226, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 226, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 223, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 212, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 231, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 215, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 221, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 232, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 235, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 53, 189, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 241, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 180, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 225, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 227, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 245, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 245, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 251, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 240, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 253, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 39, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 105, 155, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 260, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 255, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 169, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 245, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 264, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 258, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 262, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 268, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 265, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 267, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 271, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 260, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 275, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 263, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 95, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 261, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 280, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 281, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 120, 165, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 281, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 44, 243, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 268, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 255, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 53, 239, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 39, 255, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 265, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 294, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 295, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 280, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 290, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c4_c3 : ∀ n : ℕ, 305 ≤ n → n ≤ 404 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 44, 258, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 282, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 301, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 300, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 295, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 54, 253, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 306, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 301, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 90, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 39, 272, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 304, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 312, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 314, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 314, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 51, 267, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 314, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 315, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 306, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 319, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 125, 199, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 290, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 78, 249, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 326, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 315, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 318, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 318, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 156, 176, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 331, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 335, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 308, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 331, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 266, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 69, 273, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 341, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 323, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 310, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 344, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 347, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 200, 150, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 337, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 343, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 343, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 350, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 329, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 265, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 340, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 350, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 125, 240, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 364, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 365, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 358, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 295, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 341, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 342, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 370, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 74, 302, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 372, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 125, 255, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 379, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 347, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 68, 315, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 376, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 270, 115, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 125, 262, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 383, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 386, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 128, 264, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 387, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 371, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 387, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 396, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c4_c4 : ∀ n : ℕ, 405 ≤ n → n ≤ 504 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 2, 400, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 398, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 90, 315, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 96, 310, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 398, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 63, 345, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 406, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 405, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 411, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 400, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 140, 275, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 414, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 63, 354, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 407, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 416, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 410, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 140, 282, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 420, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 404, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 410, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 410, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 364, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 410, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 54, 377, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 403, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 431, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 90, 345, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 427, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 423, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 436, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 410, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 365, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 116, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 440, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 437, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 380, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 427, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 445, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 415, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 436, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 438, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 439, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 140, 315, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 63, 394, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 450, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 451, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 330, 130, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 456, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 460, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 457, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 444, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 33, 434, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 466, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 51, 420, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 470, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 471, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 466, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 440, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 48, 429, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 98, 380, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 473, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 475, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 462, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 472, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 478, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 41, 445, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 480, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 483, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 485, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 489, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 490, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 490, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 491, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 455, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 487, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 493, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 485, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c4_c5 : ∀ n : ℕ, 505 ≤ n → n ≤ 604 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 33, 469, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, 370, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 471, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 498, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 497, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 53, 456, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 260, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 502, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 44, 468, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 511, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 509, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 480, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 511, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 512, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 105, 413, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 125, 395, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 519, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 505, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 105, 420, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 517, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 525, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 33, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 515, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 516, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 530, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 515, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 525, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 470, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 530, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 39, 498, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 535, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 530, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 165, 375, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 527, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 39, 503, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 530, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 541, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 533, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 546, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 538, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 530, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 550, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 544, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 458, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 556, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 539, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 549, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 470, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 566, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 209, 360, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 200, 370, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 569, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 557, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 553, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 56, 518, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 574, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 90, 490, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 579, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 580, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 581, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 90, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 550, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 579, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 585, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 33, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 270, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 594, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 567, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 33, 566, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, 550, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 572, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c4_c6 : ∀ n : ℕ, 605 ≤ n → n ≤ 704 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 5, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 601, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 51, 553, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 585, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 600, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 602, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 605, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 604, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 595, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 609, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 603, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 285, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 39, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 608, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 615, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 610, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 105, 515, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 606, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 607, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 620, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 616, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 595, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 624, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 44, 583, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 620, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 215, 415, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 629, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 627, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 625, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 140, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 615, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 619, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 637, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 609, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 140, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 636, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 613, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 51, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 580, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 640, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 633, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 165, 483, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 614, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, 600, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 646, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 638, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 650, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 620, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 649, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 647, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 651, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 625, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 650, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 654, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 627, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 658, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 285, 380, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 140, 526, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 658, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 661, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 635, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 669, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 658, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 660, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 645, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 89, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 663, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 668, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 615, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 69, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 673, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 648, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 125, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 651, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 685, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 686, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 685, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 56, 635, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 684, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 691, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 665, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 51, 645, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 689, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 687, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 684, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 635, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 699, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c4_c7 : ∀ n : ℕ, 705 ≤ n → n ≤ 804 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 14, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 702, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 680, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 138, 574, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 696, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 695, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 86, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 709, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 623, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 711, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 245, 475, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 719, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 708, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 720, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 26, 700, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 719, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 698, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 718, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 702, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 728, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 726, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 165, 570, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 722, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 735, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 725, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 645, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 69, 672, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 735, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 741, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 730, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 726, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 33, 716, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 120, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 731, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 750, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 751, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 745, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 739, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 740, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 746, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 260, 502, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 760, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 749, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 700, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 746, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 762, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 56, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 761, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 590, 180, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 765, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 770, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 768, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 105, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 774, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 772, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 759, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 330, 450, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 686, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 767, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 779, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 690, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 777, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 785, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 778, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 770, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 783, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 763, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 789, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 782, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 768, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 765, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c4_c8 : ∀ n : ℕ, 805 ≤ n → n ≤ 904 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 5, 797, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 788, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 790, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 125, 677, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 785, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 788, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 801, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 795, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 806, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 810, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 90, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 90, 724, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 125, 690, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 814, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 799, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 803, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 814, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, 770, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 68, 754, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 176, 648, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 105, 720, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 812, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 53, 774, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 41, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 755, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 810, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 818, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 810, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 820, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 770, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 33, 804, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 824, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 765, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 839, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 841, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 841, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 810, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 817, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 845, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 812, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 245, 605, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 847, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 847, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 849, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 125, 730, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 791, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 856, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 851, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 840, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 844, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 861, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 846, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 860, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 767, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 859, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 35, 833, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 860, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 869, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 869, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 868, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 380, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 870, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 875, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 858, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 875, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 807, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 86, 797, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 56, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 856, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 792, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 873, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 859, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, 755, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 870, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 869, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 873, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 96, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 890, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 891, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 867, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 878, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 884, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 825, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 896, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c4_c9 : ∀ n : ℕ, 905 ≤ n → n ≤ 1004 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      (x = 3 ∨ x = 6) ∧
      (2 * y + 1).Prime ∧ (2 * x * y * z - 1).Prime ∧ (2 * x * y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 29, 873, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 345, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 886, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 905, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 119, 790, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 105, 805, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 56, 855, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 909, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 908, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 285, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 140, 776, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 914, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 898, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 855, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 893, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 918, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 915, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 910, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 90, 836, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 924, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 925, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 911, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 925, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 922, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 930, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 931, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 923, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 230, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 921, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 48, 889, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 935, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 933, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 105, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 939, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 245, 700, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 926, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 114, 833, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 946, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 946, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 56, 895, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 947, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 930, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 948, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, 905, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 935, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 89, 868, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 956, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, 910, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 941, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 14, 948, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, 914, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 960, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 955, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 44, 923, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 948, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 966, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 65, 905, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 21, 950, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, 964, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 221, 752, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 968, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 20, 955, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 120, 858, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 215, 765, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 973, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 972, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 981, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 114, 873, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 986, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 986, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 315, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, 955, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 113, 879, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 6, 987, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 991, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, 900, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 51, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 995, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 995, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 924, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 230, 770, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 996, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_4_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 104
  · exact solA229969c4_c0 n (by omega) hb0
  · have hb0 : 104 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 204
    · exact solA229969c4_c1 n (by omega) hb1
    · have hb1 : 204 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 304
      · exact solA229969c4_c2 n (by omega) hb2
      · have hb2 : 304 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 404
        · exact solA229969c4_c3 n (by omega) hb3
        · have hb3 : 404 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 504
          · exact solA229969c4_c4 n (by omega) hb4
          · have hb4 : 504 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 604
            · exact solA229969c4_c5 n (by omega) hb5
            · have hb5 : 604 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 704
              · exact solA229969c4_c6 n (by omega) hb6
              · have hb6 : 704 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 804
                · exact solA229969c4_c7 n (by omega) hb7
                · have hb7 : 804 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 904
                  · exact solA229969c4_c8 n (by omega) hb8
                  · have hb8 : 904 < n := not_le.mp hb8
                    exact solA229969c4_c9 n (by omega) hle
