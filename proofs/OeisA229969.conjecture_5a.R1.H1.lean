import OMAReductions.R_OeisA229969_conjecture_5a_R1

/-! Finite verification for OeisA229969.conjecture_5a.R1 (range 6..1005). -/

set_option maxHeartbeats 2000000 in
private lemma solA229969c5a_c0 : ∀ n : ℕ, 6 ≤ n → n ≤ 105 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 2, 2, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 4, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 4, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 6, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 7, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 6, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 9, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 10, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 10, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 12, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 9, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 12, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 15, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 16, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 16, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 12, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 19, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 8, 10, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 21, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 22, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 21, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 24, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 24, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 22, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 27, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 14, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 27, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 31, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 24, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 34, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 34, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 37, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 24, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 33, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 40, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 42, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 42, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 45, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 42, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 45, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 42, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 49, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 42, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 51, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 52, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 49, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 54, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 55, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 52, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 57, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 57, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 40, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 42, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 34, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 60, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 64, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 64, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 66, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 66, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 66, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 69, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 66, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 60, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 66, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 75, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 76, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 76, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 24, 48, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 79, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 72, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 82, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 76, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 84, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 84, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 82, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 87, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 84, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 87, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 91, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 87, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 66, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 82, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 97, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 100, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 91, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5a_c1 : ∀ n : ℕ, 106 ≤ n → n ≤ 205 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨6, 30, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 100, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 93, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 106, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 106, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 84, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 99, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 108, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 112, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 106, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 115, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 117, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 117, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 121, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 117, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 129, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 129, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 136, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 129, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 124, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 139, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 141, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 142, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 141, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 135, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 147, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 147, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 147, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 148, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 154, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 154, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 157, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 159, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 157, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 159, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 25, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 166, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 154, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 162, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 169, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 142, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42, 127, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 84, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 169, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 174, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 175, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 136, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 177, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 175, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 177, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 169, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 184, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 172, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 187, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 184, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 175, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 190, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 190, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 192, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 184, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 192, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 190, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 184, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 199, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 70, 132, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 201, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5a_c2 : ∀ n : ℕ, 206 ≤ n → n ≤ 305 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 84, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 199, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 64, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 205, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 166, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 3, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 205, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 211, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 204, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 205, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 217, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 214, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 220, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 220, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 222, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 195, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 222, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 222, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42, 184, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 229, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 8, 220, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 231, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 232, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 229, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 234, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 234, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 220, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 234, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 240, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 240, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 234, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 240, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 244, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 220, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 225, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 238, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 255, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 255, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 238, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 255, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 264, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 240, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 271, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 232, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 274, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 274, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 24, 246, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 279, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 271, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 261, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 285, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 286, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 286, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 264, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 289, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 25, 264, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 240, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 289, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 297, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 234, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 297, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 301, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5a_c3 : ∀ n : ℕ, 306 ≤ n → n ≤ 405 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 10, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 289, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 304, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 304, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 264, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 307, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 304, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 309, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 312, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 316, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 316, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 64, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 321, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 322, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 321, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 324, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 324, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 322, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 327, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 327, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 331, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 322, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 337, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 339, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 252, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 327, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 342, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 324, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 342, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 340, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 346, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 342, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 334, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 324, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 70, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 351, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 301, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 340, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 355, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 342, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 345, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 294, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 355, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 351, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 357, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 364, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 364, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42, 322, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 367, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 304, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 355, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 370, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 370, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 372, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 372, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 355, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 376, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 370, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 348, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 379, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 372, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 381, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 372, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 381, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 385, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 156, 232, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 387, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 385, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 351, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 390, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 394, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 394, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 390, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 387, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 364, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 399, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 372, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 376, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5a_c4 : ∀ n : ℕ, 406 ≤ n → n ≤ 505 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨6, 60, 340, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 399, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 376, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 405, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 406, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 406, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 402, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 399, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 372, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 411, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 412, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 405, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 415, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 406, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 25, 390, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 403, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 72, 352, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 427, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 406, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 429, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 430, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 430, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 430, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 424, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 439, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 442, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 439, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 444, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 87, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 444, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 444, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 441, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 408, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 387, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 442, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 450, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 454, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 454, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 439, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 460, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 30, 430, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 444, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 444, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 465, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 460, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 444, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 469, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 460, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 471, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 465, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 474, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 470, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 412, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 477, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 474, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 477, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 70, 408, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 477, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 454, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 480, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 484, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 484, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 474, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 484, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 489, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 210, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 37, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 492, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 484, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 58, 435, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 496, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 496, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 484, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 499, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 492, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 495, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5a_c5 : ∀ n : ℕ, 506 ≤ n → n ≤ 605 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 12, 492, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 496, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 490, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 505, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 507, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 507, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 511, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 507, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 492, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 477, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 517, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 502, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 30, 490, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 526, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 504, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 442, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 532, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 526, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 528, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 535, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 532, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 100, 435, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 535, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 528, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 532, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 544, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 525, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 547, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 549, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 552, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 531, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 552, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 552, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 528, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 559, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 552, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 558, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 562, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 549, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 550, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 562, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 45, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 78, 490, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 552, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 39, 532, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 156, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 577, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 544, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 492, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 577, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 562, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 565, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 586, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 568, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 552, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 591, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 586, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 594, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 132, 465, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 597, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 594, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 588, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 601, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5a_c6 : ∀ n : ℕ, 606 ≤ n → n ≤ 705 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 10, 594, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 19, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 594, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 52, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42, 562, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 607, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 609, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 282, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 601, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 594, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 615, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 619, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 609, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 625, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 240, 385, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 594, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 603, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 640, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 642, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 645, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 646, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 645, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 634, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 649, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 651, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 646, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 654, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 642, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 654, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 654, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 661, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 658, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 664, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 625, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 60, 610, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 639, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 655, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 96, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 654, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 681, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, 651, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 684, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 132, 555, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 76, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 687, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 174, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 684, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 30, 658, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 691, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 664, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 688, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 642, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 687, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 60, 634, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 687, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 669, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5a_c7 : ∀ n : ℕ, 706 ≤ n → n ≤ 805 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨6, 10, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 51, 654, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 640, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 705, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 126, 582, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 705, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 94, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 705, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 52, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 705, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 712, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 715, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 712, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 717, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 715, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 252, 471, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 703, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 724, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 727, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 45, 682, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 730, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 210, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 723, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 736, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 736, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 732, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 741, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 742, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 741, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 745, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 742, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 747, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 730, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 747, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 19, 732, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 730, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 753, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 742, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 762, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 753, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 766, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 766, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 64, 702, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 762, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 742, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 747, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 772, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 745, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 30, 742, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 775, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 777, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 775, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 774, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 784, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 784, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 784, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 784, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 790, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 753, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 790, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 799, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 801, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5a_c8 : ∀ n : ℕ, 806 ≤ n → n ≤ 905 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 24, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 801, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 805, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 807, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 801, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 811, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 799, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 814, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 814, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 100, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 819, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 807, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 210, 610, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 814, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 822, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 762, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 805, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 798, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 829, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 790, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 832, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 829, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 835, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, 772, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 60, 775, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 835, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 820, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 801, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 814, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 840, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 832, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 840, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 847, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 814, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 849, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 220, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 819, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 855, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 246, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 82, 774, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 807, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 70, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 862, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 51, 814, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42, 820, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 855, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 862, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 867, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 867, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 871, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 862, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 862, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 874, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 874, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 862, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 877, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 100, 780, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 873, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 880, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 877, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 840, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, 861, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 880, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 18, 865, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 96, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 880, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 28, 858, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 889, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 880, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 885, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 892, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 889, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 895, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 892, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 885, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 114, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 858, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 901, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5a_c9 : ∀ n : ℕ, 906 ≤ n → n ≤ 1005 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({2, 6, 10} : Finset ℕ) ∧
      (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 70, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 898, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 192, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 895, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 906, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 75, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 906, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 192, 720, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 892, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 906, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 916, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 892, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 94, 822, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 27, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 892, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 12, 907, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 916, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 924, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 60, 865, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 19, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 100, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 931, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 924, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 922, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 934, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 934, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 937, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, 924, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 939, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 942, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 951, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 951, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 52, 906, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 957, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 156, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 78, 880, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 957, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 49, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 967, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 945, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 180, 792, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 967, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 120, 850, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, 934, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 976, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 976, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 64, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 70, 912, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 1, 978, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 954, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 9, 976, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 4, 978, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 12, 975, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 232, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 987, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, 987, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 990, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 990, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 70, 924, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 3, 988, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 994, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 967, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 984, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 997, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 999, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 1000, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 1000, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_5a_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 105
  · exact solA229969c5a_c0 n (by omega) hb0
  · have hb0 : 105 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 205
    · exact solA229969c5a_c1 n (by omega) hb1
    · have hb1 : 205 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 305
      · exact solA229969c5a_c2 n (by omega) hb2
      · have hb2 : 305 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 405
        · exact solA229969c5a_c3 n (by omega) hb3
        · have hb3 : 405 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 505
          · exact solA229969c5a_c4 n (by omega) hb4
          · have hb4 : 505 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 605
            · exact solA229969c5a_c5 n (by omega) hb5
            · have hb5 : 605 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 705
              · exact solA229969c5a_c6 n (by omega) hb6
              · have hb6 : 705 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 805
                · exact solA229969c5a_c7 n (by omega) hb7
                · have hb7 : 805 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 905
                  · exact solA229969c5a_c8 n (by omega) hb8
                  · have hb8 : 905 < n := not_le.mp hb8
                    exact solA229969c5a_c9 n (by omega) hle
