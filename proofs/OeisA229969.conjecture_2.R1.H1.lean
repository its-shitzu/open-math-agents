import OMAReductions.R_OeisA229969_conjecture_2_R1

/-! Finite verification for OeisA229969.conjecture_2.R1 (range 7..1006). -/

set_option maxHeartbeats 2000000 in
private lemma solA229969c2_c0 : ∀ n : ℕ, 7 ≤ n → n ≤ 106 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 2, 2, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 3, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 4, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 4, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 4, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 7, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 6, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 9, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 10, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 9, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 15, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 15, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 10, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 16, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 19, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 19, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 15, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 22, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 21, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 15, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 21, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 22, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 15, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 22, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 22, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 19, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 16, 19, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 34, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 42, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 42, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 37, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 34, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 49, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 10, 36, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 34, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 42, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 49, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 55, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 54, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 54, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 57, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 64, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 49, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 34, 34, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 19, 49, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 55, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 64, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 54, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 55, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 75, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 75, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 76, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 75, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 76, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 42, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 82, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 79, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 84, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 79, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 84, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 90, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 91, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 82, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 49, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 90, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 91, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 99, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c2_c1 : ∀ n : ℕ, 107 ≤ n → n ≤ 206 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 22, 82, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 96, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 97, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 99, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 99, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 91, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 64, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 99, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 91, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 114, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 114, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 117, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 117, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 114, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 120, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 120, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 117, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 115, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 121, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 117, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 64, 64, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 99, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 120, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 126, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 129, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 129, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 52, 82, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 55, 79, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 114, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 37, 97, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 129, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 129, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 136, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 121, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 136, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 117, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 139, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 129, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 52, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 76, 76, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 55, 96, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 76, 76, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 136, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 136, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 157, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 154, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 159, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 114, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 64, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 120, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 75, 90, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 121, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 159, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 157, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 166, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 169, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 10, 156, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 19, 154, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 169, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 84, 99, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 159, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 75, 114, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 10, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 187, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 21, 174, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 195, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 34, 166, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 199, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c2_c2 : ∀ n : ℕ, 207 ≤ n → n ≤ 306 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 87, 117, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 201, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, 120, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 24, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 201, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 79, 136, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 199, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30, 195, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 129, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 199, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 34, 195, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 55, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 229, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 229, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 231, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 96, 139, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 222, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 231, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 240, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 229, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 79, 166, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 240, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 199, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 244, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 240, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 244, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 54, 195, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 24, 231, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 159, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 64, 199, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 262, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 261, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 84, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 115, 154, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 99, 169, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 114, 159, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 262, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 255, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 91, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 255, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 229, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 15, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 114, 166, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 57, 222, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 271, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 262, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 240, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 24, 261, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 82, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 285, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 84, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 82, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 286, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 84, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 294, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 262, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 286, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c2_c3 : ∀ n : ℕ, 307 ≤ n → n ≤ 406 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 15, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 300, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 286, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 304, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 286, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 210, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 240, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 79, 231, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 91, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 304, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 304, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 285, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 294, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 100, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 21, 294, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 310, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 300, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 34, 286, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 304, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 120, 201, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 2, 321, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 229, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 79, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 34, 300, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 331, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 76, 261, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 16, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 159, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 82, 262, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 120, 222, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 114, 231, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 115, 231, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 10, 331, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 100, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 169, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 30, 321, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 339, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 19, 331, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 175, 184, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 37, 321, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 360, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 169, 199, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 117, 252, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 24, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 9, 351, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 19, 351, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 52, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 154, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 180, 195, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 91, 286, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 304, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 360, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 372, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 379, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 70, 310, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 192, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 100, 285, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 54, 331, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 166, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30, 360, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 174, 216, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 379, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 379, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 15, 372, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 166, 234, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c2_c4 : ∀ n : ℕ, 407 ≤ n → n ≤ 506 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 19, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 52, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 76, 331, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 379, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 115, 294, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 21, 387, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 387, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 139, 271, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 379, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, 285, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 412, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 100, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 414, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 120, 304, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 79, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 177, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 199, 229, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 420, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 420, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, 229, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 19, 414, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 52, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 91, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 55, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 439, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 439, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 114, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 441, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 444, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 439, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 439, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 210, 240, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 441, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 166, 286, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 166, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 205, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 454, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 114, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 444, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 175, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 175, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 420, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 217, 250, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 54, 414, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 210, 262, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 136, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 471, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 474, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 379, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 477, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 477, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 180, 300, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 220, 262, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 136, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 474, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 69, 414, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 184, 304, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 477, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, 285, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 91, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 76, 415, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 210, 285, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 489, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 76, 420, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 166, 331, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 79, 420, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 496, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 117, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 10, 486, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c2_c5 : ∀ n : ℕ, 507 ≤ n → n ≤ 606 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 30, 474, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 489, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 477, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 499, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 507, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 507, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 180, 331, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 114, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 229, 286, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 507, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 229, 289, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30, 489, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 516, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 477, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 54, 471, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 54, 471, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 507, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 525, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 532, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 511, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 10, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 535, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 210, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 24, 516, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 535, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 444, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 535, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 34, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 132, 411, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 532, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 201, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 135, 411, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 129, 420, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 526, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 477, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 195, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 546, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 114, 441, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 535, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 52, 507, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 229, 331, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 516, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 121, 441, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, 477, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 55, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 549, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 474, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 141, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 114, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 91, 489, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 252, 330, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 54, 526, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 100, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 582, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 36, 547, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 91, 496, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 582, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 22, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 582, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 231, 360, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 79, 511, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 582, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 75, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 49, 546, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 594, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 594, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 594, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c2_c6 : ∀ n : ℕ, 607 ≤ n → n ≤ 706 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 42, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 220, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 220, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 169, 439, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 126, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 609, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 82, 535, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 609, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 615, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 36, 582, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 30, 586, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 147, 477, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 184, 441, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 582, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 70, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 10, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 625, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 609, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 625, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 220, 415, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 199, 439, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 120, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 619, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 639, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 159, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, 439, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30, 615, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 220, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 646, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 120, 532, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 136, 516, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 652, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 9, 640, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 654, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 654, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 652, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 640, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 30, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 652, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 660, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 646, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 652, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 625, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, 582, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 625, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 654, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 652, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 154, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 79, 594, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 100, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 10, 661, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 114, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 54, 625, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 55, 625, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 652, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 199, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 654, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 120, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 76, 609, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 76, 609, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 157, 532, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 681, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 7, 681, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 76, 615, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 346, 346, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 652, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 684, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 691, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 652, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 691, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 90, 609, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 691, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 147, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 654, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c2_c7 : ∀ n : ℕ, 707 ≤ n → n ≤ 806 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 52, 652, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42, 660, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 660, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 91, 619, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 82, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 229, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 195, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 714, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 715, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 715, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 84, 639, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 324, 399, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 115, 609, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 229, 496, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 715, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 289, 439, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 714, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 684, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 726, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 69, 660, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 70, 660, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 175, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 91, 646, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 157, 582, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 220, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 724, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 139, 601, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 714, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 742, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 741, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 744, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 726, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 229, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 741, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 100, 652, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 654, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 244, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 379, 379, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 120, 639, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 330, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 756, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 289, 474, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 742, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 324, 441, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 36, 724, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 114, 654, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 64, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 55, 714, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 331, 439, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 742, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 289, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 15, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 220, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 34, 741, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 231, 549, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 742, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 54, 730, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 166, 619, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 784, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 784, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 744, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 75, 714, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 786, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 744, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 792, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 792, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 180, 615, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 82, 715, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 205, 586, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 792, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 24, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 784, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 799, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 175, 625, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c2_c8 : ∀ n : ℕ, 807 ≤ n → n ≤ 906 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 99, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 786, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 177, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 64, 744, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 379, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 244, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 54, 756, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 346, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 714, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 792, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 385, 430, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 175, 640, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 351, 460, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 744, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 285, 535, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 331, 489, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 379, 444, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 82, 742, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 132, 691, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 52, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 84, 744, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 30, 799, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 220, 609, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 372, 456, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 829, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 784, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 129, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 79, 756, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 834, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 210, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 114, 726, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 744, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 799, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 100, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 799, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 229, 619, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 847, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 231, 619, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 147, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 19, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 195, 660, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 21, 834, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 849, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 136, 724, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 121, 741, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 120, 744, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 862, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 300, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 75, 792, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 84, 784, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 240, 630, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 399, 471, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 862, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 861, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 829, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 55, 819, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 871, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 231, 646, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 877, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 874, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 871, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 129, 756, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 877, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 444, 444, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 847, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 889, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 16, 874, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 114, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 892, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 385, 510, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 117, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 9, 889, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 892, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 895, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 9, 889, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 892, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 411, 489, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c2_c9 : ∀ n : ℕ, 907 ≤ n → n ≤ 1006 →
    ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({3, 4, 6, 10, 15} : Finset ℕ) ∧
      (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧
      (2 * x * y - 1).Prime ∧ (2 * x * z - 1).Prime ∧ (2 * y * z - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 12, 892, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 24, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 901, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, 892, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 166, 741, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 117, 792, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 906, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 220, 691, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 15, 895, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 64, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 912, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 21, 894, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 385, 532, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 84, 834, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 175, 744, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 205, 715, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 136, 784, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 877, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 136, 786, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 177, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 210, 715, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 30, 895, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 330, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 444, 484, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 889, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 465, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 24, 906, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 40, 892, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 924, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, 912, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 220, 715, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 55, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 892, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 889, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 147, 792, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 90, 849, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 936, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 465, 477, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 52, 892, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 220, 724, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 231, 714, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 2, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 220, 730, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 169, 784, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 912, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 951, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 129, 829, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 70, 889, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 951, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 100, 862, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 954, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 430, 535, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 10, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 16, 951, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 330, 639, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 967, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 966, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 465, 507, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 84, 889, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 967, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 454, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 9, 966, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 10, 966, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 199, 780, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 195, 784, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 79, 901, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 199, 784, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 192, 792, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 34, 951, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 12, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 99, 889, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 49, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 45, 945, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 49, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 990, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, 990, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 220, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 121, 874, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 990, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 199, 799, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 42, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 997, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 6, 994, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 42, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 994, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_2_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 106
  · exact solA229969c2_c0 n (by omega) hb0
  · have hb0 : 106 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 206
    · exact solA229969c2_c1 n (by omega) hb1
    · have hb1 : 206 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 306
      · exact solA229969c2_c2 n (by omega) hb2
      · have hb2 : 306 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 406
        · exact solA229969c2_c3 n (by omega) hb3
        · have hb3 : 406 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 506
          · exact solA229969c2_c4 n (by omega) hb4
          · have hb4 : 506 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 606
            · exact solA229969c2_c5 n (by omega) hb5
            · have hb5 : 606 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 706
              · exact solA229969c2_c6 n (by omega) hb6
              · have hb6 : 706 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 806
                · exact solA229969c2_c7 n (by omega) hb7
                · have hb7 : 806 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 906
                  · exact solA229969c2_c8 n (by omega) hb8
                  · have hb8 : 906 < n := not_le.mp hb8
                    exact solA229969c2_c9 n (by omega) hle
