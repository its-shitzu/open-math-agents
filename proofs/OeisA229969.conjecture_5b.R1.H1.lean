import OMAReductions.R_OeisA229969_conjecture_5b_R1

/-! Finite verification for OeisA229969.conjecture_5b.R1 (range 3..1002). -/

set_option maxHeartbeats 2000000 in
private lemma solA229969c5b_c0 : ∀ n : ℕ, 3 ≤ n → n ≤ 102 → (hne : n ≠ 16) →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
  := by
  intro n hnlo hnhi hne
  interval_cases n
  · exact ⟨1, 1, 1, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 2, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 4, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 6, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 6, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 6, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 6, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 10, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 6, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 12, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 10, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact absurd rfl hne
  · exact ⟨1, 6, 10, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 16, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 12, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 22, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 22, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 16, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 28, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, 26, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, 18, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 20, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 28, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 40, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 39, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 42, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 28, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 40, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 46, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 36, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 30, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 40, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 48, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 46, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 52, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 51, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 40, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 46, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 54, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 52, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 58, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 42, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 60, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 58, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 56, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 60, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 56, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 63, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 66, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 46, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 54, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 60, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 66, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 72, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 68, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 74, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 72, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 78, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 78, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 78, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 78, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 82, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 81, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 54, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 83, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 50, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 72, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 88, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 78, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 10, 76, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 88, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 78, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 74, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 60, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 72, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 100, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5b_c1 : ∀ n : ℕ, 103 ≤ n → n ≤ 202 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 6, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 102, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 100, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 102, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 106, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 102, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 108, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 82, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 90, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 108, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 112, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 111, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 40, 70, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 112, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 112, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 116, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 108, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 110, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 106, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 116, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 106, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 112, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 130, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 114, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 130, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 128, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 106, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 136, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 102, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 140, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 136, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, 120, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 148, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 150, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 148, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 146, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 150, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, 128, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 153, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 148, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 158, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 162, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 23, 140, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 106, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 166, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 38, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 148, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 168, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 166, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 172, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 168, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 40, 136, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 174, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 172, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 178, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 162, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 172, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 178, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 176, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 126, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 96, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 172, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 186, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 190, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 192, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 190, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 186, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 192, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 196, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 192, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5b_c2 : ∀ n : ℕ, 203 ≤ n → n ≤ 302 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 12, 190, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 200, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 66, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 156, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 190, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 204, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 70, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 200, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 200, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 180, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 186, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 40, 178, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 200, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 222, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 166, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 194, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 226, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 78, 150, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 222, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 232, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 232, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 230, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 238, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 240, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 238, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 44, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 238, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 230, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 216, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 238, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 238, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 222, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 114, 138, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 226, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 44, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 226, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 256, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 238, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 228, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 262, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 62, 200, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 232, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 268, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 268, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 254, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 276, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 250, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 268, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 280, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 276, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 268, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 278, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 284, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 280, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 288, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 280, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 292, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 276, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 96, 198, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 280, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 86, 210, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 292, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 296, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5b_c3 : ∀ n : ℕ, 303 ≤ n → n ≤ 402 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 46, 256, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 268, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, 278, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 42, 268, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 282, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 312, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 46, 268, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 312, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 316, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 312, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 288, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 148, 172, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 200, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 312, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 320, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 321, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 288, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 70, 256, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 316, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 326, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 108, 222, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 326, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 338, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 316, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 338, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 346, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 42, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 348, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 40, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 320, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 280, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 352, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 348, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 168, 186, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 352, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 354, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 352, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 358, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 348, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 358, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 354, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 348, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 44, 320, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 126, 240, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 358, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 350, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 372, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 346, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 326, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 372, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 326, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 66, 312, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 382, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 40, 346, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 384, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 382, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 388, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 330, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 388, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 338, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 358, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 386, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 396, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 388, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 380, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 388, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 400, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5b_c4 : ∀ n : ℕ, 403 ≤ n → n ≤ 502 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 6, 396, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 400, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 398, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 404, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 42, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 408, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 400, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 46, 360, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 400, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 410, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 396, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 100, 316, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 396, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 418, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 42, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 112, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 414, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 408, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 410, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 46, 382, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 426, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 430, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 430, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 380, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 400, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 386, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 442, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 78, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 426, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 46, 400, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 426, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 430, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 448, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 56, 390, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 442, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 448, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 44, 410, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 420, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 448, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 460, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 126, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 462, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 148, 316, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 78, 386, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 466, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 408, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 114, 354, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 448, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 468, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 466, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 470, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 174, 300, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 166, 310, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 140, 336, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 462, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 478, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 462, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 210, 270, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 478, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 476, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 466, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 470, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 466, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 470, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 478, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 490, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 114, 378, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 478, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 464, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 476, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 462, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5b_c5 : ∀ n : ℕ, 503 ≤ n → n ≤ 602 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 4, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 502, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 66, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 198, 306, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 490, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 504, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 490, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 508, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 102, 408, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 500, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 502, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 508, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 506, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 508, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 486, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 522, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 516, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 522, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 524, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 66, 462, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 508, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 410, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 502, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 530, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 504, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 46, 490, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 534, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 522, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 530, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 522, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 540, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 100, 442, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 534, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 540, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 56, 488, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 180, 366, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 548, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 540, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 534, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 46, 508, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 44, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 540, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 556, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, 508, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 558, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 562, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 100, 466, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 564, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 562, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 568, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, 432, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 570, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 568, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 564, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 570, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, 548, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 570, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 530, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 556, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 534, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 40, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 586, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 150, 438, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 558, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 568, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 470, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 586, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 592, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 586, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 590, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 568, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 598, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 540, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 600, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5b_c6 : ∀ n : ℕ, 603 ≤ n → n ≤ 702 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 2, 600, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 600, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 148, 456, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 554, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 570, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 598, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 608, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 106, 508, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 596, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 600, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 608, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 70, 556, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 624, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 614, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 624, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 614, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 624, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 640, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 642, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 46, 598, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 646, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 642, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 592, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 648, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 646, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 156, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 648, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 56, 600, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 646, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 658, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 162, 498, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 46, 618, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 68, 596, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, 570, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 658, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 642, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 650, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 612, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 672, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 658, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 672, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 676, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 648, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 650, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 676, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 682, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 78, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 78, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 682, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 140, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 682, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 686, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 672, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 658, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 680, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 40, 658, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 682, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5b_c7 : ∀ n : ℕ, 703 ≤ n → n ≤ 802 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 30, 672, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 78, 624, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 704, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 708, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 200, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 708, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, 686, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 108, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 156, 558, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 196, 520, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 718, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 78, 642, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 210, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 716, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 708, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 704, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 700, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 140, 590, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 732, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 718, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 716, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 46, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 716, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 738, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 718, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 738, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 742, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 198, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 168, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 742, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 746, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 732, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 70, 682, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 704, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 66, 690, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 112, 646, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 114, 644, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 78, 682, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 760, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 714, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 760, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 716, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 760, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 716, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 42, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 768, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, 718, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 760, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 772, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 228, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 772, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 774, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 768, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 776, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 750, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 660, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 130, 652, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 776, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 768, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 44, 740, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 240, 546, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 70, 718, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 774, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, 738, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 320, 470, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 66, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 774, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 196, 598, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 746, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 760, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 796, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 772, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 798, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5b_c8 : ∀ n : ℕ, 803 ≤ n → n ≤ 902 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 16, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 800, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 798, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 46, 760, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 804, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 808, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 42, 768, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 238, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 806, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 808, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 820, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 822, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 148, 676, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 818, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 210, 616, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 826, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 822, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 56, 776, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 820, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 78, 760, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 838, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 822, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 26, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 826, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, 818, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 786, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 820, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 846, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 848, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 852, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 136, 718, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, 828, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 826, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 856, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 852, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 858, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 40, 820, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 740, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 858, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 862, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 108, 756, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 774, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 862, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, 846, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 858, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 866, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 240, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 56, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 856, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 870, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 858, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 860, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 270, 606, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 852, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 880, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 852, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 882, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 238, 646, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 854, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 882, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 886, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 870, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 862, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 888, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 882, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 44, 848, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 126, 768, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 846, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 886, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 98, 800, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 882, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA229969c5b_c9 : ∀ n : ℕ, 903 ≤ n → n ≤ 1002 →
    ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
      x ∈ ({1, 2, 6} : Finset ℕ) ∧
      (x * y + 1).Prime ∧ (x * z + 1).Prime ∧ (y * z + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 16, 886, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, 808, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 854, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 96, 810, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 906, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 70, 838, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 882, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 910, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 906, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 78, 834, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 28, 886, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, 900, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 856, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 116, 800, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 42, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 918, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 40, 880, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, 800, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 918, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 56, 866, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 66, 858, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 894, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 16, 910, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 918, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 928, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 78, 852, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 920, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 910, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 928, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 68, 866, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 60, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 882, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 312, 630, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 216, 726, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 940, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 946, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 918, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 448, 502, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 440, 510, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 66, 886, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 952, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 918, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 78, 876, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 946, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 950, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 946, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 956, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 42, 918, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 952, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, 956, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 946, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, 956, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 936, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 952, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 970, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 66, 906, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 228, 744, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 970, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 956, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 970, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 976, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 48, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 100, 880, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 970, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 6, 976, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 982, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 4, 982, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 56, 930, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 36, 952, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 986, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 108, 882, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 990, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 22, 970, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, 966, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 976, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 44, 950, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 420, 576, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 996, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 996, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 996, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 990, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 998, by decide, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_5b_R1.H1 := by
  intro n hgt hne hle
  by_cases hb0 : n ≤ 102
  · exact solA229969c5b_c0 n (by omega) hb0 hne
  · have hb0 : 102 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 202
    · exact solA229969c5b_c1 n (by omega) hb1
    · have hb1 : 202 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 302
      · exact solA229969c5b_c2 n (by omega) hb2
      · have hb2 : 302 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 402
        · exact solA229969c5b_c3 n (by omega) hb3
        · have hb3 : 402 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 502
          · exact solA229969c5b_c4 n (by omega) hb4
          · have hb4 : 502 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 602
            · exact solA229969c5b_c5 n (by omega) hb5
            · have hb5 : 602 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 702
              · exact solA229969c5b_c6 n (by omega) hb6
              · have hb6 : 702 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 802
                · exact solA229969c5b_c7 n (by omega) hb7
                · have hb7 : 802 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 902
                  · exact solA229969c5b_c8 n (by omega) hb8
                  · have hb8 : 902 < n := not_le.mp hb8
                    exact solA229969c5b_c9 n (by omega) hle
