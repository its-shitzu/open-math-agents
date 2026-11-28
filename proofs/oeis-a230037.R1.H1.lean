import OMAReductions.R_oeis_a230037_R1

/-! Finite verification for oeis-a230037.R1 (range 3..1002). -/

set_option maxHeartbeats 2000000 in
private lemma sola230037_c0 : ∀ n : ℕ, 3 ≤ n → n ≤ 102 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * z - 1).Prime ∧
      (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 1, 1, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 2, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 3, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 3, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 5, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 5, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 7, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 7, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 7, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 10, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 10, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 10, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 17, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 17, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 23, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 23, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 17, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 47, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 47, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 47, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 47, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 72, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 72, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 72, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 72, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230037_c1 : ∀ n : ℕ, 103 ≤ n → n ≤ 202 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * z - 1).Prime ∧
      (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 2, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 25, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 47, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 10, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 170, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 170, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 172, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 172, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 172, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 170, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 172, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230037_c2 : ∀ n : ℕ, 203 ≤ n → n ≤ 302 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * z - 1).Prime ∧
      (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 10, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 170, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 213, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 213, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 215, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 215, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 213, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 215, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 213, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 213, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 45, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 268, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 268, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 268, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 268, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 268, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230037_c3 : ∀ n : ℕ, 303 ≤ n → n ≤ 402 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * z - 1).Prime ∧
      (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 32, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 87, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 137, 172, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 312, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 312, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 312, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 312, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 95, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 312, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 347, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 347, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 47, 347, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230037_c4 : ∀ n : ℕ, 403 ≤ n → n ≤ 502 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * z - 1).Prime ∧
      (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 5, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 87, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 347, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 40, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 100, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 107, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 103, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 95, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 95, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 137, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 143, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 137, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230037_c5 : ∀ n : ℕ, 503 ≤ n → n ≤ 602 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * z - 1).Prime ∧
      (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 2, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 135, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 77, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 47, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 213, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 137, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 238, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 215, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 47, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 550, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 550, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 550, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 550, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 238, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230037_c6 : ∀ n : ℕ, 603 ≤ n → n ≤ 702 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * z - 1).Prime ∧
      (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 5, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 47, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 70, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 637, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 637, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 637, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 268, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 637, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 103, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 110, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230037_c7 : ∀ n : ℕ, 703 ≤ n → n ≤ 802 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * z - 1).Prime ∧
      (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 32, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 70, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 47, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230037_c8 : ∀ n : ℕ, 803 ≤ n → n ≤ 902 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * z - 1).Prime ∧
      (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 2, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 77, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 47, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 103, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 45, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 95, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 110, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 77, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 33, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 278, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 103, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 103, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 77, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 72, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 103, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230037_c9 : ∀ n : ℕ, 903 ≤ n → n ≤ 1002 →
    ∃ x y z : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ (6 * x - 1).Prime ∧
      (6 * x + 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime ∧ (6 * z - 1).Prime ∧
      (6 * z + 1).Prime ∧ (6 * x * y - 1).Prime ∧ (6 * x * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 30, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 70, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 138, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 38, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 268, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 58, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 30, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 1, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 2, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 3, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 77, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 5, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 213, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 7, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 32, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 10, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 238, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 12, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 52, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 17, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 18, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 177, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 25, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, 23, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a230037_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 102
  · exact sola230037_c0 n (by omega) hb0
  · have hb0 : 102 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 202
    · exact sola230037_c1 n (by omega) hb1
    · have hb1 : 202 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 302
      · exact sola230037_c2 n (by omega) hb2
      · have hb2 : 302 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 402
        · exact sola230037_c3 n (by omega) hb3
        · have hb3 : 402 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 502
          · exact sola230037_c4 n (by omega) hb4
          · have hb4 : 502 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 602
            · exact sola230037_c5 n (by omega) hb5
            · have hb5 : 602 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 702
              · exact sola230037_c6 n (by omega) hb6
              · have hb6 : 702 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 802
                · exact sola230037_c7 n (by omega) hb7
                · have hb7 : 802 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 902
                  · exact sola230037_c8 n (by omega) hb8
                  · have hb8 : 902 < n := not_le.mp hb8
                    exact sola230037_c9 n (by omega) hle
