import OMAReductions.R_OeisA227923_conjecture_2_R1

/-! Finite verification for OeisA227923.conjecture_2.R1 (range 5..1004). -/

set_option maxHeartbeats 2000000 in
private lemma solA227923c2_c0 : ∀ n : ℕ, 5 ≤ n → n ≤ 104 → (hne : n ≠ 13) →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
  := by
  intro n hnlo hnhi hne
  interval_cases n
  · exact ⟨2, 3, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 2, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 3, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 7, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact absurd rfl hne
  · exact ⟨2, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 10, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 12, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 3, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 17, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 17, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 17, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 23, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 17, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 23, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 17, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 30, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 47, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 47, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 47, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 45, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 47, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 40, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 52, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 72, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 72, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 72, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 23, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 70, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 77, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 72, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 25, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 33, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c2_c1 : ∀ n : ℕ, 105 ≤ n → n ≤ 204 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 87, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨110, 3, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 38, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 100, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 32, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 110, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 18, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 95, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 137, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 147, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 72, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 170, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 172, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 170, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 172, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 170, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨135, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 135, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 170, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 172, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 182, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c2_c2 : ∀ n : ℕ, 205 ≤ n → n ≤ 304 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨30, 175, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 143, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 213, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 177, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 215, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 213, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 215, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 213, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 215, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨175, 58, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 217, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 215, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨135, 103, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 192, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨110, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 138, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 220, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 238, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 268, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 268, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 242, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 270, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 205, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c2_c3 : ∀ n : ℕ, 305 ≤ n → n ≤ 404 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 287, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 278, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨204, 107, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 312, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 312, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 312, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 312, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 283, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 313, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 248, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 322, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 247, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 347, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 347, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 298, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 355, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c2_c4 : ∀ n : ℕ, 405 ≤ n → n ≤ 504 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨15, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 347, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 390, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 338, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 385, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨215, 213, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨110, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 357, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 425, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨124, 325, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 455, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 373, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 378, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c2_c5 : ∀ n : ℕ, 505 ≤ n → n ≤ 604 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨114, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 465, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 495, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 448, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨124, 397, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨175, 348, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 452, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 432, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨184, 352, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨205, 333, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 520, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 500, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 467, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 550, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨110, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 550, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 550, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 555, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 542, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 565, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 562, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨135, 443, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 528, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c2_c6 : ∀ n : ℕ, 605 ≤ n → n ≤ 704 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨15, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 543, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 590, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 577, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 597, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 578, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 637, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 637, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 637, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 560, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 637, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 642, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 637, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 655, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 628, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 670, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c2_c7 : ∀ n : ℕ, 705 ≤ n → n ≤ 804 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 667, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 653, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 693, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 712, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 705, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 710, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨82, 682, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨159, 612, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 707, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 775, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨124, 675, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c2_c8 : ∀ n : ℕ, 805 ≤ n → n ≤ 904 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 723, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 703, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 800, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 787, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨260, 588, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨260, 593, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨110, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 837, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 835, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨120, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨74, 822, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 850, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨70, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨72, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨215, 688, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 872, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA227923c2_c9 : ∀ n : ℕ, 905 ≤ n → n ≤ 1004 →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ x ≠ y ∧ x + y = n ∧
      (6 * x - 1).Prime ∧ (12 * x - 1).Prime ∧ (6 * y - 1).Prime ∧ (6 * y + 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨159, 747, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨170, 753, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨172, 758, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 917, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 907, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨110, 828, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 880, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨204, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨40, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 920, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨170, 798, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 940, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨32, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨205, 773, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 903, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨49, 942, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨15, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨39, 957, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨85, 913, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 978, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨264, 737, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨22, 980, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨60, 943, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 975, by decide, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA227923_conjecture_2_R1.H1 := by
  intro n hgt hne hle
  by_cases hb0 : n ≤ 104
  · exact solA227923c2_c0 n (by omega) hb0 hne
  · have hb0 : 104 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 204
    · exact solA227923c2_c1 n (by omega) hb1
    · have hb1 : 204 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 304
      · exact solA227923c2_c2 n (by omega) hb2
      · have hb2 : 304 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 404
        · exact solA227923c2_c3 n (by omega) hb3
        · have hb3 : 404 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 504
          · exact solA227923c2_c4 n (by omega) hb4
          · have hb4 : 504 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 604
            · exact solA227923c2_c5 n (by omega) hb5
            · have hb5 : 604 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 704
              · exact solA227923c2_c6 n (by omega) hb6
              · have hb6 : 704 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 804
                · exact solA227923c2_c7 n (by omega) hb7
                · have hb7 : 804 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 904
                  · exact solA227923c2_c8 n (by omega) hb8
                  · have hb8 : 904 < n := not_le.mp hb8
                    exact solA227923c2_c9 n (by omega) hle
