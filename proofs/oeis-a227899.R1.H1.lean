import OMAReductions.R_oeis_a227899_R1

/-! Finite verification for oeis-a227899.R1 (range 4..754). -/

set_option maxHeartbeats 2000000 in
private lemma sola227899_c0 : ∀ n : ℕ, 4 ≤ n → n ≤ 103 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧ (n ^ 2 + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227899_c1 : ∀ n : ℕ, 104 ≤ n → n ≤ 203 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧ (n ^ 2 + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227899_c2 : ∀ n : ℕ, 204 ≤ n → n ≤ 303 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧ (n ^ 2 + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227899_c3 : ∀ n : ℕ, 304 ≤ n → n ≤ 403 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧ (n ^ 2 + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨151, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227899_c4 : ∀ n : ℕ, 404 ≤ n → n ≤ 503 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧ (n ^ 2 + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227899_c5 : ∀ n : ℕ, 504 ≤ n → n ≤ 603 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧ (n ^ 2 + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨479, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨421, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨271, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227899_c6 : ∀ n : ℕ, 604 ≤ n → n ≤ 703 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧ (n ^ 2 + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨149, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227899_c7 : ∀ n : ℕ, 704 ≤ n → n ≤ 754 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (3 * p - 4).Prime ∧ (n ^ 2 + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨409, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨229, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a227899_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 103
  · exact sola227899_c0 n (by omega) hb0
  · have hb0 : 103 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 203
    · exact sola227899_c1 n (by omega) hb1
    · have hb1 : 203 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 303
      · exact sola227899_c2 n (by omega) hb2
      · have hb2 : 303 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 403
        · exact sola227899_c3 n (by omega) hb3
        · have hb3 : 403 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 503
          · exact sola227899_c4 n (by omega) hb4
          · have hb4 : 503 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 603
            · exact sola227899_c5 n (by omega) hb5
            · have hb5 : 603 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 703
              · exact sola227899_c6 n (by omega) hb6
              · have hb6 : 703 < n := not_le.mp hb6
                exact sola227899_c7 n (by omega) hle
