import OMAReductions.R_oeis_a227898_R1

/-! Finite verification for oeis-a227898.R1 (range 6..906). -/

set_option maxHeartbeats 2000000 in
private lemma sola227898_c0 : ∀ n : ℕ, 6 ≤ n → n ≤ 105 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227898_c1 : ∀ n : ℕ, 106 ≤ n → n ≤ 205 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227898_c2 : ∀ n : ℕ, 206 ≤ n → n ≤ 305 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227898_c3 : ∀ n : ℕ, 306 ≤ n → n ≤ 405 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227898_c4 : ∀ n : ℕ, 406 ≤ n → n ≤ 505 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨107, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227898_c5 : ∀ n : ℕ, 506 ≤ n → n ≤ 605 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227898_c6 : ∀ n : ℕ, 606 ≤ n → n ≤ 705 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨353, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227898_c7 : ∀ n : ℕ, 706 ≤ n → n ≤ 805 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨263, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227898_c8 : ∀ n : ℕ, 806 ≤ n → n ≤ 905 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨311, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨53, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227898_c9 : ∀ n : ℕ, 906 ≤ n → n ≤ 906 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧ (p + 6).Prime ∧ (n + (n - p) ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a227898_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 105
  · exact sola227898_c0 n (by omega) hb0
  · have hb0 : 105 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 205
    · exact sola227898_c1 n (by omega) hb1
    · have hb1 : 205 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 305
      · exact sola227898_c2 n (by omega) hb2
      · have hb2 : 305 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 405
        · exact sola227898_c3 n (by omega) hb3
        · have hb3 : 405 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 505
          · exact sola227898_c4 n (by omega) hb4
          · have hb4 : 505 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 605
            · exact sola227898_c5 n (by omega) hb5
            · have hb5 : 605 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 705
              · exact sola227898_c6 n (by omega) hb6
              · have hb6 : 705 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 805
                · exact sola227898_c7 n (by omega) hb7
                · have hb7 : 805 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 905
                  · exact sola227898_c8 n (by omega) hb8
                  · have hb8 : 905 < n := not_le.mp hb8
                    exact sola227898_c9 n (by omega) hle
