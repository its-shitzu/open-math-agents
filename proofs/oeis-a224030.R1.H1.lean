import OMAReductions.R_oeis_a224030_R1

/-! Finite verification for oeis-a224030.R1 (range 5..217). -/

set_option maxHeartbeats 2000000 in
private lemma sola224030_c0 : ∀ n : ℕ, 5 ≤ n → n ≤ 104 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨39, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨49, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨35, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨35, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨55, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola224030_c1 : ∀ n : ℕ, 105 ≤ n → n ≤ 204 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨55, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨39, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨35, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨35, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨81, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨75, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨57, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨75, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨65, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨53, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨91, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨65, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨33, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨37, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨27, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨21, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨39, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨1, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola224030_c2 : ∀ n : ℕ, 205 ≤ n → n ≤ 217 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * n + k) ∧ Nat.Prime (2 * n ^ 3 + k ^ 3)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨11, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨49, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨45, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a224030_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 104
  · exact sola224030_c0 n (by omega) hb0
  · have hb0 : 104 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 204
    · exact sola224030_c1 n (by omega) hb1
    · have hb1 : 204 < n := not_le.mp hb1
      exact sola224030_c2 n (by omega) hle
