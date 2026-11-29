import OMAReductions.R_oeis_a230351_R1

/-! Finite verification for oeis-a230351.R1 (range 4..750). -/

set_option maxHeartbeats 2000000 in
private lemma sola230351_c0 : ∀ n : ℕ, 4 ≤ n → n ≤ 103 →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 3, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 4, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 8, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 8, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 15, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 15, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 18, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 18, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 15, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 21, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 22, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 22, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 25, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 25, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 22, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 28, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 28, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 25, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 22, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 21, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 28, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 34, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 34, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 36, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 38, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 39, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 39, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 42, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 43, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 43, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 45, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 46, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 46, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 43, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 49, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 50, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 50, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 52, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 52, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 49, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 50, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 56, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 56, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 49, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 59, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 56, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 62, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 63, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 64, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 64, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 25, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 62, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 63, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 69, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 69, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 62, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 63, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 64, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 76, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 76, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 64, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 80, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 81, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 81, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 42, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 85, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 85, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 87, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 80, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 85, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 91, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 92, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 92, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 85, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 92, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 98, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 98, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 92, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230351_c1 : ∀ n : ℕ, 104 ≤ n → n ≤ 203 →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 102, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 102, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 64, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 102, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 108, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 109, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 109, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 102, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 112, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 115, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 115, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 112, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 118, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 118, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 115, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 112, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 118, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 115, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 126, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 127, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 127, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 118, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 126, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 132, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 132, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 134, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 134, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 127, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 134, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 140, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 141, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 141, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 140, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 141, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 132, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 140, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 141, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 140, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 153, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 154, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 157, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 158, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 158, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 160, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 160, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 157, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 158, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 164, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 165, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 165, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 158, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 157, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 164, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 165, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 171, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 172, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 172, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 165, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 164, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 171, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 172, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 178, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 181, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 181, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 183, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 183, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 186, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 186, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 188, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 188, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 186, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 192, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 192, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 186, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 196, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 199, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 200, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 200, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230351_c2 : ∀ n : ℕ, 204 ≤ n → n ≤ 303 →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 192, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 204, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 204, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 206, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 206, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 199, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 204, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 199, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 211, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 211, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 204, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 214, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 214, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 211, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 206, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 214, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 220, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 220, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 211, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 214, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 220, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 211, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 188, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 228, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 228, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 231, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 232, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 232, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 127, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 220, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 231, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 237, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 238, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 238, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 231, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 232, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 242, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 242, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 245, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 245, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 242, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 248, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 249, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 249, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 251, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 251, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 248, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 249, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 214, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 256, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 256, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 249, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 259, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 259, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 256, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 251, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 263, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 263, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 265, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 266, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 266, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 263, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 228, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 270, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 270, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 263, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 273, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 274, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 274, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 265, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 277, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 277, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 274, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 280, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 280, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 277, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 274, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 273, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 280, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 277, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 248, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 288, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 288, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 251, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 291, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 291, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 293, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 294, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 295, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 295, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 297, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 297, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 294, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 300, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 301, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230351_c3 : ∀ n : ℕ, 304 ≤ n → n ≤ 403 →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 301, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 294, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 304, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 305, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 305, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 266, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 297, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 304, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 305, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 311, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 312, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 312, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 305, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 304, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 311, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 312, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 277, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 304, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 311, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 321, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 322, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 323, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 323, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 214, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 321, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 322, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 323, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 329, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 329, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 322, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 332, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 332, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 329, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 335, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 335, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 332, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 329, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 339, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 339, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 332, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 301, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 332, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 339, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 304, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 346, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 346, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 339, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 242, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 339, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 346, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 311, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 353, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 353, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 346, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 249, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 346, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 353, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 288, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 321, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 346, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 353, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 363, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 364, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 365, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 365, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 367, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 367, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 364, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 365, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 332, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 372, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 372, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 374, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 375, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 375, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 372, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 378, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 379, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 379, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 372, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 367, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 378, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 384, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 384, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 386, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 386, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 379, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 384, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 379, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 391, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 391, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 384, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 379, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 386, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 391, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 386, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 291, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 384, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 391, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 386, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230351_c4 : ∀ n : ℕ, 404 ≤ n → n ≤ 503 →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 402, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 402, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 365, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 364, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 406, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 406, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 367, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 409, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 410, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 410, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 305, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 402, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 414, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 414, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 416, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 416, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 409, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 419, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 419, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 416, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 365, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 414, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 419, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 416, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 426, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 427, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 427, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 414, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 419, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 426, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 427, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 433, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 433, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 435, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 435, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 437, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 437, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 332, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 440, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 441, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 442, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 442, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 444, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 444, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 441, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 447, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 448, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 448, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 441, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 442, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 452, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 452, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 329, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 455, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 455, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 452, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 458, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 459, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 459, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 452, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 447, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 458, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 459, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 465, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 466, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 466, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 468, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 468, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 470, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 470, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 472, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 472, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 465, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 475, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 475, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 472, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 437, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 470, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 475, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 472, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 482, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 482, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 475, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 470, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 486, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 487, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 487, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 489, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 489, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 486, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 487, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 482, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 489, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 486, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 487, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 486, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 498, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 498, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 489, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 501, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230351_c5 : ∀ n : ℕ, 504 ≤ n → n ≤ 603 →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 501, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 498, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 489, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 505, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 505, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 498, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 508, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 508, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 505, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 472, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 512, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 512, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 514, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 514, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 505, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 517, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 517, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 519, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 519, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 512, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 517, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 514, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 519, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 514, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 526, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 526, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 528, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 528, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 519, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 526, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 532, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 533, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 533, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 535, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 535, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 532, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 533, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 539, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 539, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 532, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 542, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 542, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 539, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 410, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 546, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 546, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 539, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 549, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 549, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 546, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 552, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 552, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 549, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 546, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 556, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 556, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 549, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 559, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 559, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 556, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 505, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 563, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 563, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 556, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 459, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 567, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 567, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 528, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 570, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 571, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 571, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 573, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 573, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 570, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 571, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 577, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 577, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 570, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 580, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 580, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 582, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 582, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 573, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 580, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 577, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 582, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 577, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 580, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 549, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 582, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 577, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 582, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 487, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 595, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 595, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 582, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 559, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 542, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 595, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 466, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230351_c6 : ∀ n : ℕ, 604 ≤ n → n ≤ 703 →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 602, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 602, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 595, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 498, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 606, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 606, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 608, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 608, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 610, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 610, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 573, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 608, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 573, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 610, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 577, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 617, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 617, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 619, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 620, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 620, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 622, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 623, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 623, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 620, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 617, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 622, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 623, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 620, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 619, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 622, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 623, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 622, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 634, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 634, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 636, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 636, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 623, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 634, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 533, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 636, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 571, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 634, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 573, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 636, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 539, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 636, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 577, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 634, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 650, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 651, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 652, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 652, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 654, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 654, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 651, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 652, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 619, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 659, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 659, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 652, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 651, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 654, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 659, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 654, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 651, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 652, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 659, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 654, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 659, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 671, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 671, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 634, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 659, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 675, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 675, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 636, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 571, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 679, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 679, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 610, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 671, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 528, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 679, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 508, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 675, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 580, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 679, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 689, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 690, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 690, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 651, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 693, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 693, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 690, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 696, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 696, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 693, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 690, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 689, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 701, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230351_c7 : ∀ n : ℕ, 704 ≤ n → n ≤ 750 →
    ∃ p q : ℕ, 0 < q ∧ p + q = n ∧ p.Prime ∧ (2 * p ^ 2 - 1).Prime ∧
      (2 * q ^ 2 - 1).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 701, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 703, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 703, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 696, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 706, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 706, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 708, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 708, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 710, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 710, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 703, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 713, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 713, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 715, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 715, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 708, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 718, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 718, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 720, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 721, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 721, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 718, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 715, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 720, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 721, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 718, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 713, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 729, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 729, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 731, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 731, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 718, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 729, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 735, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 736, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 736, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 729, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 739, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 739, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 736, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 742, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 743, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 743, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 736, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 735, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 742, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 743, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a230351_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 103
  · exact sola230351_c0 n (by omega) hb0
  · have hb0 : 103 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 203
    · exact sola230351_c1 n (by omega) hb1
    · have hb1 : 203 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 303
      · exact sola230351_c2 n (by omega) hb2
      · have hb2 : 303 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 403
        · exact sola230351_c3 n (by omega) hb3
        · have hb3 : 403 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 503
          · exact sola230351_c4 n (by omega) hb4
          · have hb4 : 503 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 603
            · exact sola230351_c5 n (by omega) hb5
            · have hb5 : 603 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 703
              · exact sola230351_c6 n (by omega) hb6
              · have hb6 : 703 < n := not_le.mp hb6
                exact sola230351_c7 n (by omega) hle
