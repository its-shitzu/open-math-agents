import OMAReductions.R_oeis_a220554_R1

/-! Finite verification for oeis-a220554.R1 (range 2..638). -/

set_option maxHeartbeats 2000000 in
private lemma sola220554_c0 : ∀ n : ℕ, 2 ≤ n → n ≤ 101 →
    ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧
      ((p - 1) ^ 2 + q ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 2, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 4, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 6, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 10, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 9, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 14, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 16, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 20, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 24, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 26, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 27, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 21, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 29, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 33, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 36, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 40, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 15, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 45, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 49, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 54, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 56, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 57, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 33, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 43, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 66, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 67, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 61, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 33, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 74, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 75, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 79, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 84, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 85, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 87, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 90, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 89, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 94, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 95, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 97, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 99, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 103, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 67, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 99, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 110, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 109, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 93, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 116, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 117, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 120, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 124, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 126, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 130, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 129, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 134, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 135, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 113, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 133, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 93, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 146, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 147, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 150, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 151, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 156, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 160, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 153, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 163, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 157, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 167, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 170, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 163, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 153, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 176, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 177, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 180, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 184, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 147, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 179, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 103, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 183, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 193, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 187, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 159, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 173, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola220554_c1 : ∀ n : ℕ, 102 ≤ n → n ≤ 201 →
    ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧
      ((p - 1) ^ 2 + q ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨131, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 204, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 206, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 207, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 210, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 211, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 215, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 217, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 211, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 219, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 224, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 217, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 189, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 230, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 229, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 233, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 236, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 229, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 240, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 155, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 243, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 245, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 245, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 250, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 249, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 253, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 256, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 207, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 260, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 253, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 264, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 265, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 267, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 270, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 233, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 223, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 275, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 277, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 280, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 255, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 284, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 277, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 287, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 251, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 289, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 293, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 287, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 295, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 300, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 299, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 303, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 306, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 307, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 271, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 303, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 314, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 307, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 317, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 311, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 283, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 297, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 326, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 289, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 321, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 305, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 313, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 315, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 335, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 340, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 333, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 317, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 325, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 347, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 350, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 265, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 351, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 275, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 357, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 183, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 323, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 361, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 357, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 365, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 283, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 369, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 373, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 375, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 369, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 341, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 253, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 384, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 386, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 367, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 261, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 389, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 391, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 396, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 395, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 400, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola220554_c2 : ∀ n : ℕ, 202 ≤ n → n ≤ 301 →
    ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧
      ((p - 1) ^ 2 + q ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨239, 165, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 403, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 406, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 407, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 371, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 373, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 411, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 407, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 409, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 420, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 413, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 423, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 425, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 427, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 430, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 429, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 413, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 436, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 249, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 440, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 439, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 444, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 407, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 447, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 441, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 425, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 453, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 455, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 455, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 433, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 285, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 464, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 466, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 447, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 470, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 469, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 474, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 475, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 477, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 471, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 473, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 483, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 477, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 487, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 490, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 489, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 467, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 496, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 477, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 473, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 499, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 503, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 467, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 507, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 471, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 503, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 493, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 387, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 515, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 481, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 519, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 503, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 517, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 525, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 491, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 529, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 533, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 536, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 529, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 513, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 515, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 544, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 495, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 547, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 463, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 543, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 551, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 556, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 555, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 431, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 523, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 543, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 545, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 559, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 570, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 545, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 573, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 576, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 577, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 571, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 573, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 584, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 577, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 585, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 581, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 565, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 594, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 485, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 595, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 591, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola220554_c3 : ∀ n : ℕ, 302 ≤ n → n ≤ 401 →
    ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧
      ((p - 1) ^ 2 + q ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨11, 593, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 601, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 605, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 607, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 523, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 609, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 613, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 615, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 615, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 581, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 493, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 623, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 587, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 619, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 621, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 629, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 634, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 636, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 635, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 631, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 639, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 644, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 646, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 609, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 473, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 613, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 654, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 647, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 637, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 633, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 659, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 663, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 665, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 667, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 631, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 543, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 674, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 655, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 677, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 680, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 673, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 657, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 686, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 685, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 690, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 689, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 691, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 696, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 659, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 700, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 699, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 704, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 697, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 707, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 701, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 625, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 714, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 716, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 717, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 633, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 719, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 703, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 705, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 725, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 691, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 729, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 683, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 727, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 699, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 740, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 739, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 743, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 745, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 745, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 750, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 623, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 753, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 755, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 755, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 760, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 585, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 764, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 727, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 767, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 743, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 769, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 771, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 767, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 775, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 780, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 779, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 784, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 785, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 787, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 703, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 783, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 791, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 795, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 795, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 671, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola220554_c4 : ∀ n : ℕ, 402 ≤ n → n ≤ 501 →
    ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧
      ((p - 1) ^ 2 + q ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨41, 763, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 783, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 805, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 805, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 801, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 803, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 813, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 816, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 647, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 781, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 819, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 823, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 826, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 827, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 701, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 703, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 807, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 797, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 837, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 831, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 833, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 823, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 845, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 847, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 673, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 825, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 853, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 817, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 855, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 860, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 859, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 864, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 857, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 859, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 831, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 845, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 703, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 855, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 857, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 871, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 879, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 883, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 847, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 807, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 890, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 763, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 843, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 875, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 897, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 891, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 899, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 903, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 906, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 797, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 910, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 885, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 893, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 865, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 909, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 920, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 913, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 813, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 917, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 925, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 930, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 575, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 931, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 936, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 899, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 901, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 933, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 941, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 946, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 945, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 950, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 943, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 953, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 917, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 949, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 960, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 923, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 963, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 966, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 967, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 883, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 933, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 973, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 967, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 969, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 953, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 955, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 983, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 986, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 979, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 981, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 983, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 993, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 987, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 997, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 961, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola220554_c5 : ∀ n : ℕ, 502 ≤ n → n ≤ 601 →
    ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧
      ((p - 1) ^ 2 + q ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, 999, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1004, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 835, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 987, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1010, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1009, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1011, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1007, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1015, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 843, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 995, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1003, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1005, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1027, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 901, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1005, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1031, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1036, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1035, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1001, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1003, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 867, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1037, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1045, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1023, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1025, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1054, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1055, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1057, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1060, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1053, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1013, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1066, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1065, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1070, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1069, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1073, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1075, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1039, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1080, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1055, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1083, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1065, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1087, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1051, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1065, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1094, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1096, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1077, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1091, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1063, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1083, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1106, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 1027, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1101, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1109, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1087, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1095, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1117, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 1033, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1119, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1124, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 955, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1107, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1103, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 943, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1115, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 1057, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1140, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1139, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1144, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1146, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1139, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1150, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1125, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1103, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1156, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1157, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1133, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1153, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1161, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1157, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 1087, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1131, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1169, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1174, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1176, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1177, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1141, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1143, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1184, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1137, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 1013, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1183, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 1023, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1195, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1197, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1191, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola220554_c6 : ∀ n : ℕ, 602 ≤ n → n ≤ 638 →
    ∃ p q : ℕ, 0 < q ∧ p + q = 2 * n ∧ p.Prime ∧ (2 * p + 1).Prime ∧
      ((p - 1) ^ 2 + q ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨29, 1175, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1203, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1185, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1169, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1210, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1187, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1177, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1209, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 983, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 1093, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 1053, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1217, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1207, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1221, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1223, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1231, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1235, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1237, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1231, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1239, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1244, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1246, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1247, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 1163, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 1165, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1251, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1255, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1257, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 1071, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 1175, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1263, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1245, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1265, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1261, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1269, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 1274, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a220554_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 101
  · exact sola220554_c0 n (by omega) hb0
  · have hb0 : 101 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 201
    · exact sola220554_c1 n (by omega) hb1
    · have hb1 : 201 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 301
      · exact sola220554_c2 n (by omega) hb2
      · have hb2 : 301 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 401
        · exact sola220554_c3 n (by omega) hb3
        · have hb3 : 401 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 501
          · exact sola220554_c4 n (by omega) hb4
          · have hb4 : 501 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 601
            · exact sola220554_c5 n (by omega) hb5
            · have hb5 : 601 < n := not_le.mp hb5
              exact sola220554_c6 n (by omega) hle
