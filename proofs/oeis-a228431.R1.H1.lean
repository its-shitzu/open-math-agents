import OMAReductions.R_oeis_a228431_R1

/-! Finite verification for oeis-a228431.R1 (range 2..764). -/

set_option maxHeartbeats 2000000 in
private lemma sola228431_c0 : ∀ n : ℕ, 2 ≤ n → n ≤ 101 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      (x * (x + 1) / 2 + y * (2 * y - 1)).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 4, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 6, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 4, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 7, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 10, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 10, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 12, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 4, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 14, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 13, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 1, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 16, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 18, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 13, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 17, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 19, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 22, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 14, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 24, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 7, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 26, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 25, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 16, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 28, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 22, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 10, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 32, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 27, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 34, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 36, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 7, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 38, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 40, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 30, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 41, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 40, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 48, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 50, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 49, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 40, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 32, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 54, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 46, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 56, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 51, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨28, 31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 58, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 57, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 40, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 47, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 58, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 49, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 56, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 66, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 49, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 68, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 52, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 58, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 70, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 69, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, 31, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 62, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 58, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 64, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 71, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 66, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 73, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 80, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 79, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 82, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 73, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 84, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 55, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 82, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 70, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 88, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 83, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 90, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 82, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 85, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 91, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 94, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 94, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 81, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨58, 40, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 86, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 94, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 97, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola228431_c1 : ∀ n : ℕ, 102 ≤ n → n ≤ 201 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      (x * (x + 1) / 2 + y * (2 * y - 1)).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨22, 80, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 102, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 97, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 104, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 103, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 106, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 106, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 96, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 103, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 110, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 94, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 112, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 112, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 103, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 97, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 109, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 100, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 94, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 118, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 117, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 112, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 115, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 121, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 109, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 124, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 126, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 106, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 124, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 124, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 127, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 125, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 120, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 127, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, 118, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 133, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 136, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 119, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 138, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 118, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 136, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 136, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨49, 94, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 142, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 141, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 127, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 146, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 145, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 148, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 139, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 150, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 142, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 149, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 123, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 154, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 149, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 145, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 139, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 154, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 142, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 136, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 160, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 147, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 157, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 164, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 163, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 151, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 166, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨21, 148, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 163, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 167, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 157, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 172, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 167, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 171, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 166, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 172, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 159, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨40, 139, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 166, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 180, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 172, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 182, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 178, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 169, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 184, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 175, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 169, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 188, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 172, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 187, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 181, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 189, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 187, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 194, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 193, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 184, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨46, 152, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 187, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 178, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 200, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola228431_c2 : ∀ n : ℕ, 202 ≤ n → n ≤ 301 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      (x * (x + 1) / 2 + y * (2 * y - 1)).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 195, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 190, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 202, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 201, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 199, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 202, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 201, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 193, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 208, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 210, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 205, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 197, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 208, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 199, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 214, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 216, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 199, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 214, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 217, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 220, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 211, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 222, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 214, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 224, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 223, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨40, 187, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 226, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 216, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 211, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 227, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 229, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 220, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 227, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 234, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 229, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 212, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 235, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 238, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 226, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 237, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨58, 184, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 239, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 237, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 241, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 244, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 231, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨46, 202, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 248, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 243, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 226, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 250, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 252, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨58, 196, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨28, 227, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 250, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 256, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 239, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 246, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, 217, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨20, 241, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨30, 232, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨64, 199, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 262, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 253, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 235, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 251, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 265, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨52, 217, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 251, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 270, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 250, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 265, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 271, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 262, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 269, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 276, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 271, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 278, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 274, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 280, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 271, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 279, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 262, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 272, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 268, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 286, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 286, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 288, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 271, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 290, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 286, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, 256, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 292, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 286, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 289, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 272, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 280, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 283, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 286, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, 264, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola228431_c3 : ∀ n : ℕ, 302 ≤ n → n ≤ 401 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      (x * (x + 1) / 2 + y * (2 * y - 1)).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 295, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 302, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 301, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 292, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 299, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨28, 279, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨34, 274, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 308, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 307, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 295, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, 269, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 312, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, 271, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 314, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 310, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨28, 289, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 316, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 303, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 289, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 320, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 319, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 319, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 317, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨24, 301, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, 283, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 326, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 309, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 316, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 316, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 318, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 301, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 325, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 331, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 334, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 326, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 336, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 331, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 334, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 334, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 340, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 340, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 334, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨55, 289, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 344, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 343, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 346, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 334, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 348, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨58, 292, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 335, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 349, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 349, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 332, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 354, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 337, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 341, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 355, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 358, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 358, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 352, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨58, 304, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 347, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨30, 334, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 352, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 364, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 351, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨58, 310, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 364, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 351, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 355, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 370, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨24, 349, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 367, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 359, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 373, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 376, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 356, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 367, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨94, 286, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 376, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 367, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 370, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 377, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 384, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 367, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 386, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 385, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨61, 328, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 376, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 379, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 382, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨28, 365, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 391, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨52, 343, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 394, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 372, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 379, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 391, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 397, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 400, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola228431_c4 : ∀ n : ℕ, 402 ≤ n → n ≤ 501 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      (x * (x + 1) / 2 + y * (2 * y - 1)).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 395, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 402, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨58, 346, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨32, 373, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 384, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 406, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 406, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 393, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 388, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 406, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 405, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 400, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 404, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 414, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 406, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 412, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨27, 391, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨61, 358, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 398, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 420, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 391, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 407, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 418, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 424, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 419, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 414, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 406, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 428, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 412, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 427, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 425, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 432, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨67, 367, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 427, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 426, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, 400, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, 395, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 423, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 421, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 428, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 436, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 439, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 442, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 429, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 436, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 439, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 445, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 433, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 448, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 447, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨46, 406, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 449, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 436, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 454, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 445, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 444, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 439, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 434, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 454, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 457, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 452, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 462, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 454, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, 448, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 460, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 466, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 454, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 456, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 463, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 466, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 469, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 472, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 467, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 474, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 454, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, 460, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 460, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 463, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 469, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 472, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 475, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 475, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 477, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 484, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 476, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 486, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 457, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 464, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 487, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 487, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 485, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨24, 469, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨55, 439, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 491, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 481, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 496, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 496, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 498, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 469, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 497, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola228431_c5 : ∀ n : ℕ, 502 ≤ n → n ≤ 601 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      (x * (x + 1) / 2 + y * (2 * y - 1)).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 499, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 487, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 493, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 501, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 496, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 491, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 490, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 508, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 491, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 510, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 505, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 512, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 496, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨64, 451, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 514, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 516, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 496, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 511, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 501, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 505, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 520, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 511, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨46, 478, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 524, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 520, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨40, 487, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 514, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 528, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 508, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 526, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 526, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 532, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 532, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 531, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 514, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 524, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 531, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 526, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 538, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 537, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 532, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 539, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 538, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, 508, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨38, 508, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 546, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 541, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 524, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨54, 496, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 538, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨70, 482, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 552, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 547, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 554, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 553, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 556, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 556, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 543, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 538, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 556, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 544, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 547, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 553, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 556, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 544, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, 550, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 561, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 544, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 559, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 562, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 562, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 572, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 571, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 574, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 569, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨45, 532, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 559, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨32, 547, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 573, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 556, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 580, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 579, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 574, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 581, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 579, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 571, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 586, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 577, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 583, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 587, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 574, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 580, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 592, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 594, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, 553, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 581, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 591, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 574, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 593, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 576, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola228431_c6 : ∀ n : ℕ, 602 ≤ n → n ≤ 701 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      (x * (x + 1) / 2 + y * (2 * y - 1)).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨10, 592, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 590, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 589, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, 568, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 587, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 606, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨79, 529, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 608, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 588, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 610, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨23, 589, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 609, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 583, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 611, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 606, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨28, 589, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 616, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 607, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 601, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 613, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 615, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 622, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 602, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 616, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 595, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 611, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 625, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 613, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨58, 572, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 627, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨55, 577, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 617, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 619, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, 598, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 622, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 612, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 619, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 631, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 637, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 640, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 635, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 634, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 634, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 644, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 640, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 631, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 637, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 648, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 643, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 650, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 646, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 637, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨35, 619, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 651, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, 613, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 652, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨31, 627, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 643, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 641, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 657, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 640, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 659, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 657, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 649, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 656, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 654, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 661, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 664, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 652, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 646, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 670, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 664, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 667, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 659, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 654, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 664, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 676, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 666, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 673, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 677, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 679, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 667, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 662, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 681, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 676, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 682, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 682, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨73, 616, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 688, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 675, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨58, 634, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 692, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 691, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨52, 643, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 682, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 696, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨46, 652, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 691, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 697, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 688, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola228431_c7 : ∀ n : ℕ, 702 ≤ n → n ≤ 764 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
      (x * (x + 1) / 2 + y * (2 * y - 1)).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨10, 692, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 699, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨43, 661, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 704, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 691, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 706, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 706, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 708, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 691, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 698, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 709, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨64, 649, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 692, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 714, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 697, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 692, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 712, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 706, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 713, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 717, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 700, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨37, 686, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 717, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 712, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 707, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 711, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨34, 694, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, 712, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 724, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨40, 691, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 730, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 721, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 712, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 719, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 730, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 712, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 736, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨40, 699, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 718, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 740, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 739, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 742, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 733, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨21, 724, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 727, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 734, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 729, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 748, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 736, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 750, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 742, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 752, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 747, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 739, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 746, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 744, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨46, 712, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨53, 706, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 754, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨28, 733, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨26, 736, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 759, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 757, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a228431_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 101
  · exact sola228431_c0 n (by omega) hb0
  · have hb0 : 101 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 201
    · exact sola228431_c1 n (by omega) hb1
    · have hb1 : 201 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 301
      · exact sola228431_c2 n (by omega) hb2
      · have hb2 : 301 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 401
        · exact sola228431_c3 n (by omega) hb3
        · have hb3 : 401 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 501
          · exact sola228431_c4 n (by omega) hb4
          · have hb4 : 501 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 601
            · exact sola228431_c5 n (by omega) hb5
            · have hb5 : 601 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 701
              · exact sola228431_c6 n (by omega) hb6
              · have hb6 : 701 < n := not_le.mp hb6
                exact sola228431_c7 n (by omega) hle
