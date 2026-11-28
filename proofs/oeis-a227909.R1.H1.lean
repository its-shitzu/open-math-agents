import OMAReductions.R_oeis_a227909_R1

/-! Finite verification for oeis-a227909.R1 (range 2..1001). -/

set_option maxHeartbeats 2000000 in
private lemma sola227909_c0 : ∀ n : ℕ, 2 ≤ n → n ≤ 101 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime ((p - 1) * (q + 1) - 1)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨2, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 41, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 41, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 41, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 47, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 53, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 47, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 59, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 59, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 59, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 67, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 61, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 53, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 71, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 73, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 71, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 73, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 83, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 71, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 83, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 89, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 89, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 79, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 79, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 59, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 83, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 97, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 89, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 89, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 79, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 107, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 113, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 47, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 113, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 101, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 113, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 113, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 89, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 131, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 107, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 127, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 131, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 137, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 139, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 131, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 139, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 149, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 151, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 151, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 149, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 157, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 157, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 149, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 157, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 163, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 149, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 151, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 173, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 137, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 113, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 179, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 179, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 181, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 181, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 89, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 163, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 191, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 179, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 191, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 173, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227909_c1 : ∀ n : ℕ, 102 ≤ n → n ≤ 201 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime ((p - 1) * (q + 1) - 1)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 197, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 139, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 197, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 199, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 199, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 197, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 173, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 181, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 149, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 211, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 167, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 211, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 227, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 233, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 197, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 223, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 239, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 233, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 241, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 241, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 239, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 239, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 251, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 233, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 251, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 257, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 251, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 257, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 263, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 257, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 271, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 181, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 269, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 271, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 281, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 263, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 241, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 281, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 277, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 293, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 269, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 233, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 241, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 293, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 293, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 271, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 293, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 307, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 307, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 227, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 311, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 283, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 311, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 317, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 313, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 257, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 313, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 313, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 317, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 331, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 307, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 293, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 331, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 337, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 293, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 317, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 283, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 311, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 349, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 349, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 257, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 349, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 359, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 359, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 347, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 349, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 263, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 367, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 367, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 347, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 331, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 373, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 359, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 373, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 307, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 359, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 359, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 349, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 389, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 389, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 331, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 383, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 389, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227909_c2 : ∀ n : ℕ, 202 ≤ n → n ≤ 301 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime ((p - 1) * (q + 1) - 1)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨67, 337, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 401, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 401, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 379, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 401, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 397, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 409, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 359, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 409, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 419, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 383, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 383, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 421, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 293, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 421, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 431, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 419, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 431, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 373, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 419, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 439, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 443, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 431, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 443, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 439, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 401, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 449, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 439, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 443, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 457, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 397, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 461, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 431, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 139, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 467, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 463, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 457, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 467, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 449, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 271, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 467, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 479, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 421, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 479, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 487, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 491, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 467, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 461, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 463, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 491, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 467, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 503, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 509, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 509, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 503, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 509, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 491, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 397, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 521, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 379, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 449, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 521, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 523, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 389, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 509, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 523, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 521, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 523, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 541, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 509, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 541, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 283, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 509, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 547, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 463, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 521, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 557, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 479, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 523, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 563, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 571, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 439, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 443, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 577, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 577, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 359, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 577, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 523, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 587, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 587, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 593, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 587, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 569, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 571, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227909_c3 : ∀ n : ℕ, 302 ≤ n → n ≤ 401 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime ((p - 1) * (q + 1) - 1)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, 599, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 593, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 541, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 563, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 593, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 577, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 563, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 607, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 463, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 593, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 461, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 619, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 521, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 619, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 601, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 617, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 599, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 619, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 503, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 613, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 641, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 557, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 641, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 643, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 647, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 641, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 653, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 641, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 653, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 659, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 593, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 661, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 631, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 659, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 661, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 643, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 659, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 571, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 619, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 677, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 661, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 683, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 677, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 619, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 541, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 677, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 691, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 661, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 659, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 661, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 673, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 599, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 701, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 613, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 701, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 701, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 709, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 491, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 683, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 719, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 719, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 653, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 661, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 659, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 709, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 691, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 719, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 719, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 673, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 683, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 701, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 743, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 677, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 743, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 709, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 647, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 739, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 727, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 743, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 733, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 761, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 719, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 739, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 733, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 701, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 769, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 719, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 773, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 769, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 761, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 743, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 769, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 683, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 773, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 751, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 773, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 787, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 769, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 797, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227909_c4 : ∀ n : ℕ, 402 ≤ n → n ≤ 501 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime ((p - 1) * (q + 1) - 1)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 797, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 727, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 761, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 743, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 809, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 761, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 787, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 811, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 773, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 809, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 811, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 809, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 821, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 821, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 829, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 821, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 839, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 839, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 829, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 659, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 839, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 757, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 773, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 769, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 773, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 857, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 853, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 827, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 859, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 769, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 821, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 859, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 811, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 839, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 877, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 757, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 881, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 877, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 883, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 881, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 883, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 883, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 857, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 883, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 887, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 883, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 877, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 773, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 907, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 911, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 863, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 911, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 859, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 881, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 877, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 919, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 911, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 919, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 829, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 929, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 907, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 907, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 773, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 929, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 907, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 941, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 941, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 769, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 941, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 911, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 953, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 947, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 859, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 919, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 953, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 953, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 769, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 953, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 967, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 743, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 967, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 853, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 977, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 977, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 919, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 971, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 983, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 919, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 983, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 991, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 787, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 929, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 941, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227909_c5 : ∀ n : ℕ, 502 ≤ n → n ≤ 601 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime ((p - 1) * (q + 1) - 1)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 997, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 983, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 977, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 829, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 983, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 971, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1013, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 977, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1009, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1019, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1019, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 997, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1021, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1013, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1019, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1031, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1031, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1009, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1033, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 761, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1039, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 967, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1019, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1039, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1049, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1013, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1049, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1051, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1049, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1021, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1033, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1019, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1051, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1033, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1049, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1063, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1033, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1049, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1033, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 1009, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1013, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1049, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1069, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1049, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1069, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1033, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1049, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1091, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1093, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1097, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1093, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1103, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1097, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1009, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1069, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1091, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1051, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1019, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1093, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1063, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 1013, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1093, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1129, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1129, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1129, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1123, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1103, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1087, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1069, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1049, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1129, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1087, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1151, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1009, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1151, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1123, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1123, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 1061, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1163, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1153, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1151, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1163, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1117, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1171, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 787, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 1103, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1129, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1153, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1187, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1187, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 1087, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1181, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1163, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1171, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227909_c6 : ∀ n : ℕ, 602 ≤ n → n ≤ 701 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime ((p - 1) * (q + 1) - 1)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨11, 1193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1201, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 1103, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1201, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1201, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1213, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1217, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1217, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1223, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1181, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1213, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1201, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1223, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1237, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1231, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1223, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1237, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 1123, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1249, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1249, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 1063, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1259, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1259, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1237, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1231, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1123, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1223, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1259, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 1069, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1223, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1279, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 1213, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1259, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1283, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1289, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 1187, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1291, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1279, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1289, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1291, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1237, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1289, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1297, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1303, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1307, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1217, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1303, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1259, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1289, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1279, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1319, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1319, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1291, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1289, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1321, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1303, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 1229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1307, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 1033, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1289, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1327, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1303, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1277, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1279, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1321, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1307, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1303, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1327, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 1229, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1321, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1327, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1319, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1361, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 1093, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1367, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1321, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 1303, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1367, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1373, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1321, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1283, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1381, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1381, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1319, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 1213, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 1291, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1367, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1381, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1303, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1301, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227909_c7 : ∀ n : ℕ, 702 ≤ n → n ≤ 801 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime ((p - 1) * (q + 1) - 1)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨23, 1381, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1327, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 1319, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1399, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1409, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1409, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1319, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 1291, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 863, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1321, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1381, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 1259, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1399, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1423, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1427, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 1321, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 1279, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 1091, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1423, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1439, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1373, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1433, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 1321, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1433, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1447, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1451, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1451, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1447, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1429, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1451, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1459, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1429, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1427, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 1259, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1459, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1427, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1447, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1471, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1433, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1459, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1481, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1481, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1459, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1423, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 1259, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1481, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1483, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1487, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1493, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1493, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1429, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1439, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1493, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1511, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1511, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1489, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1489, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1511, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1489, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1493, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 991, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1487, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1523, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1471, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1531, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 1471, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1493, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 1399, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1489, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1549, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1459, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 1451, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1553, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1559, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1511, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1549, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1471, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1499, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1567, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1423, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1571, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1571, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1549, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1559, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1567, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1583, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 1439, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1543, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1579, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1571, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1553, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1579, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1583, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1579, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227909_c8 : ∀ n : ℕ, 802 ≤ n → n ≤ 901 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime ((p - 1) * (q + 1) - 1)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 1601, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1583, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1571, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 1453, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1583, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1553, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1549, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 1361, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1579, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1609, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1613, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1619, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1609, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1559, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1609, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1627, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1619, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1621, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1609, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1637, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 1531, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1627, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1607, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1609, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1609, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1583, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1637, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1621, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 1193, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1621, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1597, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1637, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1637, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 1543, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1619, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1669, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1597, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1637, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1669, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 1579, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1667, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1663, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1669, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 1559, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1669, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1663, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1667, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1619, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1693, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1697, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1637, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1693, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1697, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1693, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1699, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 1607, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1709, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1567, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1709, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1693, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1663, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1697, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1721, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1723, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1709, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1723, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1733, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1721, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1723, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1699, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 1613, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1741, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1669, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1733, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1747, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1747, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 1559, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1721, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1699, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1721, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1759, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1759, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1667, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1759, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1741, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 1667, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1709, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1627, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1709, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1723, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1777, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 1697, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1759, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1723, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1787, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1789, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1789, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 1619, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1753, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1723, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola227909_c9 : ∀ n : ℕ, 902 ≤ n → n ≤ 1001 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime ((p - 1) * (q + 1) - 1)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨17, 1787, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1801, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1747, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 1613, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 1663, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1811, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1811, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1789, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1789, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1811, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1783, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1789, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 1601, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 1693, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1801, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1811, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1789, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1801, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 1409, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1801, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1831, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 1723, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 1823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1847, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1777, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 1721, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1789, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1831, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1847, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 1823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1861, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1823, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1721, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1861, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1871, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1867, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1873, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1871, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 1613, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1879, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1787, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1873, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1889, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1889, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1873, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1867, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1889, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1889, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1901, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1901, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1901, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 1699, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1889, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1907, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1879, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1907, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1913, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 1759, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1913, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1867, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1861, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 1733, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1901, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1931, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1931, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1871, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1879, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1931, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1907, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1867, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1931, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1913, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1801, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1907, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1949, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1879, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1889, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1949, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1867, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1913, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1951, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1933, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1949, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1951, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 1973, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 1907, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1913, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 1753, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1979, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1973, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1951, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1973, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1987, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1987, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1973, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 1871, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1933, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1949, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a227909_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 101
  · exact sola227909_c0 n (by omega) hb0
  · have hb0 : 101 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 201
    · exact sola227909_c1 n (by omega) hb1
    · have hb1 : 201 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 301
      · exact sola227909_c2 n (by omega) hb2
      · have hb2 : 301 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 401
        · exact sola227909_c3 n (by omega) hb3
        · have hb3 : 401 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 501
          · exact sola227909_c4 n (by omega) hb4
          · have hb4 : 501 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 601
            · exact sola227909_c5 n (by omega) hb5
            · have hb5 : 601 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 701
              · exact sola227909_c6 n (by omega) hb6
              · have hb6 : 701 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 801
                · exact sola227909_c7 n (by omega) hb7
                · have hb7 : 801 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 901
                  · exact sola227909_c8 n (by omega) hb8
                  · have hb8 : 901 < n := not_le.mp hb8
                    exact sola227909_c9 n (by omega) hle
