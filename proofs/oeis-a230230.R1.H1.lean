import OMAReductions.R_oeis_a230230_R1

/-! Finite verification for oeis-a230230.R1 (range 4..1003). -/

set_option maxHeartbeats 2000000 in
private lemma sola230230_c0 : ∀ n : ℕ, 4 ≤ n → n ≤ 103 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, 3, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 3, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 11, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 7, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 17, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 19, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 19, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 23, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 23, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 19, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 31, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 31, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 31, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 31, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 29, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 43, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 43, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 43, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 43, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 61, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 61, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 47, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 67, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 67, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 71, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 71, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 71, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 89, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 89, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 67, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 89, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 89, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 101, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 101, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 107, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 113, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 113, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 113, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 113, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 113, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 113, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 113, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 107, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 137, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 137, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 109, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 137, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 137, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 73, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 149, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 149, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 149, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 149, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 137, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 179, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 179, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 179, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 179, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 179, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 179, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 197, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 199, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 199, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230230_c1 : ∀ n : ℕ, 104 ≤ n → n ≤ 203 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨11, 197, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 199, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 199, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 197, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 211, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 211, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 197, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 211, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 211, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 179, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 211, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 211, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 227, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 227, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 199, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 233, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 233, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 211, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 239, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 241, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 241, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 239, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 241, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 241, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 239, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 241, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 241, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 239, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 241, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 199, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 227, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 239, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 241, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 233, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 271, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 271, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 239, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 271, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 271, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 271, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 227, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 233, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 271, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 271, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 281, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 337, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 337, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 239, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 337, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 337, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 347, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 347, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 337, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 353, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 353, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 359, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 359, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 337, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 359, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 359, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 337, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 359, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 359, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 347, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 353, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 337, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 359, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 397, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 397, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 401, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230230_c2 : ∀ n : ℕ, 204 ≤ n → n ≤ 303 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 401, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 397, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 401, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 409, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 409, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 401, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 409, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 409, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 401, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 409, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 409, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 347, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 409, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 397, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 431, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 431, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 409, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 431, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 431, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 431, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 401, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 457, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 457, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 359, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 463, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 463, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 431, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 463, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 463, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 431, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 463, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 463, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 457, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 283, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 239, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 479, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 523, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 487, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 463, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 563, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 491, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230230_c3 : ∀ n : ℕ, 304 ≤ n → n ≤ 403 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨31, 577, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 593, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 641, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 463, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 659, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 647, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 701, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 619, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 743, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230230_c4 : ∀ n : ℕ, 404 ≤ n → n ≤ 503 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨47, 761, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 661, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 673, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 691, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 709, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 787, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 617, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 757, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 809, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 887, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 907, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 883, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 919, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230230_c5 : ∀ n : ℕ, 504 ≤ n → n ≤ 603 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨11, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 929, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1009, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 997, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1019, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 947, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 821, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 1013, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1097, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1097, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 941, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1097, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1103, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 1069, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1187, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1187, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1187, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1187, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1187, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230230_c6 : ∀ n : ℕ, 604 ≤ n → n ≤ 703 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1187, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1187, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 1151, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 1163, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 1117, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 1087, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1279, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1279, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1229, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1279, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1279, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1289, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1289, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1279, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1289, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1289, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1289, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1307, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1307, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1307, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1307, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 1051, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1307, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1279, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1307, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1307, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1279, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1361, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1361, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1367, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1367, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1279, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1361, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 1033, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230230_c7 : ∀ n : ℕ, 704 ≤ n → n ≤ 803 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨41, 1367, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1319, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1381, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1279, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1429, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1429, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 1307, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1429, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1429, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1429, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1303, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1451, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1451, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1429, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1451, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1451, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1429, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1451, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1451, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 1279, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1451, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1451, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1429, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1451, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 1201, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 1153, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1429, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 1439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1471, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 1451, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1531, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1531, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1531, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1531, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1543, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1543, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1549, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1549, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1499, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1549, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1549, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 1373, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1549, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1549, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 1439, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1549, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1543, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1549, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1549, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1583, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1583, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1531, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1583, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1583, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1531, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1583, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1597, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1597, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230230_c8 : ∀ n : ℕ, 804 ≤ n → n ≤ 903 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 1601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1597, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1597, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1543, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1597, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1597, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1583, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1543, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1549, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1597, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 1543, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1597, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1597, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1597, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1663, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1663, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1667, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1667, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1663, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1667, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1667, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1663, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1667, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1667, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 1531, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1667, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 1583, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1663, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 1607, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1667, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1663, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1697, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1697, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1697, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1697, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1663, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1667, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1723, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1723, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 1601, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1723, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1723, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1723, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 1571, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1667, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1723, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1723, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1723, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1733, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1697, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 1697, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1801, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola230230_c9 : ∀ n : ℕ, 904 ≤ n → n ≤ 1003 →
    ∃ p q : ℕ, p + q = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (3 * p - 10) ∧ Nat.Prime (3 * q + 10)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 1801, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 1367, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1801, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1801, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1801, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 1663, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1801, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 1699, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1723, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1871, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1871, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1801, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 1823, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1871, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 1723, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 1811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 1811, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1801, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 1801, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 1741, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 1877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 1877, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 1879, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 1913, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 1831, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 1801, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 1949, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 1999, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 1999, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a230230_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 103
  · exact sola230230_c0 n (by omega) hb0
  · have hb0 : 103 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 203
    · exact sola230230_c1 n (by omega) hb1
    · have hb1 : 203 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 303
      · exact sola230230_c2 n (by omega) hb2
      · have hb2 : 303 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 403
        · exact sola230230_c3 n (by omega) hb3
        · have hb3 : 403 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 503
          · exact sola230230_c4 n (by omega) hb4
          · have hb4 : 503 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 603
            · exact sola230230_c5 n (by omega) hb5
            · have hb5 : 603 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 703
              · exact sola230230_c6 n (by omega) hb6
              · have hb6 : 703 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 803
                · exact sola230230_c7 n (by omega) hb7
                · have hb7 : 803 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 903
                  · exact sola230230_c8 n (by omega) hb8
                  · have hb8 : 903 < n := not_le.mp hb8
                    exact sola230230_c9 n (by omega) hle
