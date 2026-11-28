import OMAReductions.R_OeisA219023_conjecture_2_R1

/-! Finite verification for OeisA219023.conjecture_2.R1 (range 3513..3568). -/

set_option maxHeartbeats 2000000 in
private lemma solA219023c2_c0 : ∀ n : ℕ, 3513 ≤ n → n ≤ 3568 →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p < 2 * n ∧
      Nat.Prime (n ^ 2 - n + p) ∧ Nat.Prime (n ^ 2 + n - p)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3581, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3559, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3797, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3613, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4909, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3923, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3989, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3907, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3719, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4127, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4861, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3581, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4007, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4231, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4019, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4243, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3847, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3671, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3733, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4957, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3671, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3607, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3643, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3701, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3697, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3583, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3557, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4007, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3613, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3917, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3581, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3697, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3593, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3613, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4519, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3821, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3677, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3613, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3881, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3677, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3613, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3911, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3557, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4129, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4337, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4651, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4021, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3623, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3919, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨5737, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4943, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3877, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3853, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨3863, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4327, by norm_num, by decide, by decide, by norm_num, by norm_num⟩
  · exact ⟨4603, by norm_num, by decide, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA219023_conjecture_2_R1.H1 := by
  intro n hgt hle
  exact solA219023c2_c0 n (by omega) hle
