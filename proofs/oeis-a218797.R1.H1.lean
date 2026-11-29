import OMAReductions.R_oeis_a218797_R1

/-! Finite verification for oeis-a218797.R1 (range 1715..1828). -/

set_option maxHeartbeats 2000000 in
private lemma sola218797_c0 : ∀ n : ℕ, 1715 ≤ n → n ≤ 1814 →
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 19, 3407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 157, 3271, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 3407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 59, 3373, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 73, 3361, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3433, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 3433, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 271, 3169, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 251, 3191, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 71, 3373, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13, 3433, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 197, 3251, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 137, 3313, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 761, 2693, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 127, 3329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 97, 3361, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 3449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 73, 3389, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3461, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 263, 3203, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 3461, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 127, 3343, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 3461, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 41, 3433, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 757, 2719, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, 3461, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 67, 3413, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 181, 3301, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 113, 3371, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, 3469, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 3469, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 3467, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 31, 3461, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 151, 3343, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 83, 3413, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 31, 3467, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 31, 3469, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3499, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 191, 3313, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 37, 3469, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 137, 3371, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 103, 3407, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 79, 3433, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 191, 3323, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 47, 3469, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 457, 3061, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 809, 2711, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 3511, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 3517, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 59, 3467, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 61, 3467, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 31, 3499, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 71, 3461, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 73, 3461, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 3529, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 47, 3491, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13, 3527, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3539, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 3533, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 233, 3313, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 79, 3469, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3547, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, 3547, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 37, 3517, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 3533, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 3547, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 331, 3229, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 149, 3413, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 3557, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 41, 3527, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 13, 3557, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 103, 3469, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 491, 3083, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 19, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 89, 3491, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 67, 3517, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 3557, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 3581, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 3583, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 131, 3461, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 223, 3371, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 3, 3593, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, 3581, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, 3583, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 919, 2683, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 353, 3251, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 89, 3517, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 151, 3457, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 149, 3461, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 29, 3583, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 43, 3571, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 269, 3347, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 59, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 61, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 173, 3449, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 3613, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola218797_c1 : ∀ n : ℕ, 1815 ≤ n → n ≤ 1828 →
    ∃ p q r : ℕ, p ≤ q ∧ q ≤ r ∧ p + q + r + 1 = 2 * n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime r ∧ Nat.Prime (p ^ 2 + q ^ 2 + r ^ 2)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 3, 3623, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 101, 3527, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 71, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 73, 3559, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 3623, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 109, 3527, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 181, 3457, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 23, 3617, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 11, 3631, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 3637, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 317, 3329, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 17, 3631, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 7, 3643, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 59, 3593, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a218797_R1.H1 := by
  intro n hge hle
  by_cases hb0 : n ≤ 1814
  · exact sola218797_c0 n (by omega) hb0
  · have hb0 : 1814 < n := not_le.mp hb0
    exact sola218797_c1 n (by omega) hle
