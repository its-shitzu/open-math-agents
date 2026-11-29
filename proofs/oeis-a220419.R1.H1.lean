import OMAReductions.R_oeis_a220419_R1

/-! Finite verification for oeis-a220419.R1 (range 528..557). -/

set_option maxRecDepth 20000 in set_option maxHeartbeats 2000000 in
private lemma sola220419_c0 : ∀ n : ℕ, 528 ≤ n → n ≤ 557 →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ Nat.Prime (2 * x + 1) ∧
      Nat.Prime (2 * y - 1) ∧ Nat.Prime (x ^ 3 + 2 * y ^ 3)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨299, 229, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨219, 310, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 399, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 520, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨261, 271, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 510, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 511, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 532, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 531, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 496, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 517, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 456, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 511, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨81, 460, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 531, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 310, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨9, 535, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 492, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 505, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 526, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 465, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 460, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨219, 331, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨35, 516, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 547, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨99, 454, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨215, 339, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 544, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨141, 415, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 546, by decide, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxRecDepth 20000 in set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a220419_R1.H1 := by
  intro n hgt hle
  exact sola220419_c0 n (by omega) hle
