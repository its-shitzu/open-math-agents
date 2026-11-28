import OMAReductions.R_OeisA219023_conjecture_3_R1

/-! Finite verification for OeisA219023.conjecture_3.R1 (range 1829..1934). -/

set_option maxHeartbeats 2000000 in
private lemma solA219023c3_c0 : ∀ n : ℕ, 1829 ≤ n → n ≤ 1928 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧
      Nat.Prime (n ^ 2 - n - p) ∧ Nat.Prime (n ^ 2 + n + p)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨271, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨109, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨43, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨31, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨373, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨271, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨283, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨179, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨263, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨757, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨41, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨677, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨271, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨239, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨461, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨1283, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨43, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨109, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨1049, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨1381, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨227, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨283, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨401, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨307, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨359, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨109, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨139, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨71, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨191, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨271, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨577, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨613, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨47, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨523, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨157, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨79, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨73, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨101, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨241, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨967, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨131, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨61, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨941, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨277, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma solA219023c3_c1 : ∀ n : ℕ, 1929 ≤ n → n ≤ 1934 →
    ∃ p : ℕ, p.Prime ∧ p < n ∧
      Nat.Prime (n ^ 2 - n - p) ∧ Nat.Prime (n ^ 2 + n + p)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨53, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨587, by norm_num, by decide, by norm_num, by norm_num⟩
  · exact ⟨601, by norm_num, by decide, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_OeisA219023_conjecture_3_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 1928
  · exact solA219023c3_c0 n (by omega) hb0
  · have hb0 : 1928 < n := not_le.mp hb0
    exact solA219023c3_c1 n (by omega) hle
