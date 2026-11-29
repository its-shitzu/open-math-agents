import OMAReductions.R_oeis_a219966_R1

/-! Finite verification for oeis-a219966.R1 (range 12..1011). -/

set_option maxHeartbeats 2000000 in
private lemma sola219966_c0 : ∀ n : ℕ, 12 ≤ n → n ≤ 111 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime (q + 6)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨7, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨7, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨5, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola219966_c1 : ∀ n : ℕ, 112 ≤ n → n ≤ 211 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime (q + 6)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨107, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola219966_c2 : ∀ n : ℕ, 212 ≤ n → n ≤ 311 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime (q + 6)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨199, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola219966_c3 : ∀ n : ℕ, 312 ≤ n → n ≤ 411 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime (q + 6)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨307, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 61, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 61, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola219966_c4 : ∀ n : ℕ, 412 ≤ n → n ≤ 511 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime (q + 6)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨401, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 53, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 61, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 61, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola219966_c5 : ∀ n : ℕ, 512 ≤ n → n ≤ 611 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime (q + 6)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨499, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 103, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 103, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 67, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola219966_c6 : ∀ n : ℕ, 612 ≤ n → n ≤ 711 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime (q + 6)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨607, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨641, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨673, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola219966_c7 : ∀ n : ℕ, 712 ≤ n → n ≤ 811 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime (q + 6)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨701, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨709, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨727, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨739, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨701, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨761, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨751, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨757, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨719, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨773, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola219966_c8 : ∀ n : ℕ, 812 ≤ n → n ≤ 911 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime (q + 6)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨751, 61, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨787, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨769, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨743, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨809, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, 47, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨827, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨821, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨823, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨797, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨839, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨811, 67, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨863, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨883, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola219966_c9 : ∀ n : ℕ, 912 ≤ n → n ≤ 1011 →
    ∃ p q : ℕ, p + q + (n % 2) * q = n ∧ 2 * q ≤ n ∧ Nat.Prime p ∧
      Nat.Prime q ∧ Nat.Prime (q + 6)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨907, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨877, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨881, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨857, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨853, 41, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨911, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨907, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨929, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨887, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨941, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 37, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨859, 103, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 31, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨947, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨953, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨937, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨971, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 67, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨967, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨919, 73, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨829, 83, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 17, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨977, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨991, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 23, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 5, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 11, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨983, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 13, by decide, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨997, 7, by decide, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a219966_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 111
  · exact sola219966_c0 n (by omega) hb0
  · have hb0 : 111 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 211
    · exact sola219966_c1 n (by omega) hb1
    · have hb1 : 211 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 311
      · exact sola219966_c2 n (by omega) hb2
      · have hb2 : 311 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 411
        · exact sola219966_c3 n (by omega) hb3
        · have hb3 : 411 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 511
          · exact sola219966_c4 n (by omega) hb4
          · have hb4 : 511 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 611
            · exact sola219966_c5 n (by omega) hb5
            · have hb5 : 611 < n := not_le.mp hb5
              by_cases hb6 : n ≤ 711
              · exact sola219966_c6 n (by omega) hb6
              · have hb6 : 711 < n := not_le.mp hb6
                by_cases hb7 : n ≤ 811
                · exact sola219966_c7 n (by omega) hb7
                · have hb7 : 811 < n := not_le.mp hb7
                  by_cases hb8 : n ≤ 911
                  · exact sola219966_c8 n (by omega) hb8
                  · have hb8 : 911 < n := not_le.mp hb8
                    exact sola219966_c9 n (by omega) hle
