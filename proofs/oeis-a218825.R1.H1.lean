import OMAReductions.R_oeis_a218825_R1

/-! Finite verification for oeis-a218825.R1 (range 9..349). -/

set_option maxHeartbeats 2000000 in
private lemma sola218825_c0 : ∀ n : ℕ, 9 ≤ n → n ≤ 108 →
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (p ^ 2 + 60 * q ^ 2)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨13, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨19, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨47, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨37, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨23, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨41, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨61, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨31, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨43, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨109, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, 29, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨101, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨107, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨79, 29, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨139, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨103, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨113, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨71, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨151, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨73, 47, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨191, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨53, 73, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨179, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨163, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨149, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨181, 17, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola218825_c1 : ∀ n : ℕ, 109 ≤ n → n ≤ 208 →
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (p ^ 2 + 60 * q ^ 2)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨211, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨211, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨89, 67, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨13, 107, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨199, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨233, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨173, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨241, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨157, 53, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨229, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨137, 67, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨227, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨263, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨239, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, 41, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨271, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨97, 107, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨277, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨193, 67, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨283, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨337, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨331, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨131, 109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨293, 29, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨167, 97, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 29, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨59, 157, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 61, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨359, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨197, 97, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨281, 61, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨383, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 7, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola218825_c2 : ∀ n : ℕ, 209 ≤ n → n ≤ 308 →
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (p ^ 2 + 60 * q ^ 2)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨311, 53, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 53, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨389, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨311, 59, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨313, 59, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨431, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨439, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨409, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨307, 71, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 67, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨379, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨433, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨421, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨401, 31, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨349, 59, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, 109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨397, 41, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨443, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨269, 109, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨317, 97, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨491, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, 29, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨353, 89, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨463, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨373, 83, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨467, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨509, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨523, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, 151, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨563, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨367, 101, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨449, 61, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨499, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 29, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨487, 47, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨569, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨457, 67, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨571, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨541, 29, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨461, 73, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨479, 67, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 7, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola218825_c3 : ∀ n : ℕ, 309 ≤ n → n ≤ 349 →
    ∃ p q : ℕ, p + 2 * q + 1 = 2 * n ∧ Nat.Prime p ∧ Nat.Prime q ∧
      Nat.Prime (p ^ 2 + 60 * q ^ 2)
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨613, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨593, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨577, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨419, 103, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨607, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨557, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 43, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨601, 19, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨619, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨617, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨503, 73, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 5, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, 67, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 23, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨587, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 3, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨647, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨613, 29, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨599, 37, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨643, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨653, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨661, 11, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 13, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨547, 71, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨677, 7, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨659, 17, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨691, 2, by decide, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨683, 7, by decide, by norm_num, by norm_num, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a218825_R1.H1 := by
  intro n hgt hle
  by_cases hb0 : n ≤ 108
  · exact sola218825_c0 n (by omega) hb0
  · have hb0 : 108 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 208
    · exact sola218825_c1 n (by omega) hb1
    · have hb1 : 208 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 308
      · exact sola218825_c2 n (by omega) hb2
      · have hb2 : 308 < n := not_le.mp hb2
        exact sola218825_c3 n (by omega) hle
