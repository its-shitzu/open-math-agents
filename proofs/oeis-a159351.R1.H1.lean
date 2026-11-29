import OMAReductions.R_oeis_a159351_R1
import Mathlib

/-! Finite verification for oeis-a159351.R1 (range 1..633). -/

set_option maxHeartbeats 2000000 in
private lemma sola159351_c0 : ∀ n : ℕ, 1 ≤ n → n ≤ 100 →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 2 * n + 1 ∧ (a ^ 2 + b ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨1, 2, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 4, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 6, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 7, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 10, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 10, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 14, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 16, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 17, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 20, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 20, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 24, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 26, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 27, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 26, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 29, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 33, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 36, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 37, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 40, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 40, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 41, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 45, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 47, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 46, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 49, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 54, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 56, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 57, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 58, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 58, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 62, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 66, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 67, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 65, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 70, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 74, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 72, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 75, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 76, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 79, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 84, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 85, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 87, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 90, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 89, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 94, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 95, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 97, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 98, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 100, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 103, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 102, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 102, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 110, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 110, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 112, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 116, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 117, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 120, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 119, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 124, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 126, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 125, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 130, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 129, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 134, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 135, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 137, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 136, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 140, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 142, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 146, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 147, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 150, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 148, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 151, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 156, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 154, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 160, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 160, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 163, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 157, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 167, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 170, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 170, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 169, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 176, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 177, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 180, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 179, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 184, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 182, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 179, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 188, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 190, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 193, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 187, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 192, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 193, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola159351_c1 : ∀ n : ℕ, 101 ≤ n → n ≤ 200 →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 2 * n + 1 ∧ (a ^ 2 + b ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 200, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 204, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 206, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 207, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 210, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 205, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 212, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 215, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 217, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 218, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 220, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 224, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 220, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 222, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 230, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 229, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 233, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 236, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 230, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 240, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 230, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 243, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 245, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 245, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 250, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 249, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 253, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 256, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 250, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 260, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 255, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 264, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 265, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 267, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 270, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 268, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 267, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 275, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 277, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 280, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 275, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 284, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 282, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 287, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 283, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 289, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 293, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 287, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 295, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 300, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 299, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 303, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 306, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 307, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 308, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 308, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 314, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 312, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 317, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 316, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 320, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 319, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 326, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 320, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 323, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 328, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 332, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 331, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 335, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 340, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 338, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 329, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 342, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 347, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 350, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 350, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 351, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 341, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 357, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 358, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 358, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 361, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 357, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 365, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 368, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 369, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 373, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 375, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 374, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 368, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 380, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 384, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 386, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 384, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 386, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 389, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 391, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 396, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 395, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 400, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola159351_c2 : ∀ n : ℕ, 201 ≤ n → n ≤ 300 →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 2 * n + 1 ∧ (a ^ 2 + b ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 400, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 403, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 406, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 407, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 403, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 410, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 412, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 412, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 409, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 420, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 418, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 423, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 425, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 427, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 430, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 429, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 424, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 436, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 427, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 440, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 439, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 444, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 442, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 447, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 448, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 439, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 453, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 455, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 455, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 455, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 458, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 464, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 466, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 460, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 470, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 469, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 474, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 475, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 477, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 476, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 478, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 483, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 480, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 487, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 490, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 490, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 487, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 496, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 487, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 488, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 499, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 503, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 502, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 507, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 496, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 503, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 512, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 501, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 515, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 516, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 519, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 517, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 517, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 525, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 518, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 530, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 533, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 536, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 529, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 538, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 538, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 544, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 541, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 547, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 545, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 544, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 551, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 556, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 555, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 553, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨29, 534, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 559, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 545, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 562, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 570, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 568, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 573, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 576, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 577, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 578, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 575, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 584, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 577, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 585, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 581, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 588, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 594, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 590, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 595, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 598, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola159351_c3 : ∀ n : ℕ, 301 ≤ n → n ≤ 400 →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 2 * n + 1 ∧ (a ^ 2 + b ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨10, 593, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 601, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 605, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 607, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 608, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 609, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 613, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 615, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 615, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 613, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 618, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 623, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨26, 601, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 624, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 628, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 629, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 634, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 636, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 635, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 635, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 640, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 644, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 646, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 642, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨26, 625, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 648, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 654, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 650, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 650, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 650, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 659, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 663, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 665, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 667, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 655, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 660, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 674, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 672, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 677, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 680, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 680, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 682, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 686, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 685, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 690, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 689, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 691, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 696, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 692, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 700, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 699, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 704, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 697, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 707, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 706, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 700, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 714, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 716, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 717, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 715, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 719, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 713, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 722, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 725, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 720, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 729, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 719, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 732, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 730, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 740, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 740, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 743, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 745, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 745, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 750, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 748, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 753, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 755, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 755, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 760, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 750, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 764, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 756, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 767, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 760, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 769, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 771, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 772, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 775, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 780, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 779, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 784, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 785, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 787, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 785, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 785, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 791, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 795, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 795, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 793, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola159351_c4 : ∀ n : ℕ, 401 ≤ n → n ≤ 500 →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 2 * n + 1 ∧ (a ^ 2 + b ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨3, 800, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 802, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 805, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 805, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 806, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 803, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 813, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 816, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, 802, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 818, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 819, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 823, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 826, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 827, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 820, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 828, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 829, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 832, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 837, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 835, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 838, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 839, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 845, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 847, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 845, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 850, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 853, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 852, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 855, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 860, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 859, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 864, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 862, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 859, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 863, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨23, 850, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 867, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 866, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 874, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 871, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 879, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 883, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 862, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 884, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 890, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 890, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 887, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨22, 875, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 897, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 895, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 899, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 903, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 906, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 890, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 910, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 910, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 908, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 912, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 914, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 920, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 913, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 922, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 917, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 925, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 930, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 919, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 931, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 936, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 934, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 936, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 934, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 941, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 946, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 945, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 950, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 943, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 953, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 952, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 954, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 960, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 958, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 963, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 966, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 967, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 968, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 968, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 973, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 970, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 972, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨25, 956, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 975, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 983, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 986, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 982, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 986, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 983, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 993, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 991, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 997, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 993, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola159351_c5 : ∀ n : ℕ, 501 ≤ n → n ≤ 600 →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 2 * n + 1 ∧ (a ^ 2 + b ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨4, 999, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1004, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 995, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1004, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1010, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1010, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1011, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 1007, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1015, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 1006, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1018, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 1017, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1022, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1027, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1028, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 1014, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1031, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1036, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1035, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1036, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1038, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 1037, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 1037, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1045, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1048, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 1045, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1054, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1055, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1057, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1060, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1058, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨14, 1051, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1066, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1065, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1070, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1069, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1073, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1075, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 1072, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1080, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 1075, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1083, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨15, 1072, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1087, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1088, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1088, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1094, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1096, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1094, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1096, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1098, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1102, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1106, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 1102, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 1105, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1109, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1112, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 1106, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1117, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 1113, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1119, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1124, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 1115, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 1117, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨16, 1115, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1128, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1132, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 1130, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1134, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1140, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1139, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1144, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1146, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 1139, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1150, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1148, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 1147, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1156, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1157, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 1150, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 1153, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1161, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 1160, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨12, 1157, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1166, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1169, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1174, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1176, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1177, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 1170, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨18, 1165, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1184, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1185, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨9, 1180, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 1183, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1190, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 1187, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1195, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1197, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1196, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
private lemma sola159351_c6 : ∀ n : ℕ, 601 ≤ n → n ≤ 633 →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = 2 * n + 1 ∧ (a ^ 2 + b ^ 2).Prime
  := by
  intro n hnlo hnhi
  interval_cases n
  · exact ⟨5, 1198, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1203, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 1201, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨17, 1192, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1210, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1209, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨13, 1202, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1212, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 1209, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨8, 1213, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1218, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1222, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 1217, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨7, 1222, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1228, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨10, 1223, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1231, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1235, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1237, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨6, 1235, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨4, 1239, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1244, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨1, 1246, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1247, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1246, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨19, 1234, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1252, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1255, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1257, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨3, 1258, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨5, 1258, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨2, 1263, by decide, by decide, by decide, by norm_num⟩
  · exact ⟨11, 1256, by decide, by decide, by decide, by norm_num⟩

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a159351_R1.H1 := by
  intro n hge hle
  by_cases hb0 : n ≤ 100
  · exact sola159351_c0 n (by omega) hb0
  · have hb0 : 100 < n := not_le.mp hb0
    by_cases hb1 : n ≤ 200
    · exact sola159351_c1 n (by omega) hb1
    · have hb1 : 200 < n := not_le.mp hb1
      by_cases hb2 : n ≤ 300
      · exact sola159351_c2 n (by omega) hb2
      · have hb2 : 300 < n := not_le.mp hb2
        by_cases hb3 : n ≤ 400
        · exact sola159351_c3 n (by omega) hb3
        · have hb3 : 400 < n := not_le.mp hb3
          by_cases hb4 : n ≤ 500
          · exact sola159351_c4 n (by omega) hb4
          · have hb4 : 500 < n := not_le.mp hb4
            by_cases hb5 : n ≤ 600
            · exact sola159351_c5 n (by omega) hb5
            · have hb5 : 600 < n := not_le.mp hb5
              exact sola159351_c6 n (by omega) hle
