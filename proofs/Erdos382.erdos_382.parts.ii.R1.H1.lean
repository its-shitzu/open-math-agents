import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1

/-!
# Erdős Problem 382 (ii): gaps up to 8

The pair `(75047565, 75047573)` has gap `8`, and `8663 ^ 2 = 75047569` sits inside the interval.
Every other integer of the interval has all prime factors below `8663` (the largest is `7321`),
so the largest prime factor of the product is `8663`, and it appears squared.
-/

open Erdos382

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos382_erdos_382_parts_ii_R1.H1 := by
  intro k hk
  refine ⟨75047565, 75047573, ?_, by omega⟩
  unfold LargestPrimeRepeated
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  set P := ∏ m ∈ Finset.Icc 75047565 75047573, m
  have hmem : 75047569 ∈ Finset.Icc 75047565 75047573 :=
    Finset.mem_Icc.mpr ⟨by norm_num, by norm_num⟩
  have hdvd69 : 75047569 ∣ P := Finset.dvd_prod_of_mem (fun m => m) hmem
  have hle9 : ∀ m ∈ Finset.Icc 75047565 75047573, Nat.maxPrimeFac m ≤ 8663 := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    interval_cases m <;> decide +kernel
  have hbound : ∀ q, q.Prime → q ∣ P → q ≤ 8663 := by
    intro q hq hdvd
    obtain ⟨m, hm, hqm⟩ :=
      (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp hq) (fun m => m)).mp hdvd
    exact le_trans (Nat.le_maxPrimeFac (by have := (Finset.mem_Icc.mp hm).1; omega) hq hqm)
      (hle9 m hm)
  have hP0 : 0 < P := by
    apply Finset.prod_pos
    intro m hm
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hP1 : 1 < P := by
    have hne : P ≠ 1 := by
      intro h
      rw [h] at hdvd69
      norm_num at hdvd69
    omega
  have hmax : Nat.maxPrimeFac P = 8663 :=
    Nat.maxPrimeFac_eq_of_dvd_of_le P 8663 (by omega) (by norm_num)
      (dvd_trans (by norm_num : 8663 ∣ 75047569) hdvd69)
      (hbound _ (Nat.prime_maxPrimeFac_of_one_lt P hP1) Nat.maxPrimeFac_dvd)
  rw [hmax, show (8663 : ℕ) ^ 2 = 75047569 by norm_num]
  exact hdvd69
