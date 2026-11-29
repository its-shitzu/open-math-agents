import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5_H2_R1

/-!
# Erdős 101: packing a bounded-overlap family

Take a disjoint subfamily `S ⊆ I` of maximum size. Every block outside `S` meets a block of `S`,
and for `j ∈ S` the blocks meeting `B j` are covered by the point classes `{i | y ∈ B i}` for
`y ∈ B j`; each class has at most `b` members and `|B j| ≤ a`. Empty chosen blocks are counted
separately at one apiece, which `a * b ≥ 1` absorbs.
-/

open OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1

namespace Erdos101Pack

variable {α β : Type*}

/-- A disjoint subfamily of `I` that is maximal for inclusion. -/
private lemma exists_maximal_disjoint (I : Finset α) (B : α → Finset β) :
    ∃ S : Finset α, S ⊆ I ∧ (S : Set α).PairwiseDisjoint B ∧
      ∀ i ∈ I, i ∉ S → ∃ j ∈ S, ((B i : Set β) ∩ (B j : Set β)).Nonempty := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp⟩
  | insert x I' hx ih =>
    obtain ⟨S, hSI, hdisj, hmax⟩ := ih
    by_cases hxS : ∃ j ∈ S, ((B x : Set β) ∩ (B j : Set β)).Nonempty
    · refine ⟨S, fun i hi => Finset.mem_insert_of_mem (hSI hi), hdisj, ?_⟩
      intro i hi hiS
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact hxS
      · exact hmax i hi' hiS
    · refine ⟨insert x S, ?_, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hSI hi')
      · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hdisj, ?_⟩
        intro j hj hne
        rw [Finset.disjoint_iff_inter_eq_empty]
        rw [← Finset.not_nonempty_iff_eq_empty]
        rintro ⟨y, hy⟩
        obtain ⟨hy1, hy2⟩ := Finset.mem_inter.mp hy
        exact hxS ⟨j, hj, ⟨y, by rw [Set.mem_inter_iff]; exact ⟨hy1, hy2⟩⟩⟩
      · intro i hi hiS
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact absurd (Finset.mem_insert_self _ _) hiS
        · obtain ⟨j, hj, hmeet⟩ := hmax i hi' fun h => hiS (Finset.mem_insert_of_mem h)
          exact ⟨j, Finset.mem_insert_of_mem hj, hmeet⟩

end Erdos101Pack

open Erdos101Pack

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5_H2_R1.H1 := by
  classical
  intro α β I B a b ha hb hcard hload
  obtain ⟨S, hSI, hdisj, hmax⟩ := exists_maximal_disjoint I B
  set C : α → Finset α :=
    fun j => I.filter (fun i => ((B i : Set β) ∩ (B j : Set β)).Nonempty) with hC
  -- every block meeting `B j` is covered by the point classes of `B j`
  have hCcard : ∀ j ∈ S, (C j).card ≤ a * b := by
    intro j hj
    by_cases hB : B j = ∅
    · have hset : (B j : Set β) = ∅ := by rw [hB]; exact Finset.coe_empty
      have hempty : C j = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        rintro ⟨i, hi⟩
        obtain ⟨-, hne⟩ := Finset.mem_filter.mp hi
        obtain ⟨y, hy⟩ := hne
        have hy2 : y ∈ (B j : Set β) := (Set.mem_inter_iff y _ _).mp hy |>.2
        rw [hset] at hy2
        exact hy2
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
    · have hsub : C j ⊆ (B j).biUnion (fun y => I.filter (fun i => y ∈ B i)) := by
        intro i hi
        obtain ⟨hiI, hne⟩ := Finset.mem_filter.mp hi
        obtain ⟨y, hy⟩ := hne
        have hy1 : y ∈ (B i : Set β) := (Set.mem_inter_iff y _ _).mp hy |>.1
        have hy2 : y ∈ (B j : Set β) := (Set.mem_inter_iff y _ _).mp hy |>.2
        exact Finset.mem_biUnion.mpr ⟨y, hy2, Finset.mem_filter.mpr ⟨hiI, hy1⟩⟩
      calc (C j).card
          ≤ ((B j).biUnion (fun y => I.filter (fun i => y ∈ B i))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ y ∈ B j, (I.filter (fun i => y ∈ B i)).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ B j, b := by
            refine Finset.sum_le_sum fun y _ => hload y _ (Finset.filter_subset _ _) ?_
            intro i hi
            exact (Finset.mem_filter.mp hi).2
        _ = (B j).card * b := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ a * b := Nat.mul_le_mul_right b (hcard j (hSI hj))
  -- split the chosen blocks into empty and nonempty ones
  set Se : Finset α := S.filter (fun j => B j = ∅) with hSe
  set Sn : Finset α := S.filter (fun j => ¬ B j = ∅) with hSn
  have hSnsub : Sn ⊆ S := by rw [hSn]; exact Finset.filter_subset _ _
  have hzero : ∀ j ∈ S, j ∉ Sn → (C j).card = 0 := by
    intro j hj hjSn
    have hB : B j = ∅ := by
      by_contra h
      exact hjSn (by rw [hSn]; exact Finset.mem_filter.mpr ⟨hj, h⟩)
    have hset : (B j : Set β) = ∅ := by rw [hB]; exact Finset.coe_empty
    have hempty : C j = ∅ := by
      rw [← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨i, hi⟩
      obtain ⟨-, hne⟩ := Finset.mem_filter.mp hi
      obtain ⟨y, hy⟩ := hne
      have hy2 : y ∈ (B j : Set β) := (Set.mem_inter_iff y _ _).mp hy |>.2
      rw [hset] at hy2
      exact hy2
    rw [hempty, Finset.card_empty]
  have hsum_eq : ∑ j ∈ Sn, (C j).card = ∑ j ∈ S, (C j).card :=
    Finset.sum_subset hSnsub fun j hj hjSn => hzero j hj hjSn
  have hbiUnion : (S.biUnion C).card ≤ a * b * Sn.card := by
    calc (S.biUnion C).card ≤ ∑ j ∈ S, (C j).card := Finset.card_biUnion_le
      _ = ∑ j ∈ Sn, (C j).card := hsum_eq.symm
      _ ≤ ∑ _j ∈ Sn, a * b := Finset.sum_le_sum fun j hj => hCcard j (hSnsub hj)
      _ = Sn.card * (a * b) := by rw [Finset.sum_const, smul_eq_mul]
      _ = a * b * Sn.card := by ring
  -- the cover: every index is charged either to a nonempty chosen block or to itself
  have hcover : I ⊆ S.biUnion C ∪ Se := by
    intro i hi
    by_cases hiS : i ∈ S
    · by_cases hB : B i = ∅
      · exact Finset.mem_union_right _ (by
          rw [hSe]; exact Finset.mem_filter.mpr ⟨hiS, hB⟩)
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hiS, ?_⟩)
        refine Finset.mem_filter.mpr ⟨hi, ?_⟩
        obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hB
        exact ⟨y, by rw [Set.inter_self]; exact hy⟩
    · obtain ⟨j, hj, hmeet⟩ := hmax i hi hiS
      exact Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨hi, hmeet⟩⟩)
  have hIcard : I.card ≤ a * b * Sn.card + Se.card := by
    calc I.card ≤ (S.biUnion C ∪ Se).card := Finset.card_le_card hcover
      _ ≤ (S.biUnion C).card + Se.card := Finset.card_union_le _ _
      _ ≤ a * b * Sn.card + Se.card := Nat.add_le_add_right hbiUnion _
  have hsplit : Se.card + Sn.card = S.card := by
    simpa [hSe, hSn] using
      Finset.card_filter_add_card_filter_not (s := S) (p := fun j => B j = ∅)
  have hgoal : a * b * Sn.card + Se.card ≤ a * b * S.card := by
    have hSele : Se.card ≤ a * b * Se.card :=
      Nat.le_mul_of_pos_left Se.card (Nat.mul_pos ha hb)
    calc a * b * Sn.card + Se.card
        ≤ a * b * Sn.card + a * b * Se.card := Nat.add_le_add_left hSele _
      _ = a * b * (Sn.card + Se.card) := by rw [Nat.mul_add]
      _ = a * b * S.card := by rw [show Sn.card + Se.card = S.card by omega]
  exact ⟨S, hSI, le_trans hIcard hgoal, hdisj⟩
