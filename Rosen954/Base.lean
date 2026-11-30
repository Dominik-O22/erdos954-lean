import OMAReductions.R_Erdos954_erdos_954_variants_upper_R1
import Mathlib

/-! Shared facts on Rosen's sequence (Erdős 954), on the platform's `rosen` and `solutionCount`. -/

open Erdos954 Finset
open OMA.R_Erdos954_erdos_954_variants_upper_R1
open scoped Classical

namespace Rosen954

/-- The set of terms, `0` included. -/
def A : Set ℕ := Set.range rosen

/-- The terms `≤ x`, `0` included. -/
noncomputable def S (x : ℕ) : Finset ℕ := (range (x + 1)).filter (· ∈ A)

/-- Unordered pairs of terms with positive larger entry and sum `≤ x`. -/
noncomputable def P (x : ℕ) : Finset (ℕ × ℕ) :=
  (S x ×ˢ S x).filter fun p => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x

lemma mem_S {x a : ℕ} : a ∈ S x ↔ a ≤ x ∧ a ∈ A := by
  simp [S, Nat.lt_succ_iff]

lemma mem_P {x : ℕ} {p : ℕ × ℕ} :
    p ∈ P x ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x := by
  simp only [P, mem_filter, mem_product, mem_S]
  constructor
  · rintro ⟨⟨⟨_, h1⟩, _, h2⟩, h3, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨⟨by omega, h1⟩, by omega, h2⟩, h3, h4, h5⟩

lemma zero_mem : 0 ∈ A := ⟨0, rosen_zero⟩
lemma one_mem : 1 ∈ A := ⟨1, rosen_one⟩

lemma rosen_pos_iff {i : ℕ} : 1 ≤ rosen i ↔ 1 ≤ i := by
  have := rosen_strictMono.lt_iff_lt (a := 0) (b := i)
  rw [rosen_zero] at this; omega

/-- `solutionCount` counts pairs of terms. -/
theorem solutionCount_eq (x : ℕ) : solutionCount x = (P x).card := by
  unfold solutionCount pairCount
  refine card_bij (fun p _ => (rosen p.1, rosen p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_range] at hp
    obtain ⟨_, h1, h2, h3⟩ := hp
    exact mem_P.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rosen_strictMono.monotone h1, rosen_pos_iff.mpr h2, h3⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (rosen_strictMono.injective h.1) (rosen_strictMono.injective h.2)
  · intro q hq
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, h1, h2, h3⟩ := mem_P.mp hq
    have hij : i ≤ j := rosen_strictMono.le_iff_le.mp (by rw [hi, hj]; exact h1)
    have hj1 : 1 ≤ j := rosen_pos_iff.mp (by rw [hj]; exact h2)
    have hjx : j ≤ x := (rosen_strictMono.le_apply (x := j)).trans (by omega)
    refine ⟨(i, j), ?_, by simp [hi, hj]⟩
    simp only [mem_filter, mem_product, mem_range]
    exact ⟨⟨by omega, by omega⟩, hij, hj1, by rw [hi, hj]; exact h3⟩

lemma P_mono {x y : ℕ} (h : x ≤ y) : P x ⊆ P y := by
  intro p hp
  obtain ⟨h1, h2, h3, h4, h5⟩ := mem_P.mp hp
  exact mem_P.mpr ⟨h1, h2, h3, h4, h5.trans h⟩

/-- `x ≤ R x`. -/
theorem le_R (x : ℕ) : x ≤ (P x).card := by
  rw [← solutionCount_eq]
  have hx : x ≤ rosen (x + 2) := (Nat.le_add_right x 2).trans rosen_strictMono.le_apply
  have h := le_pairCount_of_le x x hx
  refine h.trans ?_
  unfold solutionCount pairCount
  apply card_le_card
  intro p hp
  simp only [mem_filter, mem_product, mem_range] at hp ⊢
  obtain ⟨_, h1, h2, h3⟩ := hp
  have : p.2 ≤ rosen p.2 := rosen_strictMono.le_apply
  exact ⟨⟨by omega, by omega⟩, h1, h2, h3⟩

/-- `R a = a` at every positive term. -/
theorem R_at {a : ℕ} (ha : a ∈ A) (h1 : 1 ≤ a) : (P a).card = a := by
  refine le_antisymm ?_ (le_R a)
  obtain ⟨k, rfl⟩ := ha
  have hk : 1 ≤ k := rosen_pos_iff.mp h1
  rcases k with _ | _ | k
  · omega
  · rw [← solutionCount_eq, show (0 + 1) = 1 from rfl, rosen_one]
    have : solutionCount 1 < rosen (0 + 2) := solutionCount_lt 1 0 (by rw [rosen_two]; norm_num)
    have hs : P 1 ⊆ {(0, 1)} := by
      intro p hp
      obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, h1, h2, h3⟩ := mem_P.mp hp
      rw [mem_singleton]; exact Prod.ext (by simp; omega) (by simp; omega)
    rw [solutionCount_eq]; exact (card_le_card hs).trans (by simp)
  · rw [← solutionCount_eq]
    show solutionCount (rosen (k + 2)) ≤ rosen (k + 2)
    have hsp := rosen_spec k
    have hle : solutionCount (rosen (k + 2)) ≤ pairCount rosen (k + 1) (rosen (k + 2)) + 1 := by
      unfold solutionCount pairCount
      rw [← card_insert_of_notMem (a := ((0 : ℕ), k + 2)) (by simp)]
      apply card_le_card
      intro p hp
      simp only [mem_filter, mem_product, mem_range] at hp
      obtain ⟨_, h12, hp1, hsum⟩ := hp
      rw [mem_insert]
      by_cases h : p.2 = k + 2
      · left
        rw [h] at hsum
        have : rosen p.1 = rosen 0 := by rw [rosen_zero]; omega
        exact Prod.ext (rosen_strictMono.injective this) h
      · right
        have hlt : p.2 < k + 2 := by
          have : rosen p.2 ≤ rosen (k + 2) := by omega
          have := rosen_strictMono.le_iff_le.mp this
          omega
        simp only [mem_filter, mem_product, mem_range]
        exact ⟨⟨by omega, by omega⟩, h12, hp1, hsum⟩
    omega

end Rosen954
