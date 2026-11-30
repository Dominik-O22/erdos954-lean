import Rosen954.Base

/-! # Clustering of Rosen's sequence forces large `E`: Theorem A of `erdos954-clusters.md` -/

open Finset MeasureTheory Complex Real
open scoped Classical

namespace Rosen954.Cluster

/-- Indicator of `A`. -/
noncomputable def fA (n : ℕ) : ℝ := if n ∈ A then 1 else 0

/-- Excess `R n - n`. -/
noncomputable def E (u : ℕ) : ℝ := ((P u).card : ℝ) - u

/-- Ordered pairs of terms with sum `≤ n`. -/
noncomputable def Q (n : ℕ) : Finset (ℕ × ℕ) :=
  (range (n + 1) ×ˢ range (n + 1)).filter fun p => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ≤ n

lemma mem_Q {n : ℕ} {p : ℕ × ℕ} : p ∈ Q n ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 ≤ n := by
  simp only [Q, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by omega, by omega⟩, h1, h2, h3⟩

/-- Self-sums `b + b ≤ n`, indexed by `b`. -/
noncomputable def Dg (n : ℕ) : Finset ℕ := (range (n / 2 + 1)).filter (· ∈ A)

/-- Coefficients of `f(z)^2`. -/
noncomputable def cc (m : ℕ) : ℝ := ∑ p ∈ antidiagonal m, fA p.1 * fA p.2

/-- Coefficients of `f(z^2)`. -/
noncomputable def dd (m : ℕ) : ℝ := if Even m then fA (m / 2) else 0

lemma sum_cc (n : ℕ) : ∑ m ∈ range (n + 1), cc m = (Q n).card := by
  unfold cc
  rw [sum_sigma']
  have : ∀ x ∈ (range (n + 1)).sigma (fun m => antidiagonal m),
      fA x.2.1 * fA x.2.2 = if x.2 ∈ Q n then (1 : ℝ) else 0 := by
    intro x hx
    simp only [mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
    simp only [mem_Q, fA]
    by_cases h1 : x.2.1 ∈ A <;> by_cases h2 : x.2.2 ∈ A <;> simp [h1, h2]
    omega
  rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine card_bij' (fun x _ => x.2) (fun p _ => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
    exact hx.2
  · intro p hp
    simp only [mem_filter, mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal]
    have := mem_Q.mp hp
    exact ⟨⟨by omega, trivial⟩, hp⟩
  · intro x hx
    simp only [mem_filter, mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
    obtain ⟨m, p⟩ := x
    simp only at hx ⊢
    obtain ⟨⟨_, h⟩, _⟩ := hx
    subst h; rfl
  · intro p _; rfl

lemma card_Dg (n : ℕ) : ((Dg n).card : ℝ) = ∑ b ∈ range (n / 2 + 1), fA b := by
  unfold Dg fA
  rw [sum_boole]

lemma sum_dd (n : ℕ) : ∑ m ∈ range (n + 1), dd m = (Dg n).card := by
  rw [card_Dg]
  induction n with
  | zero => simp [dd]
  | succ n ih =>
    rw [sum_range_succ, ih]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have : ¬ Even (2 * k + 1) := by simp
      have h2 : (2 * k + 1) / 2 = 2 * k / 2 := by omega
      simp [dd, this, h2]
    · have : Even (2 * k + 1 + 1) := ⟨k + 1, by ring⟩
      have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [dd, this, h1, h2, sum_range_succ]

lemma two_card_P (n : ℕ) : 2 * (P n).card + 2 = (Q n).card + (Dg n).card := by
  set L := (Q n).filter (fun p => p.1 < p.2) with hL
  set G := (Q n).filter (fun p => p.2 < p.1) with hG
  set Eq := (Q n).filter (fun p => p.1 = p.2) with hEq
  have hQ : (Q n).card = L.card + G.card + Eq.card := by
    have h1 := card_filter_add_card_filter_not (s := Q n) (fun p : ℕ × ℕ => p.1 < p.2)
    have h2 := card_filter_add_card_filter_not (s := (Q n).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2))
      (fun p : ℕ × ℕ => p.2 < p.1)
    have e1 : ((Q n).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2)).filter (fun p : ℕ × ℕ => p.2 < p.1) = G := by
      ext p; simp only [hG, mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, by omega⟩, c⟩
    have e2 : ((Q n).filter (fun p : ℕ × ℕ => ¬ p.1 < p.2)).filter (fun p : ℕ × ℕ => ¬ p.2 < p.1) = Eq := by
      ext p; simp only [hEq, mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, by omega⟩
      · rintro ⟨a, c⟩; exact ⟨⟨a, by omega⟩, by omega⟩
    rw [e1, e2] at h2
    rw [← hL] at h1
    omega
  have hGL : G.card = L.card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [hG, hL, mem_filter, mem_Q, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, by omega⟩, hp.2⟩
    · intro p hp
      simp only [hG, hL, mem_filter, mem_Q, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, by omega⟩, hp.2⟩
    · intro p _; simp
    · intro p _; simp
  have hED : Eq.card = (Dg n).card := by
    refine card_bij' (fun p _ => p.1) (fun b _ => (b, b)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [hEq, mem_filter, mem_Q] at hp
      simp only [Dg, mem_filter, mem_range]
      exact ⟨by omega, hp.1.1⟩
    · intro b hb
      simp only [Dg, mem_filter, mem_range] at hb
      simp only [hEq, mem_filter, mem_Q]
      exact ⟨⟨hb.2, hb.2, by omega⟩, trivial⟩
    · intro p hp
      simp only [hEq, mem_filter] at hp
      exact Prod.ext rfl hp.2
    · intro b _; rfl
  have hP : insert ((0 : ℕ), (0 : ℕ)) (P n) = L ∪ Eq := by
    ext p
    simp only [mem_insert, mem_P, hL, hEq, mem_union, mem_filter, mem_Q]
    constructor
    · rintro (h | ⟨h1, h2, h3, h4, h5⟩)
      · subst h; simp [zero_mem]
      · by_cases h : p.1 < p.2
        · left; exact ⟨⟨h1, h2, h5⟩, h⟩
        · right; exact ⟨⟨h1, h2, h5⟩, by omega⟩
    · rintro (⟨⟨h1, h2, h3⟩, h4⟩ | ⟨⟨h1, h2, h3⟩, h4⟩)
      · right; exact ⟨h1, h2, h4.le, by omega, h3⟩
      · by_cases h : p.2 = 0
        · left; exact Prod.ext (by omega) h
        · right; exact ⟨h1, h2, h4.le, by omega, h3⟩
  have hdisj : Disjoint L Eq := by
    rw [disjoint_left]; intro p h1 h2
    simp only [hL, hEq, mem_filter] at h1 h2; omega
  have h0 : (0, 0) ∉ P n := by simp [mem_P]
  have := congrArg card hP
  rw [card_insert_of_notMem h0, card_union_of_disjoint hdisj] at this
  omega

lemma partial_T (n : ℕ) : ∑ m ∈ range (n + 1), (cc m + dd m) = 2 * E n + 2 * n + 2 := by
  rw [sum_add_distrib, sum_cc, sum_dd]
  have := two_card_P n
  unfold E
  have h : (2 * (P n).card + 2 : ℝ) = (Q n).card + (Dg n).card := by exact_mod_cast this
  linarith

lemma E_nonneg (u : ℕ) : 0 ≤ E u := by
  unfold E; have := le_R u; have : (u : ℝ) ≤ (P u).card := by exact_mod_cast this
  linarith

lemma E_le (u : ℕ) : E u ≤ ((u : ℝ) + 1) ^ 2 := by
  unfold E
  have : (P u).card ≤ (u + 1) * (u + 1) := by
    calc (P u).card ≤ (range (u + 1) ×ˢ range (u + 1)).card := by
          apply card_le_card
          intro p hp
          obtain ⟨_, _, _, _, h5⟩ := mem_P.mp hp
          simp only [mem_product, mem_range]; omega
      _ = _ := by simp
  have h : ((P u).card : ℝ) ≤ ((u : ℝ) + 1) * ((u : ℝ) + 1) := by exact_mod_cast this
  nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]

lemma summable_poly (k : ℕ) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Summable fun n : ℕ => ((n : ℝ) + 1) ^ k * r ^ n := by
  have := (summable_nat_add_iff 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one k (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos h0]))
  refine (this.mul_left r⁻¹).congr fun n => ?_
  push_cast
  rw [pow_succ]
  field_simp

/-- `f(z) = ∑ z^a`. -/
noncomputable def Ff (z : ℂ) : ℂ := ∑' n : ℕ, (fA n : ℂ) * z ^ n

/-- `∑ E(n) z^n`. -/
noncomputable def Hf (z : ℂ) : ℂ := ∑' n : ℕ, (E n : ℂ) * z ^ n

lemma fA_nonneg (n : ℕ) : 0 ≤ fA n := by unfold fA; split_ifs <;> norm_num
lemma fA_le_one (n : ℕ) : fA n ≤ 1 := by unfold fA; split_ifs <;> norm_num

lemma summable_Ff {z : ℂ} (hz : ‖z‖ < 1) : Summable fun n : ℕ => ‖(fA n : ℂ) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (norm_nonneg z) hz)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (fA_nonneg n)]
  exact mul_le_of_le_one_left (by positivity) (fA_le_one n)

lemma summable_Hf {z : ℂ} (hz : ‖z‖ < 1) : Summable fun n : ℕ => ‖(E n : ℂ) * z ^ n‖ := by
  rcases eq_or_lt_of_le (norm_nonneg z) with h0 | h0
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
    have : z = 0 := norm_eq_zero.mp h0.symm
    have hn' : n ≠ 0 := by simpa using hn
    simp [this, hn']
  · refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (summable_poly 2 h0 hz)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (E_nonneg n)]
    exact mul_le_mul_of_nonneg_right (E_le n) (by positivity)

lemma dd_nonneg (n : ℕ) : 0 ≤ dd n := by unfold dd; split_ifs; exact fA_nonneg _; norm_num
lemma dd_le_one (n : ℕ) : dd n ≤ 1 := by unfold dd; split_ifs; exact fA_le_one _; norm_num

/-- The generating-function identity `f² + f(z²) = 2(1-z)H + 2/(1-z)`. -/
theorem ident {z : ℂ} (hz : ‖z‖ < 1) :
    Ff z ^ 2 + Ff (z ^ 2) = 2 * (1 - z) * Hf z + 2 / (1 - z) := by
  have hz1 : (1 - z) ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz
  have sf := summable_Ff hz
  have sg : Summable fun n : ℕ => ‖z ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg z) hz
  -- f(z)^2
  have e : ∀ n, ∑ kl ∈ antidiagonal n, (fA kl.1 : ℂ) * z ^ kl.1 * ((fA kl.2 : ℂ) * z ^ kl.2)
      = (cc n : ℂ) * z ^ n := by
    intro n
    unfold cc; push_cast; rw [sum_mul]
    refine sum_congr rfl fun kl hkl => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]; ring
  have hcn : Summable fun n => ‖(cc n : ℂ) * z ^ n‖ := by
    have := summable_norm_sum_mul_antidiagonal_of_summable_norm sf sf
    simpa only [e] using this
  have hc : HasSum (fun n => (cc n : ℂ) * z ^ n) (Ff z ^ 2) := by
    have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sf sf
    simp_rw [e] at this
    rw [sq, Ff, this]
    exact hcn.of_norm.hasSum
  -- f(z^2)
  have hdn : Summable fun n => ‖(dd n : ℂ) * z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg z) hz)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (dd_nonneg n)]
    exact mul_le_of_le_one_left (by positivity) (dd_le_one n)
  have hd : HasSum (fun n => (dd n : ℂ) * z ^ n) (Ff (z ^ 2)) := by
    have hinj : Function.Injective (fun n : ℕ => 2 * n) := fun a b h => by simpa using h
    have := hinj.tsum_eq (f := fun m => (dd m : ℂ) * z ^ m) (by
      intro m hm
      by_cases h : Even m
      · obtain ⟨k, hk⟩ := h; exact ⟨k, by simp only; omega⟩
      · exfalso; apply hm; simp [dd, h])
    have h2 : Ff (z ^ 2) = ∑' m, (dd m : ℂ) * z ^ m := by
      rw [← this, Ff]
      refine tsum_congr fun n => ?_
      simp [dd, pow_mul]
    rw [h2]; exact hdn.of_norm.hasSum
  have hT : HasSum (fun n => ((cc n + dd n : ℝ) : ℂ) * z ^ n) (Ff z ^ 2 + Ff (z ^ 2)) := by
    convert hc.add hd using 2 with n
    push_cast; ring
  have hTn : Summable fun n => ‖((cc n + dd n : ℝ) : ℂ) * z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (hcn.add hdn)
    push_cast
    rw [add_mul]; exact norm_add_le _ _
  -- partial sums
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hTn sg
  have hconv : ∀ n, ∑ kl ∈ antidiagonal n, ((cc kl.1 + dd kl.1 : ℝ) : ℂ) * z ^ kl.1 * z ^ kl.2
      = ((∑ m ∈ range (n + 1), (cc m + dd m) : ℝ) : ℂ) * z ^ n := by
    intro n
    have : ∀ kl ∈ antidiagonal n, ((cc kl.1 + dd kl.1 : ℝ) : ℂ) * z ^ kl.1 * z ^ kl.2
        = ((cc kl.1 + dd kl.1 : ℝ) : ℂ) * z ^ n := by
      intro kl hkl
      rw [HasAntidiagonal.mem_antidiagonal] at hkl
      rw [mul_assoc, ← pow_add, hkl]
    rw [sum_congr rfl this, ← sum_mul]
    congr 1
    push_cast
    exact_mod_cast Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k _ => cc k + dd k) n
  simp_rw [hconv, partial_T] at hprod
  rw [hT.tsum_eq, tsum_geometric_of_norm_lt_one hz] at hprod
  have hH : HasSum (fun n => (E n : ℂ) * z ^ n) (Hf z) := (summable_Hf hz).of_norm.hasSum
  have hN := hasSum_coe_mul_geometric_of_norm_lt_one hz
  have hg := hasSum_geometric_of_norm_lt_one hz
  have hsum := ((hH.mul_left 2).add (hN.mul_left 2)).add (hg.mul_left 2)
  have hsum2 : HasSum (fun n => ((2 * E n + 2 * n + 2 : ℝ) : ℂ) * z ^ n)
      (2 * Hf z + 2 * (z / (1 - z) ^ 2) + 2 * (1 - z)⁻¹) := by
    have hfun : (fun n : ℕ => ((2 * E n + 2 * n + 2 : ℝ) : ℂ) * z ^ n) =
        fun b : ℕ => 2 * ((E b : ℂ) * z ^ b) + 2 * ((b : ℂ) * z ^ b) + 2 * z ^ b := by
      funext n; push_cast; ring
    rw [hfun]; exact hsum
  rw [hsum2.tsum_eq] at hprod
  field_simp at hprod ⊢
  linear_combination hprod

/-- `∑_{j<k} ρ^(2j)`. -/
noncomputable def w (ρ : ℝ) (k : ℕ) : ℝ := ∑ j ∈ range k, ρ ^ (2 * j)

/-- Terms in the window `(n - W, n]`. -/
noncomputable def U (W n : ℕ) : Finset ℕ := (range (n + 1)).filter fun b => b ∈ A ∧ n < b + W

/-- Number of terms in the window `(n - W, n]`. -/
noncomputable def Mw (W n : ℕ) : ℝ := (U W n).card

lemma Mw_eq (W n : ℕ) :
    ∑ kl ∈ antidiagonal n, fA kl.1 * (if kl.2 < W then (1 : ℝ) else 0) = Mw W n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold Mw U
  rw [← sum_boole]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  simp only [fA]
  by_cases h1 : k ∈ A <;> by_cases h2 : n - k < W <;> simp [h1, h2] <;> omega

lemma Mw_le (W n : ℕ) : Mw W n ≤ (n : ℝ) + 1 := by
  unfold Mw U
  have : ((range (n + 1)).filter fun b => b ∈ A ∧ n < b + W).card ≤ n + 1 :=
    (card_filter_le _ _).trans (by simp)
  exact_mod_cast this

lemma Mw_nonneg (W n : ℕ) : 0 ≤ Mw W n := Nat.cast_nonneg _

/-- Window pairs: `2 · #{b < b'} + M ≤ M²`. -/
lemma two_pairs_le (W n : ℕ) (X : Finset (ℕ × ℕ))
    (hX : ∀ p ∈ X, p.1 < p.2 ∧ p.2 ≤ n ∧ n < p.1 + W ∧ p.1 ∈ A ∧ p.2 ∈ A) :
    2 * X.card + (U W n).card ≤ (U W n).card ^ 2 := by
  set u := U W n with hu
  have hsub : X ⊆ u.offDiag.filter (fun p => p.1 < p.2) := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hX p hp
    simp only [mem_filter, mem_offDiag, hu, U, mem_range]
    exact ⟨⟨⟨by omega, h4, h3⟩, ⟨by omega, h5, by omega⟩, by omega⟩, h1⟩
  have hswap : (u.offDiag.filter (fun p => p.2 < p.1)).card = (u.offDiag.filter (fun p => p.1 < p.2)).card := by
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p hp
      simp only [mem_filter, mem_offDiag, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p _; simp
    · intro p _; simp
  have h1 := card_filter_add_card_filter_not (s := u.offDiag) (fun p : ℕ × ℕ => p.1 < p.2)
  have e : u.offDiag.filter (fun p : ℕ × ℕ => ¬ p.1 < p.2) = u.offDiag.filter (fun p => p.2 < p.1) := by
    ext p; simp only [mem_filter, mem_offDiag]
    constructor
    · rintro ⟨h, h'⟩; exact ⟨h, by have := h.2.2; omega⟩
    · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
  rw [e, hswap] at h1
  have h2 := offDiag_card u
  have h3 := card_le_card hsub
  have : u.card ≤ u.card * u.card := Nat.le_mul_self _
  rw [sq]
  omega

/-- `f(ρ²)`. -/
noncomputable def fr (ρ : ℝ) : ℝ := ∑' n : ℕ, fA n * ρ ^ (2 * n)

/-- Pairs `b < b'` of terms `≤ Y` at distance `< W`. -/
noncomputable def PY (W Y : ℕ) : Finset (ℕ × ℕ) :=
  (S Y ×ˢ S Y).filter fun p => p.1 < p.2 ∧ p.2 - p.1 < W

/-- The pair sum `Π`. -/
noncomputable def PiY (ρ : ℝ) (W Y : ℕ) : ℝ :=
  ∑ p ∈ PY W Y, ρ ^ (2 * p.2) * w ρ (W - (p.2 - p.1))

lemma summable_fr {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable fun n : ℕ => fA n * ρ ^ (2 * n) := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (fA_nonneg n) (by positivity)) (fun n => ?_)
    (summable_geometric_of_lt_one (r := ρ ^ 2) (by positivity) (by nlinarith))
  rw [pow_mul]
  exact mul_le_of_le_one_left (by positivity) (fA_le_one n)

lemma hasSum_Mw {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) :
    HasSum (fun n => Mw W n * ρ ^ (2 * n)) (fr ρ * w ρ W) := by
  have sf := summable_fr h0 h1
  have hsupp : ∀ l ∉ range W, (if l < W then (1 : ℝ) else 0) * ρ ^ (2 * l) = 0 := by
    intro l hl; rw [mem_range] at hl; simp [hl]
  have sg : Summable fun l : ℕ => (if l < W then (1 : ℝ) else 0) * ρ ^ (2 * l) :=
    summable_of_ne_finset_zero hsupp
  have sfn : Summable fun n : ℕ => ‖fA n * ρ ^ (2 * n)‖ := by
    simpa [Real.norm_of_nonneg, mul_nonneg, fA_nonneg] using sf.norm
  have sgn : Summable fun n : ℕ => ‖(if n < W then (1 : ℝ) else 0) * ρ ^ (2 * n)‖ := sg.norm
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sfn sgn
  have e : ∀ n, ∑ kl ∈ antidiagonal n,
      fA kl.1 * ρ ^ (2 * kl.1) * ((if kl.2 < W then (1 : ℝ) else 0) * ρ ^ (2 * kl.2))
      = Mw W n * ρ ^ (2 * n) := by
    intro n
    rw [← Mw_eq, sum_mul]
    refine sum_congr rfl fun kl hkl => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, mul_add, pow_add]; ring
  simp_rw [e] at hprod
  have hw : ∑' l : ℕ, (if l < W then (1 : ℝ) else 0) * ρ ^ (2 * l) = w ρ W := by
    rw [tsum_eq_sum hsupp, w]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl; simp [hl]
  rw [hw] at hprod
  have hsn := summable_norm_sum_mul_antidiagonal_of_summable_norm sfn sgn
  simp_rw [e] at hsn
  rw [fr]
  rw [hprod]
  exact hsn.of_norm.hasSum

lemma PiY_eq (ρ : ℝ) (W Y : ℕ) :
    PiY ρ W Y = ∑ n ∈ range (Y + W), ρ ^ (2 * n) *
      (((PY W Y).filter fun p => p.2 ≤ n ∧ n < p.1 + W).card : ℝ) := by
  have : ∀ n, ρ ^ (2 * n) * (((PY W Y).filter fun p => p.2 ≤ n ∧ n < p.1 + W).card : ℝ)
      = ∑ p ∈ PY W Y, if p.2 ≤ n ∧ n < p.1 + W then ρ ^ (2 * n) else 0 := by
    intro n
    rw [card_filter, Nat.cast_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  simp_rw [this]
  rw [sum_comm, PiY]
  refine sum_congr rfl fun p hp => ?_
  simp only [PY, mem_filter, mem_product, mem_S] at hp
  rw [← sum_filter]
  have : (range (Y + W)).filter (fun n => p.2 ≤ n ∧ n < p.1 + W) = Ico p.2 (p.1 + W) := by
    ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [this, sum_Ico_eq_sum_range, w, mul_sum]
  have : p.1 + W - p.2 = W - (p.2 - p.1) := by omega
  rw [this]
  refine sum_congr rfl fun j _ => ?_
  rw [← pow_add]; congr 1; ring

end Rosen954.Cluster

namespace Rosen954.Cluster

lemma LB {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W Y : ℕ) :
    fr ρ * w ρ W + 2 * PiY ρ W Y ≤ ∑' n, (Mw W n) ^ 2 * ρ ^ (2 * n) := by
  have hM := hasSum_Mw h0 h1 W
  have sM := hM.summable
  have hr2 : ∀ n : ℕ, ρ ^ (2 * n) = (ρ ^ 2) ^ n := fun n => pow_mul ρ 2 n
  have sM2 : Summable fun n => (Mw W n) ^ 2 * ρ ^ (2 * n) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (summable_poly 2 (r := ρ ^ 2) (by positivity) (by nlinarith))
    rw [hr2]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Mw_nonneg W n) (Mw_le W n) 2) (by positivity)
  have hD : ∀ n, 0 ≤ ((Mw W n) ^ 2 - Mw W n) * ρ ^ (2 * n) := by
    intro n
    have : Mw W n ≤ Mw W n ^ 2 := by
      unfold Mw
      have : (U W n).card ≤ (U W n).card ^ 2 := Nat.le_self_pow (by norm_num) _
      exact_mod_cast this
    exact mul_nonneg (by linarith) (by positivity)
  have sD : Summable fun n => ((Mw W n) ^ 2 - Mw W n) * ρ ^ (2 * n) := by
    simpa [sub_mul] using sM2.sub sM
  have hsplit : ∑' n, (Mw W n) ^ 2 * ρ ^ (2 * n) =
      ∑' n, Mw W n * ρ ^ (2 * n) + ∑' n, ((Mw W n) ^ 2 - Mw W n) * ρ ^ (2 * n) := by
    rw [← Summable.tsum_add sM sD]
    refine tsum_congr fun n => ?_; ring
  rw [hsplit, hM.tsum_eq]
  have hpart : 2 * PiY ρ W Y ≤ ∑' n, ((Mw W n) ^ 2 - Mw W n) * ρ ^ (2 * n) := by
    refine le_trans ?_ (Summable.sum_le_tsum (range (Y + W)) (fun n _ => hD n) sD)
    rw [PiY_eq, mul_sum]
    refine sum_le_sum fun n _ => ?_
    set X := (PY W Y).filter fun p => p.2 ≤ n ∧ n < p.1 + W
    have hX : ∀ p ∈ X, p.1 < p.2 ∧ p.2 ≤ n ∧ n < p.1 + W ∧ p.1 ∈ A ∧ p.2 ∈ A := by
      intro p hp
      simp only [X, PY, mem_filter, mem_product, mem_S] at hp
      exact ⟨hp.1.2.1, hp.2.1, hp.2.2, hp.1.1.1.2, hp.1.1.2.2⟩
    have := two_pairs_le W n X hX
    have h : 2 * (X.card : ℝ) + Mw W n ≤ Mw W n ^ 2 := by unfold Mw; exact_mod_cast this
    have : 0 ≤ ρ ^ (2 * n) := by positivity
    nlinarith
  linarith

end Rosen954.Cluster

namespace Rosen954.Cluster


lemma integral_exp_int (k : ℤ) :
    ∫ θ in (-π)..π, Complex.exp (k * θ * I) = if k = 0 then 2 * π else 0 := by
  split_ifs with hk
  · subst hk; simp; ring
  · have hc : ((k : ℂ) * I) ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have : ∀ θ : ℝ, Complex.exp (k * θ * I) = Complex.exp (((k : ℂ) * I) * θ) := fun θ => by ring_nf
    simp_rw [this]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((k : ℂ) * I * π) = Complex.exp ((k : ℂ) * I * ((-π : ℝ) : ℂ)) := by
      have a1 : (k : ℂ) * I * π = (k * π : ℝ) * I := by push_cast; ring
      have a2 : (k : ℂ) * I * ((-π : ℝ) : ℂ) = ((-(k * π)) : ℝ) * I := by push_cast; ring
      rw [a1, a2, Complex.exp_mul_I, Complex.exp_mul_I]
      have hs : Real.sin (k * π) = 0 := Real.sin_int_mul_pi k
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      rw [← Complex.ofReal_sin, hs]; simp
    rw [h1]; simp



/-- Power series on the unit circle with coefficients `c`. -/
noncomputable def ps (c : ℕ → ℂ) (θ : ℝ) : ℂ := ∑' n : ℕ, c n * Complex.exp (n * θ * I)

lemma norm_exp_mul_I (x : ℝ) : ‖Complex.exp (x * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma ps_term_bound (c : ℕ → ℂ) (n : ℕ) (θ : ℝ) : ‖c n * Complex.exp (n * θ * I)‖ = ‖c n‖ := by
  have : ((n : ℂ) * θ * I) = ((n * θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [norm_mul, this, norm_exp_mul_I, mul_one]

lemma continuous_ps {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖) : Continuous (ps c) := by
  unfold ps
  refine continuous_tsum (fun n => ?_) hc (fun n θ => (ps_term_bound c n θ).le)
  fun_prop

/-- Parseval for absolutely summable coefficients. -/
theorem parseval {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖) :
    (2 * π)⁻¹ * ∫ θ in (-π)..π, ‖ps c θ‖ ^ 2 = ∑' n, ‖c n‖ ^ 2 := by
  set F : ℕ × ℕ → ℝ → ℂ := fun p θ =>
    (c p.1 * (starRingEnd ℂ) (c p.2)) * Complex.exp (((p.1 : ℤ) - p.2 : ℤ) * θ * I) with hF
  have hpt : ∀ θ : ℝ, ((‖ps c θ‖ ^ 2 : ℝ) : ℂ) = ∑' p : ℕ × ℕ, F p θ := by
    intro θ
    have h1 : ((‖ps c θ‖ ^ 2 : ℝ) : ℂ) = ps c θ * (starRingEnd ℂ) (ps c θ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    have hconj : (starRingEnd ℂ) (ps c θ) = ∑' n : ℕ, (starRingEnd ℂ) (c n) * Complex.exp (-(n * θ) * I) := by
      unfold ps
      rw [Complex.conj_tsum]
      refine tsum_congr fun n => ?_
      rw [map_mul, ← Complex.exp_conj]; congr 2; simp [Complex.conj_ofReal]
    rw [hconj]
    have s1 : Summable fun n : ℕ => ‖c n * Complex.exp (n * θ * I)‖ := by
      exact hc.congr fun n => (ps_term_bound c n θ).symm
    have s2 : Summable fun n : ℕ => ‖(starRingEnd ℂ) (c n) * Complex.exp (-(n * θ) * I)‖ := by
      refine hc.congr fun n => ?_
      have : (-(n : ℂ) * θ * I) = ((-(n * θ) : ℝ) : ℂ) * I := by push_cast; ring
      rw [norm_mul, Complex.norm_conj, show (-(n * θ : ℂ) * I) = ((-(n * θ) : ℝ) : ℂ) * I by push_cast; ring, norm_exp_mul_I, mul_one]
    unfold ps
    rw [tsum_mul_tsum_of_summable_norm s1 s2]
    refine tsum_congr fun p => ?_
    simp only [hF]
    have : Complex.exp (((p.1 : ℤ) - p.2 : ℤ) * θ * I) = Complex.exp (p.1 * θ * I) * Complex.exp (-(p.2 * θ) * I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this]; ring
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  have hcont : ∀ p : ℕ × ℕ, Continuous (F p) := fun p => by simp only [hF]; fun_prop
  have hint : ∀ p : ℕ × ℕ, Integrable (F p) (volume.restrict (Set.Ioc (-π) π)) :=
    fun p => (hcont p).integrableOn_Ioc
  have hnormF : ∀ p : ℕ × ℕ, ∀ θ, ‖F p θ‖ = ‖c p.1‖ * ‖c p.2‖ := by
    intro p θ
    simp only [hF]
    rw [norm_mul, norm_mul, Complex.norm_conj,
      show (((p.1 : ℤ) - p.2 : ℤ) * θ * I : ℂ) = ((((p.1 : ℤ) - p.2 : ℤ) * θ : ℝ) : ℂ) * I by push_cast; ring,
      norm_exp_mul_I, mul_one]
  have hsum : Summable fun p : ℕ × ℕ => ∫ θ in Set.Ioc (-π) π, ‖F p θ‖ := by
    have : ∀ p : ℕ × ℕ, ∫ θ in Set.Ioc (-π) π, ‖F p θ‖ = 2 * π * (‖c p.1‖ * ‖c p.2‖) := by
      intro p
      simp only [hnormF, setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul]
      ring_nf
    simp_rw [this]
    exact (summable_mul_of_summable_norm (f := fun n => ‖c n‖) (g := fun n => ‖c n‖)
      (by simpa using hc) (by simpa using hc)).mul_left _
  have h2 := integral_tsum_of_summable_integral_norm hint hsum
  have hval : ∀ p : ℕ × ℕ, ∫ θ in Set.Ioc (-π) π, F p θ =
      if p.1 = p.2 then ((2 * π * ‖c p.1‖ ^ 2 : ℝ) : ℂ) else 0 := by
    intro p
    simp only [hF]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hle, integral_exp_int]
    by_cases h : p.1 = p.2
    · have : ((p.1 : ℤ) - p.2 : ℤ) = 0 := by simp [h]
      rw [if_pos this, if_pos h, ← h]
      have : c p.1 * (starRingEnd ℂ) (c p.1) = ((‖c p.1‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [this]; push_cast; ring
    · have : ((p.1 : ℤ) - p.2 : ℤ) ≠ 0 := by simpa [sub_eq_zero] using h
      rw [if_neg this, if_neg h]; simp
  have h3 : ∑' p : ℕ × ℕ, ∫ θ in Set.Ioc (-π) π, F p θ = ((2 * π * ∑' n, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hval]
    set g : ℕ × ℕ → ℂ := fun p => if p.1 = p.2 then ((2 * π * ‖c p.1‖ ^ 2 : ℝ) : ℂ) else 0 with hg
    have hinj : Function.Injective (fun n : ℕ => (n, n)) := fun a b h => by simpa using h
    have := hinj.tsum_eq (f := g) (by
      intro p hp
      refine ⟨p.1, ?_⟩
      by_contra hne
      apply hp
      have : p.1 ≠ p.2 := fun h => hne (Prod.ext rfl h)
      simp [hg, this])
    rw [← this]
    simp only [hg, if_true]
    rw [← Complex.ofReal_tsum, tsum_mul_left]
  have h4 : ((∫ θ in (-π)..π, ‖ps c θ‖ ^ 2 : ℝ) : ℂ) = ((2 * π * ∑' n, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hpt]
    rw [intervalIntegral.integral_of_le hle, ← h2, h3]
  have h5 := Complex.ofReal_injective h4
  rw [h5]
  have : (2 * π) ≠ 0 := by positivity
  field_simp



/-- `S(z) = 1 + z + ... + z^(W-1)`. -/
noncomputable def Sf (W : ℕ) (z : ℂ) : ℂ := ∑ j ∈ range W, z ^ j

/-- Coefficients of `(1 - z^W) H(z)`. -/
noncomputable def Esh (W u : ℕ) : ℝ := if W ≤ u then E (u - W) else 0

lemma Esh_nonneg (W u : ℕ) : 0 ≤ Esh W u := by
  unfold Esh; split_ifs; exact E_nonneg _; exact le_rfl

lemma Esh_le (W u : ℕ) : Esh W u ≤ ((u : ℝ) + 1) ^ 2 := by
  unfold Esh; split_ifs with h
  · refine (E_le _).trans ?_
    have : ((u - W : ℕ) : ℝ) ≤ u := by exact_mod_cast Nat.sub_le u W
    have h0 : (0 : ℝ) ≤ ((u - W : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · positivity

lemma FS_hasSum {z : ℂ} (hz : ‖z‖ < 1) (W : ℕ) :
    HasSum (fun n => (Mw W n : ℂ) * z ^ n) (Ff z * Sf W z) := by
  have sf := summable_Ff hz
  have hsupp : ∀ l ∉ range W, ((if l < W then (1 : ℝ) else 0 : ℝ) : ℂ) * z ^ l = 0 := by
    intro l hl; rw [mem_range] at hl; simp [hl]
  have sgn : Summable fun l : ℕ => ‖((if l < W then (1 : ℝ) else 0 : ℝ) : ℂ) * z ^ l‖ :=
    (summable_of_ne_finset_zero (s := range W) hsupp).norm
  have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm sf sgn
  have e : ∀ n, ∑ kl ∈ antidiagonal n, (fA kl.1 : ℂ) * z ^ kl.1 *
      (((if kl.2 < W then (1 : ℝ) else 0 : ℝ) : ℂ) * z ^ kl.2) = (Mw W n : ℂ) * z ^ n := by
    intro n
    rw [← Mw_eq]; push_cast; rw [sum_mul]
    refine sum_congr rfl fun kl hkl => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]; ring
  simp_rw [e] at hprod
  have hs : ∑' l : ℕ, ((if l < W then (1 : ℝ) else 0 : ℝ) : ℂ) * z ^ l = Sf W z := by
    rw [tsum_eq_sum hsupp, Sf]
    refine sum_congr rfl fun l hl => ?_
    rw [mem_range] at hl; simp [hl]
  rw [hs] at hprod
  have hsn := summable_norm_sum_mul_antidiagonal_of_summable_norm sf sgn
  simp_rw [e] at hsn
  rw [Ff, hprod]
  exact hsn.of_norm.hasSum

lemma Delta_hasSum {z : ℂ} (hz : ‖z‖ < 1) (W : ℕ) :
    HasSum (fun u => ((E u - Esh W u : ℝ) : ℂ) * z ^ u) ((1 - z ^ W) * Hf z) := by
  have hH : HasSum (fun n => (E n : ℂ) * z ^ n) (Hf z) := (summable_Hf hz).of_norm.hasSum
  have hshift : HasSum (fun n => (Esh W (n + W) : ℂ) * z ^ (n + W)) (z ^ W * Hf z) := by
    have e : (fun n => (Esh W (n + W) : ℂ) * z ^ (n + W)) = fun n => z ^ W * ((E n : ℂ) * z ^ n) := by
      funext n
      simp only [Esh, le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel]
      ring
    rw [e]; exact hH.mul_left (z ^ W)
  have h2 : HasSum (fun u => (Esh W u : ℂ) * z ^ u) (z ^ W * Hf z) := by
    have := (hasSum_nat_add_iff (f := fun u => (Esh W u : ℂ) * z ^ u) (g := z ^ W * Hf z) W).mp hshift
    have h0 : ∑ i ∈ range W, (Esh W i : ℂ) * z ^ i = 0 :=
      sum_eq_zero fun i hi => by rw [mem_range] at hi; simp [Esh, not_le.mpr hi]
    rwa [h0, add_zero] at this
  have e1 : (fun u => ((E u - Esh W u : ℝ) : ℂ) * z ^ u) =
      fun u => (E u : ℂ) * z ^ u - (Esh W u : ℂ) * z ^ u := funext fun u => by push_cast; ring
  rw [e1, show (1 - z ^ W) * Hf z = Hf z - z ^ W * Hf z by ring]
  exact hH.sub h2

lemma ident_S {z : ℂ} (hz : ‖z‖ < 1) (W : ℕ) :
    Sf W z * Ff z ^ 2 = Sf W z * (2 / (1 - z) - Ff (z ^ 2)) + 2 * ((1 - z ^ W) * Hf z) := by
  have hz1 : (1 - z) ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz
  have h := ident hz
  have hS : (1 - z) * Sf W z = 1 - z ^ W := mul_neg_geom_sum z W
  rw [← hS]
  have : Ff z ^ 2 = 2 * (1 - z) * Hf z + 2 / (1 - z) - Ff (z ^ 2) := by rw [← h]; ring
  rw [this]; ring

lemma norm_Ff_sq_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {z : ℂ} (hz : ‖z‖ = ρ) :
    ‖Ff (z ^ 2)‖ ≤ fr ρ := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow, hz]; nlinarith
  have hn : ∀ n : ℕ, ‖(fA n : ℂ) * (z ^ 2) ^ n‖ = fA n * ρ ^ (2 * n) := by
    intro n
    rw [norm_mul, norm_pow, norm_pow, hz, Complex.norm_real, Real.norm_of_nonneg (fA_nonneg n), ← pow_mul]
  unfold Ff fr
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · exact summable_Ff (z := z ^ 2) hz2
  · exact tsum_congr hn


/-- The point `ρ e^{iθ}` on the circle of radius `ρ`. -/
noncomputable def zc (ρ θ : ℝ) : ℂ := (ρ : ℂ) * Complex.exp (θ * I)

lemma norm_zc {ρ : ℝ} (h0 : 0 < ρ) (θ : ℝ) : ‖zc ρ θ‖ = ρ := by
  rw [zc, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg h0.le, mul_one]

lemma ps_eq (a : ℕ → ℂ) (ρ θ : ℝ) :
    ps (fun n => a n * (ρ : ℂ) ^ n) θ = ∑' n, a n * zc ρ θ ^ n := by
  unfold ps
  refine tsum_congr fun n => ?_
  rw [zc, mul_pow, ← Complex.exp_nat_mul]
  ring_nf

/-- Normalised circle integral of `|S|² · 2/|1-z|` over `|z| = ρ`. -/
noncomputable def T1 (ρ : ℝ) (W : ℕ) : ℝ :=
  (2 * π)⁻¹ * ∫ θ in (-π)..π, ‖Sf W (zc ρ θ)‖ ^ 2 * (2 / ‖1 - zc ρ θ‖)

lemma one_sub_zc_ne {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (θ : ℝ) : (1 : ℂ) - zc ρ θ ≠ 0 := by
  intro h
  have : zc ρ θ = 1 := by linear_combination -h
  have := norm_zc h0 θ
  simp_all


lemma norm_coeff {ρ : ℝ} (h0 : 0 < ρ) (a : ℝ) (n : ℕ) : ‖(a : ℂ) * (ρ : ℂ) ^ n‖ = |a| * ρ ^ n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0.le, Real.norm_eq_abs]

lemma norm_coeff_sq {ρ : ℝ} (h0 : 0 < ρ) (a : ℝ) (n : ℕ) :
    ‖(a : ℂ) * (ρ : ℂ) ^ n‖ ^ 2 = a ^ 2 * ρ ^ (2 * n) := by
  rw [norm_coeff h0, mul_pow, sq_abs, ← pow_mul, mul_comm n 2]

lemma sum_cM {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) :
    Summable fun n => ‖(Mw W n : ℂ) * (ρ : ℂ) ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (by
    simpa using summable_poly 1 h0 h1)
  rw [norm_coeff h0, abs_of_nonneg (Mw_nonneg W n)]
  simpa using mul_le_mul_of_nonneg_right (Mw_le W n) (by positivity : 0 ≤ ρ ^ n)

lemma sum_cD {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) :
    Summable fun u => ‖((E u - Esh W u : ℝ) : ℂ) * (ρ : ℂ) ^ u‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) (summable_poly 2 h0 h1)
  rw [norm_coeff h0]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [abs_le]
  constructor
  · linarith [E_nonneg n, Esh_le W n]
  · linarith [E_le n, Esh_nonneg W n]

lemma cS_supp (ρ : ℝ) (W : ℕ) :
    ∀ n ∉ range W, ((if n < W then (1 : ℝ) else 0 : ℝ) : ℂ) * (ρ : ℂ) ^ n = 0 := by
  intro n hn; rw [mem_range] at hn; simp [hn]

lemma sum_cS (ρ : ℝ) (W : ℕ) :
    Summable fun n => ‖((if n < W then (1 : ℝ) else 0 : ℝ) : ℂ) * (ρ : ℂ) ^ n‖ :=
  (summable_of_ne_finset_zero (s := range W) (cS_supp ρ W)).norm

lemma ps_cM {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) (θ : ℝ) :
    ps (fun n => (Mw W n : ℂ) * (ρ : ℂ) ^ n) θ = Ff (zc ρ θ) * Sf W (zc ρ θ) := by
  rw [ps_eq (fun n => (Mw W n : ℂ))]
  exact (FS_hasSum (by rw [norm_zc h0]; exact h1) W).tsum_eq

lemma ps_cD {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) (θ : ℝ) :
    ps (fun u => ((E u - Esh W u : ℝ) : ℂ) * (ρ : ℂ) ^ u) θ = (1 - zc ρ θ ^ W) * Hf (zc ρ θ) := by
  rw [ps_eq (fun n => ((E n - Esh W n : ℝ) : ℂ))]
  exact (Delta_hasSum (by rw [norm_zc h0]; exact h1) W).tsum_eq

lemma ps_cS (ρ : ℝ) (W : ℕ) (θ : ℝ) :
    ps (fun n => ((if n < W then (1 : ℝ) else 0 : ℝ) : ℂ) * (ρ : ℂ) ^ n) θ = Sf W (zc ρ θ) := by
  rw [ps_eq (fun n => ((if n < W then (1 : ℝ) else 0 : ℝ) : ℂ)), tsum_eq_sum (s := range W)
    (by intro n hn; rw [mem_range] at hn; simp [hn]), Sf]
  refine sum_congr rfl fun n hn => ?_
  rw [mem_range] at hn; simp [hn]


lemma pt_ineq {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : ‖z‖ = ρ) :
    ‖Ff z * Sf W z‖ ^ 2 ≤ ‖Sf W z‖ ^ 2 * (2 / ‖1 - z‖) + (fr ρ + t) * ‖Sf W z‖ ^ 2
      + t⁻¹ * ‖(1 - z ^ W) * Hf z‖ ^ 2 := by
  have hz1 : ‖z‖ < 1 := by rw [hz]; exact h1
  have hS := ident_S hz1 W
  set S := ‖Sf W z‖ with hSdef
  set Fn := ‖Ff z‖ with hFn
  set D := ‖(1 - z ^ W) * Hf z‖ with hD
  have hS0 : 0 ≤ S := norm_nonneg _
  have h1' : S * Fn ^ 2 ≤ S * (2 / ‖1 - z‖ + fr ρ) + 2 * D := by
    have := congrArg norm hS
    rw [norm_mul, norm_pow] at this
    have h : S * Fn ^ 2 = ‖Sf W z * (2 / (1 - z) - Ff (z ^ 2)) + 2 * ((1 - z ^ W) * Hf z)‖ := this
    rw [h]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_ofNat]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hS0) le_rfl
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
    exact add_le_add le_rfl (norm_Ff_sq_le h0 h1 hz)
  have h2 : 2 * S * D ≤ t * S ^ 2 + t⁻¹ * D ^ 2 := by
    have : 0 ≤ (t * S - D) ^ 2 := sq_nonneg _
    have e : t * S ^ 2 + t⁻¹ * D ^ 2 - 2 * S * D = t⁻¹ * (t * S - D) ^ 2 := by
      field_simp; ring
    have : 0 ≤ t⁻¹ * (t * S - D) ^ 2 := by positivity
    linarith
  rw [norm_mul, mul_pow]
  have h3 := mul_le_mul_of_nonneg_left h1' hS0
  nlinarith [h3, h2]


lemma avg_ineq {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑' n, Mw W n ^ 2 * ρ ^ (2 * n) ≤ T1 ρ W + (fr ρ + t) * w ρ W +
      t⁻¹ * ∑' u, (E u - Esh W u) ^ 2 * ρ ^ (2 * u) := by
  have PM := parseval (sum_cM h0 h1 W)
  have PS := parseval (sum_cS ρ W)
  have PD := parseval (sum_cD h0 h1 W)
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  have hcM : Continuous fun θ => Ff (zc ρ θ) * Sf W (zc ρ θ) := by
    have := continuous_ps (sum_cM h0 h1 W)
    rwa [show ps (fun n => (Mw W n : ℂ) * (ρ : ℂ) ^ n) = fun θ => Ff (zc ρ θ) * Sf W (zc ρ θ) from
      funext (ps_cM h0 h1 W)] at this
  have hcS : Continuous fun θ => Sf W (zc ρ θ) := by
    have := continuous_ps (sum_cS ρ W)
    rwa [show ps (fun n => ((if n < W then (1 : ℝ) else 0 : ℝ) : ℂ) * (ρ : ℂ) ^ n) =
      fun θ => Sf W (zc ρ θ) from funext (ps_cS ρ W)] at this
  have hcD : Continuous fun θ => (1 - zc ρ θ ^ W) * Hf (zc ρ θ) := by
    have := continuous_ps (sum_cD h0 h1 W)
    rwa [show ps (fun u => ((E u - Esh W u : ℝ) : ℂ) * (ρ : ℂ) ^ u) =
      fun θ => (1 - zc ρ θ ^ W) * Hf (zc ρ θ) from funext (ps_cD h0 h1 W)] at this
  simp_rw [norm_coeff_sq h0] at PM PD
  have PS' : (2 * π)⁻¹ * ∫ θ in (-π)..π, ‖ps (fun n => ((if n < W then (1 : ℝ) else 0 : ℝ) : ℂ) *
      (ρ : ℂ) ^ n) θ‖ ^ 2 = w ρ W := by
    rw [PS, tsum_eq_sum (s := range W)]
    · rw [w]; refine sum_congr rfl fun n hn => ?_
      rw [mem_range] at hn
      rw [norm_coeff_sq h0]; simp [hn]
    · intro n hn; rw [mem_range] at hn; simp [hn]
  simp_rw [ps_cS] at PS'
  simp_rw [ps_cM h0 h1] at PM
  simp_rw [ps_cD h0 h1] at PD
  set g1 : ℝ → ℝ := fun θ => ‖Sf W (zc ρ θ)‖ ^ 2 * (2 / ‖1 - zc ρ θ‖) with hg1
  have hzc : Continuous (zc ρ) := by unfold zc; fun_prop
  have hg1c : Continuous g1 :=
    (hcS.norm.pow 2).mul (continuous_const.div (continuous_const.sub hzc).norm
      fun θ => norm_ne_zero_iff.mpr (one_sub_zc_ne h0 h1 θ))
  have hpt : ∀ θ ∈ Set.Icc (-π) π, ‖Ff (zc ρ θ) * Sf W (zc ρ θ)‖ ^ 2 ≤
      g1 θ + (fr ρ + t) * ‖Sf W (zc ρ θ)‖ ^ 2 + t⁻¹ * ‖(1 - zc ρ θ ^ W) * Hf (zc ρ θ)‖ ^ 2 :=
    fun θ _ => pt_ineq h0 h1 W ht (norm_zc h0 θ)
  have c0 : Continuous fun θ => ‖Ff (zc ρ θ) * Sf W (zc ρ θ)‖ ^ 2 := hcM.norm.pow 2
  have c1 : Continuous fun θ => ‖Sf W (zc ρ θ)‖ ^ 2 := hcS.norm.pow 2
  have c2 : Continuous fun θ => ‖(1 - zc ρ θ ^ W) * Hf (zc ρ θ)‖ ^ 2 := hcD.norm.pow 2
  have cr : Continuous fun θ => g1 θ + (fr ρ + t) * ‖Sf W (zc ρ θ)‖ ^ 2 +
      t⁻¹ * ‖(1 - zc ρ θ ^ W) * Hf (zc ρ θ)‖ ^ 2 :=
    (hg1c.add (continuous_const.mul c1)).add (continuous_const.mul c2)
  have hint := intervalIntegral.integral_mono_on hle (c0.intervalIntegrable (μ := volume) _ _)
    (cr.intervalIntegrable (μ := volume) _ _) hpt
  have i1 : IntervalIntegrable g1 volume (-π) π := hg1c.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun θ => (fr ρ + t) * ‖Sf W (zc ρ θ)‖ ^ 2) volume (-π) π :=
    (continuous_const.mul c1).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun θ => t⁻¹ * ‖(1 - zc ρ θ ^ W) * Hf (zc ρ θ)‖ ^ 2) volume (-π) π :=
    (continuous_const.mul c2).intervalIntegrable _ _
  have e : ∫ θ in (-π)..π, (g1 θ + (fr ρ + t) * ‖Sf W (zc ρ θ)‖ ^ 2 +
      t⁻¹ * ‖(1 - zc ρ θ ^ W) * Hf (zc ρ θ)‖ ^ 2) =
      (∫ θ in (-π)..π, g1 θ) + (fr ρ + t) * (∫ θ in (-π)..π, ‖Sf W (zc ρ θ)‖ ^ 2) +
      t⁻¹ * (∫ θ in (-π)..π, ‖(1 - zc ρ θ ^ W) * Hf (zc ρ θ)‖ ^ 2) := by
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [e] at hint
  have hpi : 0 < (2 * π)⁻¹ := by positivity
  have := mul_le_mul_of_nonneg_left hint hpi.le
  rw [← PM, T1]
  have hT : (2 * π)⁻¹ * ((∫ θ in (-π)..π, g1 θ) + (fr ρ + t) * (∫ θ in (-π)..π, ‖Sf W (zc ρ θ)‖ ^ 2) +
      t⁻¹ * (∫ θ in (-π)..π, ‖(1 - zc ρ θ ^ W) * Hf (zc ρ θ)‖ ^ 2)) =
      (2 * π)⁻¹ * (∫ θ in (-π)..π, g1 θ) + (fr ρ + t) * ((2 * π)⁻¹ * ∫ θ in (-π)..π, ‖Sf W (zc ρ θ)‖ ^ 2) +
      t⁻¹ * ((2 * π)⁻¹ * ∫ θ in (-π)..π, ‖(1 - zc ρ θ ^ W) * Hf (zc ρ θ)‖ ^ 2) := by ring
  rw [hT, PS', PD] at this
  exact this


lemma summable_Esq {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) :
    Summable fun u => E u ^ 2 * ρ ^ (2 * u) := by
  refine Summable.of_nonneg_of_le (fun n => by have := E_nonneg n; positivity) (fun n => ?_)
    (summable_poly 4 (r := ρ ^ 2) (by positivity) (by nlinarith))
  rw [pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc E n ^ 2 ≤ (((n : ℝ) + 1) ^ 2) ^ 2 := pow_le_pow_left₀ (E_nonneg n) (E_le n) 2
    _ = ((n : ℝ) + 1) ^ 4 := by ring

lemma D_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) :
    ∑' u, (E u - Esh W u) ^ 2 * ρ ^ (2 * u) ≤ 2 * ∑' u, E u ^ 2 * ρ ^ (2 * u) := by
  have sQ := summable_Esq h0 h1
  have hsh : HasSum (fun u => Esh W u ^ 2 * ρ ^ (2 * u)) (ρ ^ (2 * W) * ∑' u, E u ^ 2 * ρ ^ (2 * u)) := by
    have hshift : HasSum (fun n => Esh W (n + W) ^ 2 * ρ ^ (2 * (n + W)))
        (ρ ^ (2 * W) * ∑' u, E u ^ 2 * ρ ^ (2 * u)) := by
      have e : (fun n => Esh W (n + W) ^ 2 * ρ ^ (2 * (n + W))) =
          fun n => ρ ^ (2 * W) * (E n ^ 2 * ρ ^ (2 * n)) := by
        funext n
        simp only [Esh, le_add_iff_nonneg_left, zero_le, if_true, Nat.add_sub_cancel]
        ring
      rw [e]; exact sQ.hasSum.mul_left _
    have := (hasSum_nat_add_iff (f := fun u => Esh W u ^ 2 * ρ ^ (2 * u)) W).mp hshift
    have h0' : ∑ i ∈ range W, Esh W i ^ 2 * ρ ^ (2 * i) = 0 :=
      sum_eq_zero fun i hi => by rw [mem_range] at hi; simp [Esh, not_le.mpr hi]
    rwa [h0', add_zero] at this
  have hQ0 : 0 ≤ ∑' u, E u ^ 2 * ρ ^ (2 * u) := tsum_nonneg fun n => by have := E_nonneg n; positivity
  have hle : ∀ u, (E u - Esh W u) ^ 2 * ρ ^ (2 * u) ≤ E u ^ 2 * ρ ^ (2 * u) + Esh W u ^ 2 * ρ ^ (2 * u) := by
    intro u
    have := mul_nonneg (E_nonneg u) (Esh_nonneg W u)
    have h : 0 ≤ ρ ^ (2 * u) := by positivity
    nlinarith
  have sD : Summable fun u => (E u - Esh W u) ^ 2 * ρ ^ (2 * u) :=
    Summable.of_nonneg_of_le (fun n => by positivity) hle (sQ.add hsh.summable)
  calc ∑' u, (E u - Esh W u) ^ 2 * ρ ^ (2 * u)
      ≤ ∑' u, (E u ^ 2 * ρ ^ (2 * u) + Esh W u ^ 2 * ρ ^ (2 * u)) :=
        Summable.tsum_le_tsum hle sD (sQ.add hsh.summable)
    _ = _ + _ := Summable.tsum_add sQ hsh.summable
    _ ≤ 2 * ∑' u, E u ^ 2 * ρ ^ (2 * u) := by
      rw [hsh.tsum_eq]
      have : ρ ^ (2 * W) ≤ 1 := pow_le_one₀ h0.le h1.le
      nlinarith

lemma opt_ineq {a b X : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (h : ∀ t : ℝ, 0 < t → X ≤ t * a + t⁻¹ * b) :
    X ≤ 2 * √(a * b) := by
  by_contra hcon0
  have hcon := not_le.mp hcon0
  have hs0 : 0 ≤ √(a * b) := Real.sqrt_nonneg _
  have hs : √(a * b) ^ 2 = a * b := Real.sq_sqrt (by positivity)
  have hX : 0 < X := by linarith
  have := h (X / (2 * a)) (by positivity)
  have e : X / (2 * a) * a + (X / (2 * a))⁻¹ * b = X / 2 + 2 * a * b / X := by
    field_simp
  rw [e] at this
  have h4 : 4 * (a * b) < X ^ 2 := by nlinarith
  have : 2 * a * b / X < X / 2 := by
    rw [div_lt_div_iff₀ hX (by norm_num)]; nlinarith
  linarith

/-- **Theorem A, steps 1 to 3.** -/
theorem cluster_bound {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {W : ℕ} (hW : 1 ≤ W) (Y : ℕ) :
    ∑ p ∈ (S Y ×ˢ S Y).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < W),
        ρ ^ (2 * p.2) * w ρ (W - (p.2 - p.1)) ≤
      (1 / 2) * T1 ρ W + √(2 * w ρ W) * √(∑' u, E u ^ 2 * ρ ^ (2 * u)) := by
  have hwpos : 0 < w ρ W := by
    unfold w
    exact sum_pos (fun j _ => by positivity) ⟨0, mem_range.mpr hW⟩
  have hQ0 : 0 ≤ ∑' u, E u ^ 2 * ρ ^ (2 * u) := tsum_nonneg fun n => by have := E_nonneg n; positivity
  have key : 2 * PiY ρ W Y - T1 ρ W ≤ 2 * √(w ρ W * (2 * ∑' u, E u ^ 2 * ρ ^ (2 * u))) := by
    refine opt_ineq hwpos (by positivity) fun t ht => ?_
    have h2 := LB h0 h1 W Y
    have h3 := avg_ineq h0 h1 W ht
    have h4 := D_le h0 h1 W
    have h5 : t⁻¹ * ∑' u, (E u - Esh W u) ^ 2 * ρ ^ (2 * u) ≤ t⁻¹ * (2 * ∑' u, E u ^ 2 * ρ ^ (2 * u)) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    nlinarith
  have e : √(w ρ W * (2 * ∑' u, E u ^ 2 * ρ ^ (2 * u))) =
      √(2 * w ρ W) * √(∑' u, E u ^ 2 * ρ ^ (2 * u)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  rw [e] at key
  change PiY ρ W Y ≤ _
  linarith

lemma norm_sq_one_sub (ρ θ : ℝ) :
    ‖(1 : ℂ) - zc ρ θ‖ ^ 2 = (1 - ρ) ^ 2 + 4 * ρ * Real.sin (θ / 2) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [zc, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, zero_sub]
  have h1 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul']; congr 1; ring
  have h2 := Real.sin_sq_add_cos_sq θ
  have h3 := Real.sin_sq_add_cos_sq (θ / 2)
  have key : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by linarith
  linear_combination ρ ^ 2 * h2 + (-2 * ρ) * key

lemma norm_one_sub_ge_a {ρ : ℝ} (h0 : 0 < ρ) (θ : ℝ) : 1 - ρ ≤ ‖(1 : ℂ) - zc ρ θ‖ := by
  have := norm_sub_norm_le (1 : ℂ) (zc ρ θ)
  rw [norm_zc h0] at this; simpa using this

lemma norm_one_sub_ge_c {ρ : ℝ} (h0 : 0 < ρ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ π) :
    2 * √ρ / π * θ ≤ ‖(1 : ℂ) - zc ρ θ‖ := by
  have hsin : θ / π ≤ Real.sin (θ / 2) := by
    have := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
    have e : 2 / π * (θ / 2) = θ / π := by field_simp
    rwa [e] at this
  have hsq : (2 * √ρ / π * θ) ^ 2 ≤ ‖(1 : ℂ) - zc ρ θ‖ ^ 2 := by
    rw [norm_sq_one_sub]
    have e : (2 * √ρ / π * θ) ^ 2 = 4 * ρ * (θ / π) ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt h0.le]; field_simp; ring
    rw [e]
    have : (θ / π) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := pow_le_pow_left₀ (by positivity) hsin 2
    nlinarith [sq_nonneg (1 - ρ)]
  exact le_of_sq_le_sq hsq (norm_nonneg _) |>.trans le_rfl

lemma norm_Sf_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) (θ : ℝ) : ‖Sf W (zc ρ θ)‖ ≤ W := by
  unfold Sf
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ range W, ‖zc ρ θ ^ j‖ ≤ 1 := fun j _ => by
    rw [norm_pow, norm_zc h0]; exact pow_le_one₀ h0.le h1.le
  simpa using sum_le_sum this

lemma norm_Sf_mul_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) (θ : ℝ) :
    ‖Sf W (zc ρ θ)‖ * ‖(1 : ℂ) - zc ρ θ‖ ≤ 2 := by
  rw [← norm_mul, mul_comm, show (1 - zc ρ θ) * Sf W (zc ρ θ) = 1 - zc ρ θ ^ W from mul_neg_geom_sum _ W]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow, norm_zc h0]
  have : ρ ^ W ≤ 1 := pow_le_one₀ h0.le h1.le
  linarith


/-- The integrand of `T1`. -/
noncomputable def gI (ρ : ℝ) (W : ℕ) (θ : ℝ) : ℝ := ‖Sf W (zc ρ θ)‖ ^ 2 * (2 / ‖(1 : ℂ) - zc ρ θ‖)

lemma gI_le_h {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ π) :
    gI ρ W θ ≤ 2 * (W : ℝ) ^ 2 / max (1 - ρ) (2 * √ρ / π * θ) := by
  have hu : max (1 - ρ) (2 * √ρ / π * θ) ≤ ‖(1 : ℂ) - zc ρ θ‖ :=
    max_le (norm_one_sub_ge_a h0 θ) (norm_one_sub_ge_c h0 hθ0 hθ)
  have hm : 0 < max (1 - ρ) (2 * √ρ / π * θ) := lt_max_of_lt_left (by linarith)
  have hS := norm_Sf_le h0 h1 W θ
  have hS0 := norm_nonneg (Sf W (zc ρ θ))
  unfold gI
  calc ‖Sf W (zc ρ θ)‖ ^ 2 * (2 / ‖(1 : ℂ) - zc ρ θ‖)
      ≤ (W : ℝ) ^ 2 * (2 / max (1 - ρ) (2 * √ρ / π * θ)) := by
        gcongr
    _ = _ := by ring

lemma gI_le_tail {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ π) :
    gI ρ W θ ≤ 8 / (2 * √ρ / π * θ) ^ 3 := by
  have hc : 0 < 2 * √ρ / π * θ := by positivity
  have hu := norm_one_sub_ge_c h0 hθ0.le hθ
  have hu0 : 0 < ‖(1 : ℂ) - zc ρ θ‖ := hc.trans_le hu
  have hS := norm_Sf_mul_le h0 h1 W θ
  have hS0 := norm_nonneg (Sf W (zc ρ θ))
  unfold gI
  set s := ‖Sf W (zc ρ θ)‖
  set u := ‖(1 : ℂ) - zc ρ θ‖
  calc s ^ 2 * (2 / u) = 2 * (s * u) ^ 2 / u ^ 3 := by field_simp
    _ ≤ 2 * 2 ^ 2 / u ^ 3 := by gcongr
    _ = 8 / u ^ 3 := by norm_num
    _ ≤ 8 / (2 * √ρ / π * θ) ^ 3 := by gcongr


lemma int_tail {c θ0 : ℝ} (hc : 0 < c) (hθ0 : 0 < θ0) {T : ℝ} (hT : θ0 ≤ T) :
    ∫ θ in θ0..T, 8 / (c * θ) ^ 3 ≤ 4 / (c ^ 3 * θ0 ^ 2) := by
  have e : ∀ θ : ℝ, 8 / (c * θ) ^ 3 = 8 / c ^ 3 * θ ^ (-3 : ℤ) := fun θ => by
    rw [zpow_neg, mul_pow]; field_simp
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, integral_zpow (Or.inr ⟨by norm_num, by
    rw [Set.mem_uIcc]; push Not; constructor <;> intro h <;> linarith⟩)]
  have hT0 : 0 < T := hθ0.trans_le hT
  norm_num
  have h2 : 0 ≤ (T ^ 2)⁻¹ := by positivity
  have e2 : 8 / c ^ 3 * (((T ^ 2)⁻¹ - (θ0 ^ 2)⁻¹) / -2) = 4 / c ^ 3 * ((θ0 ^ 2)⁻¹ - (T ^ 2)⁻¹) := by
    field_simp; ring
  rw [e2]
  have : 4 / c ^ 3 * ((θ0 ^ 2)⁻¹ - (T ^ 2)⁻¹) ≤ 4 / c ^ 3 * (θ0 ^ 2)⁻¹ := by
    gcongr; linarith
  refine this.trans (le_of_eq ?_)
  field_simp


lemma int_h {a c W' : ℝ} (ha : 0 < a) (hc : 0 < c) (hW : 0 < W') (hWa : W' * a ≤ 2) :
    ∫ θ in (0 : ℝ)..(2 / (W' * c)), 2 * W' ^ 2 / max a (c * θ) =
      2 * W' ^ 2 / c * (1 + Real.log (2 / (W' * a))) := by
  have h01 : a / c ≤ 2 / (W' * c) := by
    rw [div_le_div_iff₀ hc (by positivity)]; nlinarith
  have hcont : Continuous fun θ : ℝ => 2 * W' ^ 2 / max a (c * θ) :=
    continuous_const.div (continuous_const.max (continuous_const.mul continuous_id))
      fun θ => (lt_max_of_lt_left ha).ne'
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := a / c)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have e1 : ∫ θ in (0 : ℝ)..(a / c), 2 * W' ^ 2 / max a (c * θ) = a / c * (2 * W' ^ 2 / a) := by
    rw [intervalIntegral.integral_congr (g := fun _ => 2 * W' ^ 2 / a)]
    · simp; ring
    · intro θ hθ
      rw [Set.uIcc_of_le (by positivity)] at hθ
      have : c * θ ≤ a := by
        have := mul_le_mul_of_nonneg_left hθ.2 hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      simp only [max_eq_left this]
  have e2 : ∫ θ in (a / c)..(2 / (W' * c)), 2 * W' ^ 2 / max a (c * θ) =
      2 * W' ^ 2 / c * Real.log (2 / (W' * a)) := by
    rw [intervalIntegral.integral_congr (g := fun θ => 2 * W' ^ 2 / c * θ⁻¹)]
    · rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by positivity) (by positivity)]
      congr 2
      field_simp
    · intro θ hθ
      rw [Set.uIcc_of_le h01] at hθ
      have : a ≤ c * θ := by
        have := mul_le_mul_of_nonneg_left hθ.1 hc.le
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) hθ.1
      simp only [max_eq_right this]
      field_simp
  rw [e1, e2]
  field_simp


lemma gI_cont {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W : ℕ) : Continuous (gI ρ W) := by
  have hzc : Continuous (zc ρ) := by unfold zc; fun_prop
  have hS : Continuous fun θ => Sf W (zc ρ θ) :=
    continuous_finsetSum _ fun j _ => hzc.pow j
  exact (hS.norm.pow 2).mul (continuous_const.div (continuous_const.sub hzc).norm
      fun θ => norm_ne_zero_iff.mpr (one_sub_zc_ne h0 h1 θ))

lemma gI_even (ρ : ℝ) (W : ℕ) (θ : ℝ) : gI ρ W (-θ) = gI ρ W θ := by
  have hz : zc ρ (-θ) = (starRingEnd ℂ) (zc ρ θ) := by
    unfold zc
    rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
    congr 2; simp
  have hS : Sf W (zc ρ (-θ)) = (starRingEnd ℂ) (Sf W (zc ρ θ)) := by
    rw [hz]; simp [Sf, map_sum, map_pow]
  unfold gI
  rw [hS, hz, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, Complex.norm_conj, map_one]

lemma T1_eq {ρ : ℝ} (W : ℕ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    T1 ρ W = π⁻¹ * ∫ θ in (0 : ℝ)..π, gI ρ W θ := by
  have hc := gI_cont h0 h1 W
  have h : (∫ θ in (-π)..π, gI ρ W θ) = 2 * ∫ θ in (0 : ℝ)..π, gI ρ W θ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    have : ∫ θ in (-π)..0, gI ρ W θ = ∫ θ in (0 : ℝ)..π, gI ρ W θ := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun x => gI ρ W x)
      simp only [gI_even, neg_zero] at this
      rw [this]
    rw [this]; ring
  have hT : T1 ρ W = (2 * π)⁻¹ * ∫ θ in (-π)..π, gI ρ W θ := rfl
  rw [hT, h]
  field_simp


lemma int_g_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {W : ℕ} (hW : 1 ≤ W)
    (hWa : (W : ℝ) * (1 - ρ) ≤ 2) :
    ∫ θ in (0 : ℝ)..π, gI ρ W θ ≤
      (W : ℝ) ^ 2 / (2 * √ρ / π) * (3 + 2 * Real.log (2 / (W * (1 - ρ)))) := by
  set a := 1 - ρ with ha_def
  set c := 2 * √ρ / π with hc_def
  set W' : ℝ := (W : ℝ) with hW'
  have ha : 0 < a := by linarith
  have hc : 0 < c := by positivity
  have hW0 : 0 < W' := by rw [hW']; exact_mod_cast hW
  set θ0 := 2 / (W' * c) with hθ0
  have hθ0pos : 0 < θ0 := by positivity
  have hg := gI_cont h0 h1 W
  have hH := int_h ha hc hW0 hWa
  have hcont : Continuous fun θ : ℝ => 2 * W' ^ 2 / max a (c * θ) :=
    continuous_const.div (continuous_const.max (continuous_const.mul continuous_id))
      fun θ => (lt_max_of_lt_left ha).ne'
  have htail : 4 / (c ^ 3 * θ0 ^ 2) = W' ^ 2 / c := by
    rw [hθ0]; field_simp; ring
  have hpi := Real.pi_pos
  rcases le_total θ0 π with hle | hle
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := θ0) (hg.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    have i1 : ∫ θ in (0 : ℝ)..θ0, gI ρ W θ ≤ ∫ θ in (0 : ℝ)..θ0, 2 * W' ^ 2 / max a (c * θ) :=
      intervalIntegral.integral_mono_on hθ0pos.le (hg.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _) fun θ hθ => gI_le_h h0 h1 W hθ.1 (hθ.2.trans hle)
    have hcont2 : ContinuousOn (fun θ : ℝ => 8 / (c * θ) ^ 3) (Set.uIcc θ0 π) := by
      refine ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ => ?_
      rw [Set.uIcc_of_le hle] at hθ
      have : 0 < θ := lt_of_lt_of_le hθ0pos hθ.1
      positivity
    have i2 : ∫ θ in θ0..π, gI ρ W θ ≤ ∫ θ in θ0..π, 8 / (c * θ) ^ 3 :=
      intervalIntegral.integral_mono_on hle (hg.intervalIntegrable _ _)
        (hcont2.intervalIntegrable) fun θ hθ => gI_le_tail h0 h1 W (hθ0pos.trans_le hθ.1) hθ.2
    have i3 := int_tail hc hθ0pos hle
    rw [htail] at i3
    have : 2 * W' ^ 2 / c * (1 + Real.log (2 / (W' * a))) + W' ^ 2 / c =
        W' ^ 2 / c * (3 + 2 * Real.log (2 / (W' * a))) := by ring
    linarith
  · have i1 : ∫ θ in (0 : ℝ)..π, gI ρ W θ ≤ ∫ θ in (0 : ℝ)..π, 2 * W' ^ 2 / max a (c * θ) :=
      intervalIntegral.integral_mono_on hpi.le (hg.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _) fun θ hθ => gI_le_h h0 h1 W hθ.1 hθ.2
    have i2 : ∫ θ in (0 : ℝ)..π, 2 * W' ^ 2 / max a (c * θ) ≤
        ∫ θ in (0 : ℝ)..θ0, 2 * W' ^ 2 / max a (c * θ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := π) (c := θ0)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
      have : 0 ≤ ∫ θ in π..θ0, 2 * W' ^ 2 / max a (c * θ) :=
        intervalIntegral.integral_nonneg hle fun θ _ => by
          have : 0 < max a (c * θ) := lt_max_of_lt_left ha
          positivity
      linarith
    have : 0 ≤ W' ^ 2 / c := by positivity
    have : 2 * W' ^ 2 / c * (1 + Real.log (2 / (W' * a))) + W' ^ 2 / c =
        W' ^ 2 / c * (3 + 2 * Real.log (2 / (W' * a))) := by ring
    linarith

/-- **Theorem A, step 4.** For `W (1 - ρ) ≤ 2`,
`T1 ≤ W² ρ^(-1/2) (log (2 / (W (1 - ρ))) + 3/2)`. -/
theorem T1_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {W : ℕ} (hW : 1 ≤ W)
    (hWa : (W : ℝ) * (1 - ρ) ≤ 2) :
    T1 ρ W ≤ (W : ℝ) ^ 2 * ρ ^ (-(1 / 2 : ℝ)) * (Real.log (2 / (W * (1 - ρ))) + 3 / 2) := by
  rw [T1_eq W h0 h1]
  have h := int_g_le h0 h1 hW hWa
  have hpi := Real.pi_pos
  have hs : 0 < √ρ := Real.sqrt_pos.mpr h0
  have e : ρ ^ (-(1 / 2 : ℝ)) = (√ρ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg h0.le]
  rw [e]
  calc π⁻¹ * ∫ θ in (0 : ℝ)..π, gI ρ W θ
      ≤ π⁻¹ * ((W : ℝ) ^ 2 / (2 * √ρ / π) * (3 + 2 * Real.log (2 / (W * (1 - ρ))))) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp; ring


end Rosen954.Cluster

#print axioms Rosen954.Cluster.cluster_bound
#print axioms Rosen954.Cluster.T1_le
