import Rosen954.Base

open Erdos954 Finset
open OMA.R_Erdos954_erdos_954_variants_upper_R1
open scoped Classical

namespace Rosen954

/-- `a u = A₀(u)`: number of terms `≤ u`, `0` included. -/
noncomputable def a (u : ℕ) : ℕ := (S u).card

lemma a_mono {u v : ℕ} (h : u ≤ v) : a u ≤ a v := by
  apply card_le_card
  intro x hx
  rw [mem_S] at hx ⊢
  exact ⟨hx.1.trans h, hx.2⟩

lemma a_pos (u : ℕ) : 1 ≤ a u :=
  card_pos.mpr ⟨0, mem_S.mpr ⟨Nat.zero_le _, zero_mem⟩⟩

/-- Pairs of terms `≤ u` inject into `Sym2`. -/
lemma card_P_le (u : ℕ) : 2 * ((P u).card + 1) ≤ a u * (a u + 1) := by
  have h1 : (insert ((0:ℕ), (0:ℕ)) (P u)).card ≤ (S u).sym2.card := by
    refine card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
    · intro p hp
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hp
      rcases hp with rfl | hp
      · simp [mem_sym2_iff, mem_S, zero_mem]
      · obtain ⟨h1, h2, h3, h4, h5⟩ := mem_P.mp hp
        simp only [mem_coe, mem_sym2_iff, Sym2.mem_iff, mem_S]
        rintro z (rfl | rfl)
        · exact ⟨by omega, h1⟩
        · exact ⟨by omega, h2⟩
    · intro p hp q hq h
      simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hp hq
      have key : ∀ p q : ℕ × ℕ, p.1 ≤ p.2 → q.1 ≤ q.2 → s(p.1, p.2) = s(q.1, q.2) → p = q := by
        intro p q hp hq h
        rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exact Prod.ext (by omega) (by omega)
      have hle : ∀ p : ℕ × ℕ, (p = (0,0) ∨ p ∈ P u) → p.1 ≤ p.2 := by
        rintro p (rfl | hp)
        · simp
        · exact (mem_P.mp hp).2.2.1
      exact key p q (hle p hp) (hle q hq) h
  have h2 : (0, 0) ∉ P u := by simp [mem_P]
  rw [card_insert_of_notMem h2, card_sym2] at h1
  have : (a u + 1).choose 2 * 2 = a u * (a u + 1) := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    have h := Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_succ_self (a u)) : 2 ∣ a u * (a u + 1))
    rw [mul_comm (a u + 1) (a u), h]
  unfold a; unfold a at this
  nlinarith

lemma a_lower (u : ℕ) : 2 * (u + 1) ≤ a u * (a u + 1) := by
  have := card_P_le u
  have := le_R u
  omega


/-! ### Real-variable lower bound for `a` and the telescoping bound for `1 / a` -/

/-- `a u + 1/2 ≥ √(2u+2)`. -/
lemma a_real (u : ℕ) : Real.sqrt (2 * (u + 1)) ≤ (a u : ℝ) + 1 / 2 := by
  have h : (2 * ((u:ℝ) + 1)) ≤ (a u : ℝ) * ((a u : ℝ) + 1) := by exact_mod_cast a_lower u
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith

/-- Threshold after which `a j ≥ 0.999 √(2j+2)`. -/
def J : ℕ := 125000

/-- Step of `√(2j)`. -/
noncomputable def ρ (j : ℕ) : ℝ := Real.sqrt (2 * ((j:ℝ) + 1)) - Real.sqrt (2 * (j:ℝ))

lemma ρ_nonneg (j : ℕ) : 0 ≤ ρ j := by
  unfold ρ
  have : Real.sqrt (2 * (j:ℝ)) ≤ Real.sqrt (2 * ((j:ℝ) + 1)) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

lemma inv_a_le (j : ℕ) :
    1 / (a j : ℝ) ≤ (if j < J then 1 else 0) + (501 / 500) * ρ j := by
  have ha1 : (1:ℝ) ≤ a j := by exact_mod_cast a_pos j
  have hρ := ρ_nonneg j
  by_cases hj : j < J
  · rw [if_pos hj]
    have : 1 / (a j : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact ha1
    linarith
  · rw [if_neg hj]
    push_neg at hj
    have hj' : (125000:ℝ) ≤ j := by exact_mod_cast hj
    set q := Real.sqrt (2 * ((j:ℝ) + 1)) with hq
    set p := Real.sqrt (2 * (j:ℝ)) with hp
    have hq2 : q ^ 2 = 2 * ((j:ℝ) + 1) := Real.sq_sqrt (by positivity)
    have hp2 : p ^ 2 = 2 * (j:ℝ) := Real.sq_sqrt (by positivity)
    have hp0 : 0 ≤ p := Real.sqrt_nonneg _
    have hq500 : 500 ≤ q := by
      rw [hq]; apply Real.le_sqrt_of_sq_le; nlinarith
    have hpq : p * q ≤ 2 * j + 1 := by
      nlinarith [sq_nonneg (p - q), sq_nonneg (p * q - (2 * j + 1)), mul_nonneg hp0 (by linarith : (0:ℝ) ≤ q)]
    have hqρ : 1 ≤ q * (q - p) := by nlinarith
    have haq := a_real j
    rw [← hq] at haq
    have ha : (999 / 1000) * q ≤ a j := by linarith
    have h1 : 1 / (a j : ℝ) ≤ 1 / ((999 / 1000) * q) := by
      apply one_div_le_one_div_of_le (by positivity) ha
    have h2 : 1 / ((999 / 1000) * q) ≤ (501 / 500) * (q - p) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    unfold ρ
    linarith

lemma sum_e_le (s : ℕ) : (∑ j ∈ range s, (if j < J then (1:ℝ) else 0)) ≤ J := by
  rw [sum_boole]
  have : ((range s).filter (· < J)).card ≤ J := by
    calc _ ≤ (range J).card := card_le_card (fun x hx => by
            simp only [mem_filter, mem_range] at hx ⊢; exact hx.2)
      _ = J := card_range J
  exact_mod_cast this

lemma sum_ρ (s : ℕ) : ∑ j ∈ range s, ρ j = Real.sqrt (2 * (s:ℝ)) := by
  have := sum_range_sub (fun j : ℕ => Real.sqrt (2 * (j:ℝ))) s
  simp only [Nat.cast_zero, mul_zero, Real.sqrt_zero, sub_zero] at this
  rw [← this]
  apply sum_congr rfl
  intro j _
  unfold ρ; push_cast; ring_nf

/-- `∑_{j<s} 1/a j ≤ J + 1.002 √(2s)`. -/
lemma sum_inv_a_le (s : ℕ) :
    ∑ j ∈ range s, 1 / (a j : ℝ) ≤ J + (501 / 500) * Real.sqrt (2 * (s:ℝ)) := by
  calc ∑ j ∈ range s, 1 / (a j : ℝ)
      ≤ ∑ j ∈ range s, ((if j < J then (1:ℝ) else 0) + (501 / 500) * ρ j) :=
        sum_le_sum fun j _ => inv_a_le j
    _ = (∑ j ∈ range s, (if j < J then (1:ℝ) else 0)) + (501 / 500) * ∑ j ∈ range s, ρ j := by
        rw [sum_add_distrib, ← mul_sum]
    _ ≤ J + (501 / 500) * Real.sqrt (2 * (s:ℝ)) := by
        rw [sum_ρ]; linarith [sum_e_le s]

/-! ### Abel summation -/

/-- Summation by parts for a decreasing weight `g`: if the partial sums of `w` are bounded by `V`,
then `∑ g w ≤ ∑ g ΔV`. -/
lemma abel_dec (g w V : ℕ → ℝ) (hg : Antitone g) (hg0 : ∀ j, 0 ≤ g j) (hV0 : V 0 = 0)
    (n : ℕ) (hW : ∀ t ≤ n, ∑ d ∈ range t, w d ≤ V t) :
    ∑ d ∈ range n, g d * w d ≤ ∑ j ∈ range n, g j * (V (j + 1) - V j) := by
  have key : ∀ s ≤ n, ∑ d ∈ range s, g d * w d + g s * (V s - ∑ d ∈ range s, w d)
      ≤ ∑ j ∈ range s, g j * (V (j + 1) - V j) := by
    intro s
    induction s with
    | zero => intro _; simp [hV0]
    | succ s ih =>
      intro hs
      have ih := ih (by omega)
      have hW1 := hW (s + 1) hs
      rw [sum_range_succ] at hW1
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      have h3 : g (s + 1) * (V (s + 1) - (∑ d ∈ range s, w d + w s))
          ≤ g s * (V (s + 1) - (∑ d ∈ range s, w d + w s)) :=
        mul_le_mul_of_nonneg_right (hg (Nat.le_succ s)) (by linarith)
      nlinarith
  have := key n le_rfl
  have h0 : 0 ≤ g n * (V n - ∑ d ∈ range n, w d) := mul_nonneg (hg0 n) (by linarith [hW n le_rfl])
  linarith

/-- Summation by parts for an increasing function `φ`. -/
lemma abel_inc (φ w : ℕ → ℝ) (n : ℕ) :
    ∑ d ∈ range n, w d * φ d + ∑ j ∈ range n, (∑ d ∈ range (j + 1), w d) * (φ (j + 1) - φ j)
      = (∑ d ∈ range n, w d) * φ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ (fun d => w d) n]
    linarith [ih]


/-! ### Lemma 2: the weighted window inequality -/

/-- Distances `d < t` from `y` at which `y - d` is a positive term. -/
noncomputable def D (y t : ℕ) : Finset ℕ := (range t).filter fun d => d < y ∧ y - d ∈ A

/-- Pairs with sum `≤ y` whose larger entry lies within `t` of `y`. -/
noncomputable def P1 (y t : ℕ) : Finset (ℕ × ℕ) := (P y).filter fun p => y < p.2 + t
/-- Pairs with sum `≤ y` whose smaller entry lies within `t` of `y`. -/
noncomputable def P2 (y t : ℕ) : Finset (ℕ × ℕ) := (P y).filter fun p => y < p.1 + t

lemma W_core {y t : ℕ} (ht : t ≤ y) :
    ∑ d ∈ D y t, a d ≤ (P1 y t).card + (P2 y t).card := by
  have hQ : ∑ d ∈ D y t, a d = ((D y t).sigma fun d => S d).card := by
    rw [card_sigma]; rfl
  rw [hQ]
  set Q := (D y t).sigma fun d => S d with hQdef
  have hmem : ∀ z ∈ Q, z.1 < t ∧ z.1 < y ∧ y - z.1 ∈ A ∧ z.2 ≤ z.1 ∧ z.2 ∈ A := by
    intro z hz
    simp only [hQdef, mem_sigma, D, mem_filter, mem_range, mem_S] at hz
    exact ⟨hz.1.1, hz.1.2.1, hz.1.2.2, hz.2.1, hz.2.2⟩
  rw [← card_filter_add_card_filter_not (s := Q) (fun z => z.2 ≤ y - z.1)]
  apply add_le_add
  · refine card_le_card_of_injOn (fun z => (z.2, y - z.1)) ?_ ?_
    · intro z hz
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe] at hz
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmem z hz.1
      simp only [coe_filter, P1, mem_coe, mem_filter, mem_P]
      exact ⟨⟨h5, h3, hz.2, by omega, by omega⟩, by omega⟩
    · intro z hz w hw h
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe] at hz hw
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmem z hz.1
      obtain ⟨h1', h2', h3', h4', h5'⟩ := hmem w hw.1
      simp only [Prod.mk.injEq] at h
      have e1 : z.1 = w.1 := by omega
      have e2 : z.2 = w.2 := by omega
      exact Sigma.ext e1 (heq_of_eq e2)
  · refine card_le_card_of_injOn (fun z => (y - z.1, z.2)) ?_ ?_
    · intro z hz
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe] at hz
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmem z hz.1
      simp only [coe_filter, P2, mem_coe, mem_filter, mem_P]
      exact ⟨⟨h3, h5, by omega, by omega, by omega⟩, by omega⟩
    · intro z hz w hw h
      simp only [coe_filter, Set.mem_setOf_eq, mem_coe] at hz hw
      obtain ⟨h1, h2, h3, h4, h5⟩ := hmem z hz.1
      obtain ⟨h1', h2', h3', h4', h5'⟩ := hmem w hw.1
      simp only [Prod.mk.injEq] at h
      have e1 : z.1 = w.1 := by omega
      have e2 : z.2 = w.2 := by omega
      exact Sigma.ext e1 (heq_of_eq e2)

lemma P1_le {y t : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) (ht : t ≤ y) : (P1 y t).card ≤ t := by
  have hdis : Disjoint (P1 y t) (P (y - t)) := by
    rw [disjoint_left]
    intro p hp hp'
    simp only [P1, mem_filter] at hp
    have := (mem_P.mp hp')
    omega
  have h1 : ((P1 y t) ∪ P (y - t)).card ≤ (P y).card :=
    card_le_card (union_subset (filter_subset _ _) (P_mono (by omega)))
  rw [card_union_of_disjoint hdis, R_at hy hy1] at h1
  have := le_R (y - t)
  omega

lemma P2_eq_zero {y t : ℕ} (ht : 2 * t ≤ y) : (P2 y t).card = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro p hp
  simp only [P2, mem_filter, mem_P] at hp
  omega

lemma P2_le {y t : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) (ht : t ≤ y) (ht2 : y ≤ 2 * t) :
    (P2 y t).card + 2 * (y - t) ≤ y := by
  have hdis : Disjoint (P2 y t) (P (2 * (y - t))) := by
    rw [disjoint_left]
    intro p hp hp'
    simp only [P2, mem_filter] at hp
    have := (mem_P.mp hp')
    have h2 := (mem_P.mp hp.1)
    omega
  have h1 : ((P2 y t) ∪ P (2 * (y - t))).card ≤ (P y).card :=
    card_le_card (union_subset (filter_subset _ _) (P_mono (by omega)))
  rw [card_union_of_disjoint hdis, R_at hy hy1] at h1
  have := le_R (2 * (y - t))
  omega

lemma W_le_of_small {y t : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) (ht : 2 * t ≤ y) :
    ∑ d ∈ D y t, a d ≤ t := by
  have := W_core (y := y) (t := t) (by omega)
  have := P1_le hy hy1 (t := t) (by omega)
  have := P2_eq_zero ht
  omega

lemma W_le_of_large {y t : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) (ht : t ≤ y) (ht2 : y ≤ 2 * t) :
    ∑ d ∈ D y t, a d + y ≤ 3 * t := by
  have := W_core (y := y) (t := t) ht
  have := P1_le hy hy1 ht
  have := P2_le hy hy1 ht ht2
  omega


/-! ### Window counts `N_y(n) = #(A₊ ∩ (y - n, y])` -/

/-- The weight `a d` placed at distance `d` from `y` when `y - d` is a positive term. -/
noncomputable def wy (y d : ℕ) : ℝ := if d < y ∧ y - d ∈ A then (a d : ℝ) else 0

/-- The piecewise linear envelope `max t (3t - y)` of the partial sums in Lemma 2. -/
noncomputable def V (y : ℕ) (t : ℕ) : ℝ := max (t : ℝ) (3 * t - y)

lemma sum_wy (y t : ℕ) : ∑ d ∈ range t, wy y d = ((∑ d ∈ D y t, a d : ℕ) : ℝ) := by
  rw [D, sum_filter]; push_cast; rfl

lemma sum_wy_le {y : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) {n : ℕ} (hn : n ≤ y) :
    ∀ t ≤ n, ∑ d ∈ range t, wy y d ≤ V y t := by
  intro t ht
  rw [sum_wy]
  unfold V
  by_cases h : 2 * t ≤ y
  · have := W_le_of_small (t := t) hy hy1 h
    have : ((∑ d ∈ D y t, a d : ℕ) : ℝ) ≤ t := by exact_mod_cast this
    exact this.trans (le_max_left _ _)
  · have := W_le_of_large (t := t) hy hy1 (by omega) (by omega)
    have : ((∑ d ∈ D y t, a d : ℕ) : ℝ) + y ≤ 3 * t := by exact_mod_cast this
    exact (by linarith : ((∑ d ∈ D y t, a d : ℕ) : ℝ) ≤ 3 * t - y).trans (le_max_right _ _)

lemma g_antitone : Antitone (fun j : ℕ => 1 / (a j : ℝ)) := by
  intro i j hij
  have h1 : (1:ℝ) ≤ a i := by exact_mod_cast a_pos i
  have : (a i : ℝ) ≤ a j := by exact_mod_cast a_mono hij
  exact one_div_le_one_div_of_le (by linarith) this

lemma card_D_eq_sum (y n : ℕ) :
    ((D y n).card : ℝ) = ∑ d ∈ range n, (1 / (a d : ℝ)) * wy y d := by
  rw [D, card_filter]
  push_cast
  apply sum_congr rfl
  intro d _
  unfold wy
  have h1 : (1:ℝ) ≤ a d := by exact_mod_cast a_pos d
  split_ifs <;> simp; field_simp

/-- Window count bounded by the Abel sum against the envelope `V`. -/
lemma N_le_abel {y : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) {n : ℕ} (hn : n ≤ y) :
    ((D y n).card : ℝ) ≤ ∑ j ∈ range n, (1 / (a j : ℝ)) * (V y (j + 1) - V y j) := by
  rw [card_D_eq_sum]
  apply abel_dec _ _ _ g_antitone
  · intro j
    have h1 : (1:ℝ) ≤ a j := by exact_mod_cast a_pos j
    positivity
  · simp [V]
  · exact sum_wy_le hy hy1 hn

/-- Lemma 3(a): `N_y(n) ≤ J + 1.002 √(2n)` for `n ≤ y/2`. -/
lemma N_le_small {y : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) {n : ℕ} (hn : 2 * n ≤ y) :
    ((D y n).card : ℝ) ≤ J + (501 / 500) * Real.sqrt (2 * (n:ℝ)) := by
  refine (N_le_abel hy hy1 (by omega)).trans ?_
  refine le_trans (sum_le_sum (g := fun j => 1 / (a j : ℝ)) ?_) (sum_inv_a_le n)
  intro j hj
  rw [mem_range] at hj
  have h1 : (1:ℝ) ≤ a j := by exact_mod_cast a_pos j
  have h2 : V y (j + 1) - V y j = 1 := by
    unfold V
    have : (2 * (j+1) : ℝ) ≤ y := by exact_mod_cast (by omega : 2 * (j+1) ≤ y)
    push_cast
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
  rw [h2]; simp


/-- `a y = 1 + N_y(y)`: the positive terms `≤ y` are the window `(0, y]`. -/
lemma a_eq_card_D (y : ℕ) : a y = (D y y).card + 1 := by
  have h : (D y y).card = ((S y).erase 0).card := by
    refine card_nbij' (fun d => y - d) (fun p => y - p) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [D, coe_filter, mem_range, Set.mem_setOf_eq] at hd
      simp only [coe_erase, mem_coe, Set.mem_diff, Set.mem_singleton_iff, mem_S]
      exact ⟨⟨by omega, hd.2.2⟩, by omega⟩
    · intro p hp
      simp only [coe_erase, mem_coe, Set.mem_diff, Set.mem_singleton_iff, mem_S] at hp
      simp only [D, coe_filter, mem_range, Set.mem_setOf_eq]
      refine ⟨by omega, by omega, ?_⟩
      have : y - (y - p) = p := by omega
      rw [this]; exact hp.1.2
    · intro d hd
      simp only [D, coe_filter, mem_range, Set.mem_setOf_eq] at hd
      show y - (y - d) = d
      omega
    · intro p hp
      simp only [coe_erase, mem_coe, Set.mem_diff, Set.mem_singleton_iff, mem_S] at hp
      show y - (y - p) = p
      omega
  rw [h, card_erase_of_mem (mem_S.mpr ⟨Nat.zero_le _, zero_mem⟩)]
  have := a_pos y
  unfold a; unfold a at this; omega

/-- Lemma 3(b): the whole window. -/
lemma N_le_all {y : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) :
    ((D y y).card : ℝ) ≤ 4 * J + (501 / 500) * (3 * Real.sqrt (2 * (y:ℝ)) - 2 * Real.sqrt (2 * ((y / 2 : ℕ) : ℝ))) := by
  refine (N_le_abel hy hy1 le_rfl).trans ?_
  set m := y / 2 with hm
  have hmy : m ≤ y := Nat.div_le_self _ _
  rw [← sum_range_add_sum_Ico _ hmy]
  have hg : ∀ j, (1 / (a j : ℝ)) ≤ (if j < J then (1:ℝ) else 0) + (501 / 500) * ρ j := inv_a_le
  have hg0 : ∀ j, 0 ≤ 1 / (a j : ℝ) := by
    intro j
    have h1 : (1:ℝ) ≤ a j := by exact_mod_cast a_pos j
    positivity
  have hρ0 := ρ_nonneg
  have h1 : ∑ j ∈ range m, (1 / (a j : ℝ)) * (V y (j + 1) - V y j)
      ≤ J + (501 / 500) * Real.sqrt (2 * (m:ℝ)) := by
    refine le_trans (sum_le_sum (g := fun j => 1 / (a j : ℝ)) ?_) (sum_inv_a_le m)
    intro j hj
    rw [mem_range] at hj
    have h2 : V y (j + 1) - V y j = 1 := by
      unfold V
      have : (2 * (j+1) : ℝ) ≤ y := by exact_mod_cast (by omega : 2 * (j+1) ≤ y)
      push_cast
      rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    rw [h2]; simp
  have h3 : ∀ j, V y (j + 1) - V y j ≤ 3 := by
    intro j
    unfold V
    have : max (((j + 1 : ℕ)) : ℝ) (3 * ((j + 1 : ℕ) : ℝ) - y) ≤ max (j : ℝ) (3 * j - y) + 3 := by
      apply max_le
      · have := le_max_left (j : ℝ) (3 * j - y); push_cast; linarith
      · have := le_max_right (j : ℝ) (3 * j - y); push_cast; linarith
    linarith
  have h4 : ∑ j ∈ Ico m y, (1 / (a j : ℝ)) * (V y (j + 1) - V y j)
      ≤ 3 * (J + (501 / 500) * (Real.sqrt (2 * (y:ℝ)) - Real.sqrt (2 * (m:ℝ)))) := by
    calc ∑ j ∈ Ico m y, (1 / (a j : ℝ)) * (V y (j + 1) - V y j)
        ≤ ∑ j ∈ Ico m y, 3 * ((if j < J then (1:ℝ) else 0) + (501 / 500) * ρ j) := by
          apply sum_le_sum
          intro j _
          calc _ ≤ (1 / (a j : ℝ)) * 3 := mul_le_mul_of_nonneg_left (h3 j) (hg0 j)
            _ ≤ 3 * ((if j < J then (1:ℝ) else 0) + (501 / 500) * ρ j) := by
              linarith [hg j]
      _ = 3 * (∑ j ∈ Ico m y, (if j < J then (1:ℝ) else 0) + (501 / 500) * ∑ j ∈ Ico m y, ρ j) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
      _ ≤ _ := by
          have e1 : ∑ j ∈ Ico m y, (if j < J then (1:ℝ) else 0) ≤ J :=
            (sum_le_sum_of_subset_of_nonneg (fun j hj => by
              simp only [mem_Ico, mem_range] at hj ⊢; omega)
              (fun j _ _ => by split_ifs <;> norm_num)).trans (sum_e_le y)
          have e2 : ∑ j ∈ Ico m y, ρ j = Real.sqrt (2 * (y:ℝ)) - Real.sqrt (2 * (m:ℝ)) := by
            have := sum_range_add_sum_Ico ρ hmy
            rw [sum_ρ, sum_ρ] at this
            linarith
          rw [e2]; linarith
  linarith


lemma sqrt2_le : Real.sqrt 2 ≤ 1.4143 := by
  apply Real.sqrt_le_iff.mpr; constructor <;> norm_num

lemma sqrt2_ge : 1.4142 ≤ Real.sqrt 2 := by
  apply Real.le_sqrt_of_sq_le; norm_num

/-- `a y ≤ 2.25 √y + C` for a positive term `y` (Lemma 3(b), `β = 2.25 ≥ 1.002 (3√2 - 2)`). -/
lemma a_le_of_mem {y : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) :
    (a y : ℝ) ≤ 9 / 4 * Real.sqrt y + 500004 := by
  have h := N_le_all hy hy1
  have e := a_eq_card_D y
  have hJ : (J:ℝ) = 125000 := by norm_num [J]
  have hy1' : (1:ℝ) ≤ y := by exact_mod_cast hy1
  have hs2 : Real.sqrt (2 * (y:ℝ)) = Real.sqrt 2 * Real.sqrt y := Real.sqrt_mul (by norm_num) _
  have hsy : 1 ≤ Real.sqrt (y:ℝ) := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hy1'
  have hsq := Real.sq_sqrt (Nat.cast_nonneg y : (0:ℝ) ≤ y)
  have hm : Real.sqrt ((y:ℝ) - 1) ≤ Real.sqrt (2 * ((y / 2 : ℕ) : ℝ)) := by
    apply Real.sqrt_le_sqrt
    have : y ≤ 2 * (y / 2) + 1 := by omega
    have : (y:ℝ) ≤ 2 * ((y / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hm2 : Real.sqrt (y:ℝ) - 1 ≤ Real.sqrt ((y:ℝ) - 1) := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have := sqrt2_le
  have e' : (a y : ℝ) = (D y y).card + 1 := by exact_mod_cast e
  nlinarith

lemma a_le (u : ℕ) : (a u : ℝ) ≤ 9 / 4 * Real.sqrt u + 500004 := by
  set y := (S u).max' ⟨0, mem_S.mpr ⟨Nat.zero_le _, zero_mem⟩⟩ with hy
  have hyS : y ∈ S u := max'_mem _ _
  have hyu : y ≤ u := (mem_S.mp hyS).1
  have hyA : y ∈ A := (mem_S.mp hyS).2
  have hsub : a u ≤ a y := by
    apply card_le_card
    intro z hz
    have := le_max' _ z hz
    have h2 := mem_S.mp hz
    exact mem_S.mpr ⟨this, h2.2⟩
  have hsu : Real.sqrt (y:ℝ) ≤ Real.sqrt (u:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hyu)
  have hs0 : 0 ≤ Real.sqrt (u:ℝ) := Real.sqrt_nonneg _
  rcases Nat.eq_zero_or_pos y with h0 | h0
  · have : a y ≤ 1 := by
      unfold a
      calc (S y).card ≤ ({0} : Finset ℕ).card := card_le_card (fun z hz => by
            have := (mem_S.mp hz).1; simp; omega)
        _ = 1 := rfl
    have : (a u : ℝ) ≤ 1 := by exact_mod_cast hsub.trans this
    linarith
  · have h := a_le_of_mem hyA h0
    have : (a u : ℝ) ≤ a y := by exact_mod_cast hsub
    linarith


/-- Terms in the interval `(u, u + s]`. -/
noncomputable def Cw (u s : ℕ) : Finset ℕ := (S (u + s)).filter fun b => u < b

/-- Lemma 3(c): `#(A ∩ (u, u+s]) ≤ J + 1.002 √(2s)` when `s ≤ u`. -/
lemma Cw_le {u s : ℕ} (h : s ≤ u) :
    ((Cw u s).card : ℝ) ≤ J + (501 / 500) * Real.sqrt (2 * (s:ℝ)) := by
  have hJ : (0:ℝ) ≤ J := Nat.cast_nonneg _
  have hs0 : 0 ≤ Real.sqrt (2 * (s:ℝ)) := Real.sqrt_nonneg _
  rcases (Cw u s).eq_empty_or_nonempty with he | hne
  · rw [he]; simp; positivity
  set v := (Cw u s).max' hne with hv
  have hvm : v ∈ Cw u s := max'_mem _ _
  simp only [Cw, mem_filter, mem_S] at hvm
  obtain ⟨⟨hv1, hvA⟩, hvu⟩ := hvm
  have hle : ∀ b ∈ Cw u s, b ≤ v := fun b hb => le_max' _ b hb
  have hinj : (Cw u s).card ≤ (D v (v - u)).card := by
    refine card_le_card_of_injOn (fun b => v - b) ?_ ?_
    · intro b hb
      have hb' := hb
      simp only [Cw, coe_filter, Set.mem_setOf_eq, mem_S] at hb'
      have := hle b hb
      simp only [D, coe_filter, mem_range, Set.mem_setOf_eq]
      refine ⟨by omega, by omega, ?_⟩
      have : v - (v - b) = b := by omega
      rw [this]; exact hb'.1.2
    · intro b hb c hc hbc
      have hb' := hb; have hc' := hc
      simp only [Cw, coe_filter, Set.mem_setOf_eq, mem_S] at hb' hc'
      have := hle b hb; have := hle c hc
      simp only at hbc
      omega
  have h2 : 2 * (v - u) ≤ v := by omega
  have := N_le_small hvA (by omega) h2
  have h3 : Real.sqrt (2 * ((v - u : ℕ) : ℝ)) ≤ Real.sqrt (2 * (s:ℝ)) := by
    apply Real.sqrt_le_sqrt
    have : v - u ≤ s := by omega
    have : ((v - u : ℕ) : ℝ) ≤ s := by exact_mod_cast this
    linarith
  have h4 : ((Cw u s).card : ℝ) ≤ (D v (v - u)).card := by exact_mod_cast hinj
  linarith


/-! ### The sum `∑_{b ∈ A₊, b ≤ s} √(2b)` -/

/-- Positive terms `≤ s`. -/
noncomputable def B (s : ℕ) : Finset ℕ := (range (s + 1)).filter fun d => d ∈ A ∧ 1 ≤ d

lemma a_eq_B (s : ℕ) : a s = (B s).card + 1 := by
  have h1 : B s = (S s).filter (1 ≤ ·) := by
    ext d; simp only [B, S, mem_filter, mem_range]; tauto
  have h2 : (S s).filter (fun d => ¬ 1 ≤ d) = {0} := by
    ext d
    simp only [S, mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨_, h⟩; omega
    · rintro rfl; exact ⟨⟨by omega, zero_mem⟩, by omega⟩
  have := card_filter_add_card_filter_not (s := S s) (fun d => 1 ≤ d)
  rw [h2, ← h1] at this
  unfold a; rw [← this]; simp

lemma qρ_ge (j : ℕ) : 1 ≤ Real.sqrt (2 * ((j:ℝ) + 1)) * ρ j := by
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  set q := Real.sqrt (2 * ((j:ℝ) + 1)) with hq
  have hq2 : q ^ 2 = 2 * ((j:ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hp2 : (Real.sqrt (2 * (j:ℝ))) ^ 2 = 2 * (j:ℝ) := Real.sq_sqrt (by positivity)
  have hp0 : 0 ≤ Real.sqrt (2 * (j:ℝ)) := Real.sqrt_nonneg _
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  unfold ρ
  rw [← hq]
  nlinarith [sq_nonneg (Real.sqrt (2 * (j:ℝ)) - q), sq_nonneg (Real.sqrt (2 * (j:ℝ)) * q - (2 * j + 1)),
    mul_nonneg hp0 hq0]

lemma sum_sqrt_B (s : ℕ) :
    ∑ d ∈ B s, Real.sqrt (2 * (d:ℝ))
      ≤ (((B s).card : ℝ) + 3 / 2) * Real.sqrt (2 * ((s:ℝ) + 1)) - ((s:ℝ) + 1) := by
  set w : ℕ → ℝ := fun d => if d ∈ A ∧ 1 ≤ d then 1 else 0 with hw
  set φ : ℕ → ℝ := fun d => Real.sqrt (2 * (d:ℝ)) with hφ
  have hid := abel_inc φ w (s + 1)
  have e1 : ∀ n, ∑ d ∈ range n, w d = ((((range n).filter fun d => d ∈ A ∧ 1 ≤ d).card : ℕ) : ℝ) := by
    intro n; rw [hw]; simp only; rw [sum_boole]
  have e2 : ∑ d ∈ range (s + 1), w d * φ d = ∑ d ∈ B s, Real.sqrt (2 * (d:ℝ)) := by
    rw [B, sum_filter]
    apply sum_congr rfl; intro d _; simp only [hw, hφ]; split_ifs <;> simp
  have e3 : ∀ j, ∑ d ∈ range (j + 1), w d = (a j : ℝ) - 1 := by
    intro j
    rw [e1]
    have := a_eq_B j
    unfold B at this
    have : (a j : ℝ) = ((((range (j + 1)).filter fun d => d ∈ A ∧ 1 ≤ d).card : ℕ) : ℝ) + 1 := by exact_mod_cast this
    linarith
  have e4 : ∑ d ∈ range (s + 1), w d = ((B s).card : ℝ) := by rw [e1]; rfl
  have e5 : ∀ j, φ (j + 1) - φ j = ρ j := by
    intro j; simp only [hφ, ρ]; push_cast; rfl
  simp only [e3, e4, e5] at hid
  have hlow : ∀ j ∈ range (s + 1), 1 - 3 / 2 * ρ j ≤ ((a j : ℝ) - 1) * ρ j := by
    intro j _
    have h1 := a_real j
    have h2 := qρ_ge j
    have h3 := ρ_nonneg j
    nlinarith
  have hsum : ∑ j ∈ range (s + 1), (1 - 3 / 2 * ρ j) ≤ ∑ j ∈ range (s + 1), ((a j : ℝ) - 1) * ρ j :=
    sum_le_sum hlow
  have hsum2 : ∑ j ∈ range (s + 1), (1 - 3 / 2 * ρ j) = ((s:ℝ) + 1) - 3 / 2 * Real.sqrt (2 * ((s:ℝ) + 1)) := by
    rw [sum_sub_distrib, ← mul_sum, sum_ρ]; simp
  have hφn : φ (s + 1) = Real.sqrt (2 * ((s:ℝ) + 1)) := by simp only [hφ]; push_cast; rfl
  rw [hφn] at hid
  rw [← e2]
  have hB : (a s : ℝ) - 1 = (B s).card := by
    have := a_eq_B s
    have : (a s : ℝ) = (B s).card + 1 := by exact_mod_cast this
    linarith
  rw [hB] at hid
  nlinarith


/-! ### The pairs with sum in `(y, y + s]` -/

/-- New pairs with smaller entry `≤ s`. -/
noncomputable def T1 (y s : ℕ) : Finset (ℕ × ℕ) :=
  (P (y + s)).filter fun p => y < p.1 + p.2 ∧ p.1 ≤ s
/-- New pairs with smaller entry `> s`. -/
noncomputable def T2 (y s : ℕ) : Finset (ℕ × ℕ) :=
  (P (y + s)).filter fun p => y < p.1 + p.2 ∧ s < p.1

lemma card_split {y s : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) :
    (P (y + s)).card ≤ y + (T1 y s).card + (T2 y s).card := by
  have hsub : P (y + s) ⊆ (P y ∪ T1 y s) ∪ T2 y s := by
    intro p hp
    have hp' := mem_P.mp hp
    simp only [mem_union, T1, T2, mem_filter]
    by_cases h : p.1 + p.2 ≤ y
    · left; left; exact mem_P.mpr ⟨hp'.1, hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, h⟩
    · by_cases h2 : p.1 ≤ s
      · left; right; exact ⟨hp, by omega, h2⟩
      · right; exact ⟨hp, by omega, by omega⟩
  calc (P (y + s)).card ≤ ((P y ∪ T1 y s) ∪ T2 y s).card := card_le_card hsub
    _ ≤ (P y ∪ T1 y s).card + (T2 y s).card := card_union_le _ _
    _ ≤ (P y).card + (T1 y s).card + (T2 y s).card := by
        gcongr; exact card_union_le _ _
    _ = _ := by rw [R_at hy hy1]

lemma T1_le {y s : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) (hno : ∀ z ∈ A, z ≤ y + s → z ≤ y)
    (hs : 2 * s ≤ y) :
    ((T1 y s).card : ℝ) ≤ ∑ b ∈ B s, (J + (501 / 500) * Real.sqrt (2 * (b:ℝ))) := by
  have hsub : T1 y s ⊆ (B s).biUnion (fun b => (D y b).image (fun d => (b, y - d))) := by
    intro p hp
    simp only [T1, mem_filter] at hp
    obtain ⟨hp, hlt, hb⟩ := hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_P.mp hp
    have hp2 := hno p.2 h2 (by omega)
    simp only [mem_biUnion, mem_image, B, D, mem_filter, mem_range]
    refine ⟨p.1, ⟨by omega, h1, by omega⟩, y - p.2, ⟨⟨by omega, by omega, ?_⟩, ?_⟩⟩
    · have : y - (y - p.2) = p.2 := by omega
      rw [this]; exact h2
    · ext <;> simp <;> omega
  have h1 := card_le_card hsub
  have h2 := card_biUnion_le (s := B s) (t := fun b => (D y b).image (fun d => (b, y - d)))
  have h3 : ((T1 y s).card : ℝ) ≤ ∑ b ∈ B s, ((D y b).card : ℝ) := by
    have : (T1 y s).card ≤ ∑ b ∈ B s, (D y b).card :=
      h1.trans (h2.trans (sum_le_sum fun b _ => card_image_le))
    exact_mod_cast this
  refine h3.trans (sum_le_sum fun b hb => ?_)
  simp only [B, mem_filter, mem_range] at hb
  exact N_le_small hy hy1 (by omega)

lemma T2_le {y s : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) (hno : ∀ z ∈ A, z ≤ y + s → z ≤ y) :
    ((T2 y s).card : ℝ) ≤ (((D y (y / 2)).card : ℝ) + 1) * (J + (501 / 500) * Real.sqrt (2 * (s:ℝ))) := by
  set Aset := (S y).filter (fun a => y < 2 * a ∧ a < y) with hAset
  have hsub : T2 y s ⊆ Aset.biUnion (fun a => (Cw (max s (y - a)) s).image (fun b => (b, a))) := by
    intro p hp
    simp only [T2, mem_filter] at hp
    obtain ⟨hp, hlt, hb⟩ := hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := mem_P.mp hp
    have hp2 := hno p.2 h2 (by omega)
    simp only [mem_biUnion, mem_image, hAset, Cw, mem_filter, mem_S]
    refine ⟨p.2, ⟨⟨by omega, h2⟩, by omega, by omega⟩, p.1, ⟨⟨by omega, h1⟩, by omega⟩, ?_⟩
    ext <;> simp
  have hcard : (T2 y s).card ≤ ∑ a ∈ Aset, (Cw (max s (y - a)) s).card :=
    (card_le_card hsub).trans ((card_biUnion_le).trans (sum_le_sum fun a _ => card_image_le))
  have hA : Aset.card ≤ (D y (y / 2)).card + 1 := by
    have : Aset ⊆ insert ((y + 1) / 2) ((D y (y / 2)).image (fun d => y - d)) := by
      intro a ha
      simp only [hAset, mem_filter, mem_S] at ha
      simp only [mem_insert, mem_image, D, mem_filter, mem_range]
      by_cases h : a = (y + 1) / 2
      · left; exact h
      · right
        refine ⟨y - a, ⟨by omega, by omega, ?_⟩, by omega⟩
        have : y - (y - a) = a := by omega
        rw [this]; exact ha.1.2
    calc Aset.card ≤ (insert ((y + 1) / 2) ((D y (y / 2)).image (fun d => y - d))).card := card_le_card this
      _ ≤ _ := (card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le (f := fun d => y - d)))
  have hJ : (0:ℝ) ≤ J := Nat.cast_nonneg _
  have hs0 : 0 ≤ Real.sqrt (2 * (s:ℝ)) := Real.sqrt_nonneg _
  have hterm : ∀ a ∈ Aset, ((Cw (max s (y - a)) s).card : ℝ) ≤ J + (501 / 500) * Real.sqrt (2 * (s:ℝ)) :=
    fun a _ => Cw_le (le_max_left _ _)
  calc ((T2 y s).card : ℝ) ≤ ∑ a ∈ Aset, ((Cw (max s (y - a)) s).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ a ∈ Aset, (J + (501 / 500) * Real.sqrt (2 * (s:ℝ))) := sum_le_sum hterm
    _ = (Aset.card : ℝ) * (J + (501 / 500) * Real.sqrt (2 * (s:ℝ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (Aset.card : ℝ) ≤ (D y (y / 2)).card + 1 := by exact_mod_cast hA
        exact this


/-! ### The two bounds on `R(y + s)` -/

lemma a_le_of_no_term {y s : ℕ} (hno : ∀ z ∈ A, z ≤ y + s → z ≤ y) : a (y + s) ≤ a y := by
  apply card_le_card
  intro z hz
  have := mem_S.mp hz
  exact mem_S.mpr ⟨hno z this.2 this.1, this.2⟩

/-- Bound I: `R(y+s) ≤ 2.5313 y + O(√y)`. -/
lemma boundI {y s : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) (hno : ∀ z ∈ A, z ≤ y + s → z ≤ y) :
    ((P (y + s)).card : ℝ) ≤ 2.5313 * y + 10 ^ 12 * (Real.sqrt y + 1) := by
  have h1 := card_P_le (y + s)
  have h2 := a_le_of_no_term hno
  have h3 : a (y + s) * (a (y + s) + 1) ≤ a y * (a y + 1) := Nat.mul_le_mul h2 (by omega)
  have h4 : 2 * ((P (y + s)).card + 1) ≤ a y * (a y + 1) := h1.trans h3
  have h5 : 2 * (((P (y + s)).card : ℝ) + 1) ≤ (a y : ℝ) * ((a y : ℝ) + 1) := by exact_mod_cast h4
  have h6 := a_le_of_mem hy hy1
  have hY0 : 0 ≤ Real.sqrt (y:ℝ) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (Nat.cast_nonneg y : (0:ℝ) ≤ y)
  have ha0 : (0:ℝ) ≤ a y := Nat.cast_nonneg _
  have h7 : (a y : ℝ) * ((a y : ℝ) + 1) ≤ (9 / 4 * Real.sqrt y + 500004) * (9 / 4 * Real.sqrt y + 500004 + 1) :=
    mul_le_mul h6 (by linarith) (by linarith) (by positivity)
  nlinarith

/-- Pure real arithmetic behind Bound II. -/
lemma arithII (Sq Y c Bc Z Dc T1 T2 : ℝ) (hSq : 0 ≤ Sq) (hSY : Sq ≤ Y) (hc1 : 1.4142 ≤ c) (hc2 : c ≤ 1.4143)
    (hBc : 0 ≤ Bc) (hB : Bc ≤ 2.25 * Sq + 500004) (hZ0 : 0 ≤ Z) (hZ : Z ≤ c * (Sq + 1))
    (hDc0 : 0 ≤ Dc) (hD : Dc ≤ 125000 + 1.002 * Y)
    (hT1 : T1 ≤ 125000 * Bc + 1.002 * ((Bc + 1.5) * Z - (Sq ^ 2 + 1)))
    (hT2 : T2 ≤ (Dc + 1) * (125000 + 1.002 * c * Sq)) :
    T1 + T2 ≤ 2.19 * Sq ^ 2 + 1.42 * Y * Sq + 10 ^ 12 * (Y + 1) := by
  have p1 : (Bc + 1.5) * Z ≤ (2.25 * Sq + 500004 + 1.5) * (c * (Sq + 1)) :=
    mul_le_mul (by linarith) hZ hZ0 (by positivity)
  have p2 : (Dc + 1) * (125000 + 1.002 * c * Sq) ≤ (125000 + 1.002 * Y + 1) * (125000 + 1.002 * c * Sq) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e1 : c * Sq ^ 2 ≤ 1.4143 * Sq ^ 2 := mul_le_mul_of_nonneg_right hc2 (by positivity)
  have e2 : c * Sq ≤ 1.4143 * Sq := mul_le_mul_of_nonneg_right hc2 hSq
  have e3 : c * Y * Sq ≤ 1.4143 * Y * Sq := by
    have := mul_le_mul_of_nonneg_right hc2 (mul_nonneg (hSq.trans hSY) hSq)
    nlinarith
  have e4 : Y * Sq ≥ 0 := mul_nonneg (hSq.trans hSY) hSq
  have e5 : Sq * Sq ≤ Y * Sq := mul_le_mul_of_nonneg_right hSY hSq
  nlinarith


/-- Bound II: `R(y+s) ≤ y + 2.19 s + 1.42 √(ys) + O(√y)` for `s ≤ y/2`. -/
lemma boundII {y s : ℕ} (hy : y ∈ A) (hy1 : 1 ≤ y) (hno : ∀ z ∈ A, z ≤ y + s → z ≤ y)
    (hs : 2 * s ≤ y) :
    ((P (y + s)).card : ℝ) ≤ y + 2.19 * s + 1.42 * Real.sqrt y * Real.sqrt s + 10 ^ 12 * (Real.sqrt y + 1) := by
  have hsplit : ((P (y + s)).card : ℝ) ≤ y + (T1 y s).card + (T2 y s).card := by
    exact_mod_cast card_split hy hy1
  have hT1 := T1_le hy hy1 hno hs
  have hT2 := T2_le hy hy1 hno
  have hSB := sum_sqrt_B s
  have hJ : (J:ℝ) = 125000 := by norm_num [J]
  have hSq0 : 0 ≤ Real.sqrt (s:ℝ) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt (Nat.cast_nonneg s : (0:ℝ) ≤ s)
  have hSY : Real.sqrt (s:ℝ) ≤ Real.sqrt (y:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : s ≤ y))
  have hs2 : Real.sqrt (2 * (s:ℝ)) = Real.sqrt 2 * Real.sqrt s := Real.sqrt_mul (by norm_num) _
  have hB : ((B s).card : ℝ) ≤ 9 / 4 * Real.sqrt s + 500004 - 1 := by
    have := a_eq_B s
    have h2 : (a s : ℝ) = (B s).card + 1 := by exact_mod_cast this
    have := a_le s
    linarith
  have hB0 : (0:ℝ) ≤ (B s).card := Nat.cast_nonneg _
  have hZ : Real.sqrt (2 * ((s:ℝ) + 1)) ≤ Real.sqrt 2 * (Real.sqrt s + 1) := by
    rw [Real.sqrt_mul (by norm_num)]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith
  have hD : ((D y (y / 2)).card : ℝ) ≤ 125000 + 1.002 * Real.sqrt y := by
    have := N_le_small hy hy1 (n := y / 2) (by omega)
    have h2 : Real.sqrt (2 * ((y / 2 : ℕ) : ℝ)) ≤ Real.sqrt (y:ℝ) := by
      apply Real.sqrt_le_sqrt
      have : 2 * (y / 2) ≤ y := by omega
      exact_mod_cast this
    rw [hJ] at this
    linarith
  have hT1' : ((T1 y s).card : ℝ) ≤ 125000 * ((B s).card : ℝ)
      + 1.002 * ((((B s).card : ℝ) + 1.5) * Real.sqrt (2 * ((s:ℝ) + 1)) - (Real.sqrt s ^ 2 + 1)) := by
    refine hT1.trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, hJ]
    rw [hsq]
    have : (501 / 500 : ℝ) = 1.002 := by norm_num
    rw [this]
    nlinarith
  have hT2' : ((T2 y s).card : ℝ) ≤ (((D y (y / 2)).card : ℝ) + 1) * (125000 + 1.002 * Real.sqrt 2 * Real.sqrt s) := by
    refine hT2.trans ?_
    rw [hs2, hJ]; apply le_of_eq; ring
  have := arithII (Real.sqrt s) (Real.sqrt y) (Real.sqrt 2) ((B s).card) (Real.sqrt (2 * ((s:ℝ) + 1)))
    ((D y (y / 2)).card) _ _ hSq0 hSY sqrt2_ge sqrt2_le hB0 (by linarith) (Real.sqrt_nonneg _) hZ
    (Nat.cast_nonneg _) hD hT1' hT2'
  rw [hsq] at this
  linarith


lemma final_II (Y Sq : ℝ) (hY : 10 ^ 14 ≤ Y) (hS : 0 ≤ Sq) (h : 100 * Sq ^ 2 ≤ 33 * Y ^ 2) :
    Y ^ 2 + 2.19 * Sq ^ 2 + 1.42 * Y * Sq + 10 ^ 12 * (Y + 1) ≤ 1.95 * (Y ^ 2 + Sq ^ 2) := by
  have h1 : Sq ≤ 0.575 * Y := by
    by_contra hc
    push Not at hc
    nlinarith
  have h2 : Sq * Sq ≤ 0.575 * Y * Sq := mul_le_mul_of_nonneg_right h1 hS
  have h3 : Y * Sq ≤ Y * (0.575 * Y) := mul_le_mul_of_nonneg_left h1 (by linarith)
  nlinarith

lemma final_I (Y Sq : ℝ) (hY : 10 ^ 14 ≤ Y) (h : 33 * Y ^ 2 ≤ 100 * Sq ^ 2) :
    2.5313 * Y ^ 2 + 10 ^ 12 * (Y + 1) ≤ 1.95 * (Y ^ 2 + Sq ^ 2) := by
  nlinarith

theorem upper : ∀ᶠ x : ℕ in Filter.atTop, ((P x).card : ℝ) ≤ 1.95 * x := by
  refine Filter.eventually_atTop.mpr ⟨rosen (10 ^ 28), fun x hx => ?_⟩
  have h0 : 0 ∈ S x := mem_S.mpr ⟨Nat.zero_le _, zero_mem⟩
  set y := (S x).max' ⟨0, h0⟩ with hydef
  have hyS : y ∈ S x := max'_mem _ _
  have hyx : y ≤ x := (mem_S.mp hyS).1
  have hyA : y ∈ A := (mem_S.mp hyS).2
  have hM : 10 ^ 28 ≤ y := by
    have hmem : rosen (10 ^ 28) ∈ S x := mem_S.mpr ⟨hx, ⟨_, rfl⟩⟩
    exact (rosen_strictMono.le_apply (x := 10 ^ 28)).trans (le_max' _ _ hmem)
  have hy1 : 1 ≤ y := by omega
  obtain ⟨s, hs⟩ : ∃ s, x = y + s := ⟨x - y, by omega⟩
  have hno : ∀ z ∈ A, z ≤ y + s → z ≤ y := by
    intro z hz hzx
    exact le_max' _ z (mem_S.mpr ⟨by omega, hz⟩)
  have hY : (10:ℝ) ^ 14 ≤ Real.sqrt y := by
    apply Real.le_sqrt_of_sq_le
    have : ((10 ^ 28 : ℕ) : ℝ) ≤ y := by exact_mod_cast hM
    push_cast at this; nlinarith
  have hyq := Real.sq_sqrt (Nat.cast_nonneg y : (0:ℝ) ≤ y)
  have hsq := Real.sq_sqrt (Nat.cast_nonneg s : (0:ℝ) ≤ s)
  have hS0 := Real.sqrt_nonneg (s:ℝ)
  have key : ((P (y + s)).card : ℝ) ≤ 1.95 * ((y + s : ℕ) : ℝ) := by
    push_cast
    by_cases hc : 33 * y ≤ 100 * s
    · have h1 := boundI hyA hy1 hno (s := s)
      have h2 : (33:ℝ) * Real.sqrt y ^ 2 ≤ 100 * Real.sqrt s ^ 2 := by
        rw [hyq, hsq]; exact_mod_cast hc
      have := final_I _ _ hY h2
      rw [hyq, hsq] at this
      linarith
    · have h1 := boundII hyA hy1 hno (s := s) (by omega)
      have h2 : (100:ℝ) * Real.sqrt s ^ 2 ≤ 33 * Real.sqrt y ^ 2 := by
        rw [hyq, hsq]; exact_mod_cast (by omega : 100 * s ≤ 33 * y)
      have := final_II _ _ hY hS0 h2
      rw [hyq, hsq] at this
      linarith
  rw [← hs] at key
  exact key

end Rosen954

#print axioms Rosen954.upper
