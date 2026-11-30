import Mathlib

/-! A sum-free set `B` with `|#{pairs} - x| = O(x^θ)`.  See the end of the file for the main theorem. -/

open Real Finset

namespace Rosen954.SumFree

noncomputable section

/-- `c = 5/2 + 1/(2√2)`. -/
def c : ℝ := 5 / 2 + 1 / (2 * √2)
/-- `β = π/24`. -/
def β : ℝ := π / 24
def g (k : ℕ) : ℝ := β * ((k : ℝ) + c) ^ 2
def B : Set ℕ := {0, 1, 7} ∪ {n | ∃ k : ℕ, 1 ≤ k ∧ n = 3 * ⌊g k⌋₊ + 1}

lemma sqrt2_bounds : 1.4142 < √2 ∧ √2 < 1.4143 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma c_eq : c = 5 / 2 + √2 / 4 := by
  unfold c
  have h : (0:ℝ) < √2 := by positivity
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp
  nlinarith

lemma c_bounds : 2.8535 < c ∧ c < 2.8536 := by
  have := sqrt2_bounds
  rw [c_eq]; constructor <;> linarith [this.1, this.2]

lemma β_bounds : 0.13089 < β ∧ β < 0.1309 := by
  unfold β
  have := Real.pi_gt_d4; have := Real.pi_lt_d4
  constructor <;> linarith

lemma g_pos (k : ℕ) : 0 < g k := by
  unfold g
  have := β_bounds.1; have := c_bounds.1
  have : (0:ℝ) ≤ k := Nat.cast_nonneg k
  positivity

lemma g_strictMono : StrictMono g := by
  intro a b hab
  unfold g
  have hb : β > 0 := by linarith [β_bounds.1]
  have : (a : ℝ) < b := by exact_mod_cast hab
  have hc : 0 < c := by linarith [c_bounds.1]
  have ha : (0:ℝ) ≤ a := Nat.cast_nonneg a
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)) hb

/-- `g (k+1) - g k > 1` for `k ≥ 1`. -/
lemma g_succ_sub (k : ℕ) (hk : 1 ≤ k) : 1 < g (k + 1) - g k := by
  unfold g
  have := β_bounds.1; have := c_bounds.1
  have : (1:ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  nlinarith

/-- `u k = ⌊g k⌋₊`, `v k = 3 u k + 1`: the main elements of `B`. -/
def u (k : ℕ) : ℕ := ⌊g k⌋₊
def v (k : ℕ) : ℕ := 3 * u k + 1

lemma u_succ (k : ℕ) (hk : 1 ≤ k) : u k + 1 ≤ u (k + 1) := by
  unfold u
  have h := g_succ_sub k hk
  have h0 := g_pos k
  have : ⌊g k + 1⌋₊ ≤ ⌊g (k+1)⌋₊ := Nat.floor_le_floor (by linarith)
  rwa [Nat.floor_add_one h0.le] at this

lemma u_strictMonoOn {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : u a < u b := by
  induction b, hab using Nat.le_induction with
  | base => exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (u_succ a ha)
  | succ n hn ih => exact lt_of_lt_of_le ih (by have := u_succ n (by omega); omega)

lemma u_one : u 1 = 1 := by
  unfold u
  rw [Nat.floor_eq_iff (g_pos 1).le]
  unfold g
  have := β_bounds; have := c_bounds
  push_cast
  constructor <;> nlinarith

lemma u_two : u 2 = 3 := by
  unfold u
  rw [Nat.floor_eq_iff (g_pos 2).le]
  unfold g
  have := β_bounds; have := c_bounds
  push_cast
  constructor <;> nlinarith

lemma u_ge_three {k : ℕ} (hk : 2 ≤ k) : 3 ≤ u k := by
  rcases Nat.eq_or_lt_of_le hk with rfl | h
  · rw [u_two]
  · have := u_strictMonoOn (by norm_num : 1 ≤ 2) h; rw [u_two] at this; omega

lemma v_inj {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (h : v a = v b) : a = b := by
  unfold v at h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · have := u_strictMonoOn ha h1; omega
  · have := u_strictMonoOn hb h1; omega

lemma v_strictMonoOn {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : v a < v b := by
  unfold v; have := u_strictMonoOn ha hab; omega

lemma v_one : v 1 = 4 := by unfold v; rw [u_one]
lemma v_ge {k : ℕ} (hk : 2 ≤ k) : 10 ≤ v k := by unfold v; have := u_ge_three hk; omega
lemma v_ge_four {k : ℕ} (hk : 1 ≤ k) : 4 ≤ v k := by
  rcases Nat.eq_or_lt_of_le hk with rfl | h
  · rw [v_one]
  · have := v_ge (by omega : 2 ≤ k); omega
lemma v_ne_seven (k : ℕ) (hk : 1 ≤ k) : v k ≠ 7 := by
  rcases Nat.eq_or_lt_of_le hk with rfl | h
  · rw [v_one]; omega
  · have := v_ge (by omega : 2 ≤ k); omega
lemma v_mod (k : ℕ) : v k % 3 = 1 := by unfold v; omega

lemma mem_B {n : ℕ} : n ∈ B ↔ n = 0 ∨ n = 1 ∨ n = 7 ∨ ∃ k, 1 ≤ k ∧ n = v k := by
  unfold B v u
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
  tauto

lemma B_pos_mod {n : ℕ} (hn : n ∈ B) (h1 : 1 ≤ n) : n % 3 = 1 := by
  rcases mem_B.1 hn with h | h | h | ⟨k, _, rfl⟩
  · omega
  · omega
  · omega
  · exact v_mod k

theorem sumFree : ∀ a ∈ B, ∀ b ∈ B, ∀ d ∈ B, 1 ≤ a → 1 ≤ b → a + b ≠ d := by
  intro a ha b hb d hd h1 h2 h
  have := B_pos_mod ha h1; have := B_pos_mod hb h2
  have := B_pos_mod hd (by omega)
  omega

/-! ### The lattice count `Nlat` and its reduction to a sum of floors -/

/-- Height of the circle of radius `√2 s` over abscissa `u`. -/
def F (s u : ℝ) : ℝ := √(2 * s ^ 2 - u ^ 2)
/-- Top of the column `j`: lattice points `(j,k)` with `k ≤ Y s j`. -/
def Y (s j : ℝ) : ℝ := F s (j + c) - c

/-- Pairs `1 ≤ j ≤ k` with `(j+c)²+(k+c)² ≤ 2 s²`. -/
def Nlat (s : ℝ) : ℕ :=
  ((Icc 1 ⌈2 * s⌉₊ ×ˢ Icc 1 ⌈2 * s⌉₊).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ ((p.1 : ℝ) + c) ^ 2 + ((p.2 : ℝ) + c) ^ 2 ≤ 2 * s ^ 2).card

lemma c_pos : 0 < c := by linarith [c_bounds.1]

lemma F_sq {s u : ℝ} (h : u ^ 2 ≤ 2 * s ^ 2) : F s u ^ 2 = 2 * s ^ 2 - u ^ 2 :=
  Real.sq_sqrt (by linarith)

lemma F_nonneg (s u : ℝ) : 0 ≤ F s u := Real.sqrt_nonneg _

/-- Membership in the lattice region, column by column. -/
lemma mem_region {s : ℝ} (hs : 0 ≤ s) {j k : ℕ} (hj : 1 ≤ j) :
    (j ≤ k ∧ ((j : ℝ) + c) ^ 2 + ((k : ℝ) + c) ^ 2 ≤ 2 * s ^ 2) ↔
      (j ≤ ⌊s - c⌋₊ ∧ j ≤ k ∧ k ≤ ⌊Y s j⌋₊) := by
  have hc := c_pos
  constructor
  · rintro ⟨hjk, h⟩
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have h1 : ((j : ℝ) + c) ^ 2 ≤ s ^ 2 := by nlinarith
    have h2 : (j : ℝ) + c ≤ s := by
      have : 0 ≤ (j : ℝ) + c := by positivity
      exact abs_le_of_sq_le_sq' h1 hs |>.2
    refine ⟨Nat.le_floor (by linarith), hjk, Nat.le_floor ?_⟩
    have h3 : ((k : ℝ) + c) ^ 2 ≤ 2 * s ^ 2 - ((j : ℝ) + c) ^ 2 := by linarith
    unfold Y F
    have : (k : ℝ) + c ≤ √(2 * s ^ 2 - ((j : ℝ) + c) ^ 2) := Real.le_sqrt_of_sq_le h3
    linarith
  · rintro ⟨hJ, hjk, hk⟩
    refine ⟨hjk, ?_⟩
    have h2 : (j : ℝ) + c ≤ s := by
      have := Nat.le_floor_iff' (by omega) |>.1 hJ
      · linarith
    have h1 : ((j : ℝ) + c) ^ 2 ≤ s ^ 2 := by
      have : 0 ≤ (j : ℝ) + c := by positivity
      nlinarith
    have hk' : (k : ℝ) ≤ Y s j := (Nat.le_floor_iff' (by omega)).1 hk
    have h4 : (k : ℝ) + c ≤ F s ((j : ℝ) + c) := by unfold Y at hk'; linarith
    have h5 := F_sq (s := s) (u := (j : ℝ) + c) (by nlinarith)
    have h6 : 0 ≤ (k : ℝ) + c := by positivity
    nlinarith [F_nonneg s ((j : ℝ) + c)]

lemma le_Y {s : ℝ} (hs : 0 ≤ s) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ ⌊s - c⌋₊) : j ≤ ⌊Y s j⌋₊ := by
  have hc := c_pos
  have h2 : (j : ℝ) + c ≤ s := by
    have := (Nat.le_floor_iff' (by omega)).1 hJ
    linarith
  have h1 : ((j : ℝ) + c) ^ 2 ≤ s ^ 2 := by
    have : 0 ≤ (j : ℝ) + c := by positivity
    nlinarith
  have h5 := F_sq (s := s) (u := (j : ℝ) + c) (by nlinarith)
  have : (j : ℝ) + c ≤ F s ((j : ℝ) + c) := by
    apply le_of_sq_le_sq _ (F_nonneg _ _)
    nlinarith
  exact Nat.le_floor (by unfold Y; linarith)

lemma Y_le {s : ℝ} (hs : 0 ≤ s) (j : ℕ) : Y s j ≤ 2 * s := by
  have hc := c_pos
  have h := F_nonneg s ((j : ℝ) + c)
  have : F s ((j : ℝ) + c) ≤ 2 * s := by
    apply Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg ((j : ℝ) + c)]⟩
  unfold Y; linarith

lemma Nlat_eq {s : ℝ} (hs : 0 ≤ s) :
    Nlat s = ∑ j ∈ Icc 1 ⌊s - c⌋₊, (⌊Y s j⌋₊ + 1 - j) := by
  have hc := c_pos
  have e : ∑ j ∈ Icc 1 ⌊s - c⌋₊, (⌊Y s j⌋₊ + 1 - j) =
      ((Icc 1 ⌊s - c⌋₊).sigma fun j => Icc j ⌊Y s j⌋₊).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp
  rw [e, Nlat]
  refine Finset.card_nbij' (fun p => ⟨p.1, p.2⟩) (fun p => (p.1, p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨j, k⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨⟨⟨hj, _⟩, _, _⟩, hjk, h⟩ := hp
    have := (mem_region hs hj).1 ⟨hjk, h⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨⟨hj, this.1⟩, this.2.1, this.2.2⟩
  · rintro ⟨j, k⟩ hp
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hp
    obtain ⟨⟨hj, hJ⟩, hjk, hk⟩ := hp
    have hr := (mem_region hs hj).2 ⟨hJ, hjk, hk⟩
    have hkY : (k : ℝ) ≤ Y s j := (Nat.le_floor_iff' (by omega)).1 hk
    have hY := Y_le hs j
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    have hk2 : k ≤ ⌈2 * s⌉₊ := by
      have : (k : ℝ) ≤ ⌈2 * s⌉₊ := hkY.trans (hY.trans (Nat.le_ceil _))
      exact_mod_cast this
    exact ⟨⟨⟨hj, by omega⟩, by omega, hk2⟩, hr⟩
  · rintro ⟨j, k⟩ _; rfl
  · rintro ⟨j, k⟩ _; rfl

/-- Centered fractional part. -/
def psi (y : ℝ) : ℝ := Int.fract y - 1 / 2

lemma natFloor_eq {y : ℝ} (hy : 0 ≤ y) : (⌊y⌋₊ : ℝ) = y - 1 / 2 - psi y := by
  unfold psi
  have : (⌊y⌋₊ : ℝ) = ⌊y⌋ := by
    rw [← Int.natCast_floor_eq_floor hy]; simp
  rw [this]
  have := Int.floor_add_fract y
  linarith

lemma sum_Icc_id (J : ℕ) : ∑ j ∈ Icc 1 J, (j : ℝ) = J * (J + 1) / 2 := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

lemma Y_nonneg {s : ℝ} (hs : 0 ≤ s) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ ⌊s - c⌋₊) : 0 ≤ Y s j := by
  have := le_Y hs hj hJ
  have h : (j : ℝ) ≤ Y s j := (Nat.le_floor_iff' (by omega)).1 this
  linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

lemma Nlat_real {s : ℝ} (hs : 0 ≤ s) :
    (Nlat s : ℝ) = ∑ j ∈ Icc 1 ⌊s - c⌋₊, Y s j - (⌊s - c⌋₊ : ℝ) ^ 2 / 2
      - ∑ j ∈ Icc 1 ⌊s - c⌋₊, psi (Y s j) := by
  rw [Nlat_eq hs]
  push_cast
  have : ∀ j ∈ Icc 1 ⌊s - c⌋₊, ((⌊Y s j⌋₊ + 1 - j : ℕ) : ℝ) =
      (Y s j - psi (Y s j)) - 1 / 2 + 1 - j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have h1 := le_Y hs hj.1 hj.2
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [natFloor_eq (Y_nonneg hs hj.1 hj.2)]; ring
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_Icc_id]
  simp
  ring

/-! ### Trapezoid rule for concave functions -/

/-- Three-point concavity inequality. -/
lemma conc_three {S : Set ℝ} {f : ℝ → ℝ} (hf : ConcaveOn ℝ S f) {x y z : ℝ} (hx : x ∈ S)
    (hz : z ∈ S) (hxy : x ≤ y) (hyz : y ≤ z) :
    (z - y) * f x + (y - x) * f z ≤ (z - x) * f y := by
  rcases eq_or_lt_of_le (hxy.trans hyz) with h | h
  · have : y = x := le_antisymm (h ▸ hyz) hxy
    subst this; have : z = y := by linarith
    subst this; simp
  · have hzx : 0 < z - x := by linarith
    have ha : 0 ≤ (z - y) / (z - x) := div_nonneg (by linarith) hzx.le
    have hb : 0 ≤ (y - x) / (z - x) := div_nonneg (by linarith) hzx.le
    have hne : z - x ≠ 0 := hzx.ne'
    have hab : (z - y) / (z - x) + (y - x) / (z - x) = 1 := by field_simp; ring
    have key := hf.2 hx hz ha hb hab
    have e : ((z - y) / (z - x)) • x + ((y - x) / (z - x)) • z = y := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e] at key
    have this := key
    simp only [smul_eq_mul] at this
    have h2 : ((z - y) / (z - x) * f x + (y - x) / (z - x) * f z) * (z - x) ≤ f y * (z - x) :=
      mul_le_mul_of_nonneg_right this hzx.le
    have h3 : ((z - y) / (z - x) * f x + (y - x) / (z - x) * f z) * (z - x)
        = (z - y) * f x + (y - x) * f z := by field_simp
    linarith

lemma int_lin (A B : ℝ) : ∫ σ in (0:ℝ)..1, ((1 - σ) * A + σ * B) = (A + B) / 2 := by
  have h : ∀ σ : ℝ, (1 - σ) * A + σ * B = A + (B - A) * σ := fun σ => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul]
  simp [integral_id]
  ring

lemma int_quad (D : ℝ) : ∫ σ in (0:ℝ)..1, σ * (1 - σ) * D = D / 6 := by
  have h : ∀ σ : ℝ, σ * (1 - σ) * D = D * σ - D * σ ^ 2 := fun σ => by ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp [integral_id]
  ring

/-- One unit piece: the trapezoid and the telescoping correction. -/
lemma trap_piece {f : ℝ → ℝ} {top j : ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 top) f)
    (hcont : ContinuousOn f (Set.Icc 0 top)) (h0 : 1 ≤ j) (h1 : j + 2 ≤ top) :
    (f j + f (j + 1)) / 2 ≤ ∫ t in j..j + 1, f t ∧
    ∫ t in j..j + 1, f t ≤ (f j + f (j + 1)) / 2
      + ((f j - f (j - 1)) - (f (j + 2) - f (j + 1))) / 6 := by
  have hI : IntervalIntegrable f MeasureTheory.volume j (j + 1) :=
    (hcont.mono (by
      rw [Set.uIcc_of_le (by linarith)]
      exact Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
  have hsub : ∫ t in j..j + 1, f t = ∫ σ in (0:ℝ)..1, f (j + σ) := by
    rw [intervalIntegral.integral_comp_add_left (fun t => f t) j]
    simp
  have hmem : ∀ σ ∈ Set.Icc (0:ℝ) 1, j + σ ∈ Set.Icc (0:ℝ) top := fun σ hσ =>
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hcont' : ContinuousOn (fun σ => f (j + σ)) (Set.Icc 0 1) :=
    hcont.comp (continuousOn_const.add continuousOn_id) (fun σ hσ => hmem σ hσ)
  have hint' : IntervalIntegrable (fun σ => f (j + σ)) MeasureTheory.volume 0 1 :=
    (hcont'.mono (by rw [Set.uIcc_of_le (by norm_num)])).intervalIntegrable
  have pint1 : IntervalIntegrable (fun σ : ℝ => (1 - σ) * f j + σ * f (j + 1))
      MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have pint2 : IntervalIntegrable (fun σ : ℝ => (1 - σ) * f j + σ * f (j + 1)
      + σ * (1 - σ) * ((f j - f (j - 1)) - (f (j + 2) - f (j + 1)))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  rw [hsub]
  have lo : ∀ σ ∈ Set.Icc (0:ℝ) 1, (1 - σ) * f j + σ * f (j + 1) ≤ f (j + σ) := by
    intro σ hσ
    have := conc_three hf (x := j) (y := j + σ) (z := j + 1) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith [hσ.1]) (by linarith [hσ.2])
    nlinarith
  have up : ∀ σ ∈ Set.Icc (0:ℝ) 1, f (j + σ) ≤ (1 - σ) * f j + σ * f (j + 1)
      + σ * (1 - σ) * ((f j - f (j - 1)) - (f (j + 2) - f (j + 1))) := by
    intro σ hσ
    have A := conc_three hf (x := j - 1) (y := j) (z := j + σ) ⟨by linarith, by linarith⟩
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (by linarith) (by linarith [hσ.1])
    have Bq := conc_three hf (x := j + σ) (y := j + 1) (z := j + 2) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      ⟨by linarith, by linarith⟩ (by linarith [hσ.2]) (by linarith)
    have hσ1 := hσ.1; have hσ2 := hσ.2
    have A' : f (j + σ) ≤ f j + σ * (f j - f (j - 1)) := by
      have : f (j + σ) ≤ (1 + σ) * f j - σ * f (j - 1) := by nlinarith
      linarith
    have B' : f (j + σ) ≤ f (j + 1) - (1 - σ) * (f (j + 2) - f (j + 1)) := by nlinarith
    nlinarith [mul_nonneg hσ1 (sub_nonneg.2 hσ2)]
  constructor
  · have := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) pint1 hint' lo
    have e : ∫ σ in (0:ℝ)..1, ((1 - σ) * f j + σ * f (j + 1)) = (f j + f (j + 1)) / 2 := by
      exact int_lin _ _
    linarith
  · have := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1) hint' pint2 up
    have e : ∫ σ in (0:ℝ)..1, ((1 - σ) * f j + σ * f (j + 1)
        + σ * (1 - σ) * ((f j - f (j - 1)) - (f (j + 2) - f (j + 1))))
        = (f j + f (j + 1)) / 2 + ((f j - f (j - 1)) - (f (j + 2) - f (j + 1))) / 6 := by
      rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop), int_lin, int_quad]
    linarith

/-- Trapezoid rule for a concave `f`, summed over the columns `1..n+1`. -/
lemma trap_sum {f : ℝ → ℝ} {top : ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 top) f)
    (hcont : ContinuousOn f (Set.Icc 0 top)) (n : ℕ) (htop : (n : ℝ) + 2 ≤ top) :
    ∑ j ∈ Icc 1 (n + 1), f j - (f 1 + f ((n : ℝ) + 1)) / 2 ≤ ∫ t in (1:ℝ)..((n : ℝ) + 1), f t ∧
    ∫ t in (1:ℝ)..((n : ℝ) + 1), f t ≤ ∑ j ∈ Icc 1 (n + 1), f j - (f 1 + f ((n : ℝ) + 1)) / 2
      + (f 2 - f 0 + f n - f ((n : ℝ) + 2)) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (by push_cast at htop; linarith)
    have hp := trap_piece hf hcont (j := (n : ℝ) + 1) (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
      (by push_cast at htop; linarith)
    have hI : IntervalIntegrable f MeasureTheory.volume 1 ((n : ℝ) + 1) :=
      (hcont.mono (by
        rw [Set.uIcc_of_le (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)]
        exact Set.Icc_subset_Icc (by norm_num) (by push_cast at htop; linarith))).intervalIntegrable
    have hI2 : IntervalIntegrable f MeasureTheory.volume ((n : ℝ) + 1) ((n : ℝ) + 1 + 1) :=
      (hcont.mono (by
        rw [Set.uIcc_of_le (by linarith)]
        exact Set.Icc_subset_Icc (by have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith)
          (by push_cast at htop; linarith))).intervalIntegrable
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hI hI2
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have e1 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    have e2 : (n : ℝ) + 1 + 1 + 1 = (n : ℝ) + 3 := by ring
    have e3 : (n : ℝ) + 1 - 1 = n := by ring
    rw [e1] at hsplit hp ⊢
    rw [e3] at hp
    have e4 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
    rw [e4] at hp ⊢
    constructor <;> linarith [ih.1, ih.2, hp.1, hp.2]

/-- The column height `Y s` is concave on `[0, √2 s - c]`. -/
lemma Y_concave (s : ℝ) (hs : 0 ≤ s) : ConcaveOn ℝ (Set.Icc 0 (√2 * s - c)) (Y s) := by
  have hc := c_pos
  have h2 : (0:ℝ) ≤ √2 := Real.sqrt_nonneg _
  have hR : (√2 * s) ^ 2 = 2 * s ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  refine ⟨convex_Icc _ _, ?_⟩
  intro t1 ht1 t2 ht2 a b ha hb hab
  simp only [smul_eq_mul]
  have hx : 0 ≤ t1 + c := by linarith [ht1.1]
  have hy : 0 ≤ t2 + c := by linarith [ht2.1]
  have hx' : t1 + c ≤ √2 * s := by linarith [ht1.2]
  have hy' : t2 + c ≤ √2 * s := by linarith [ht2.2]
  have hxs : (t1 + c) ^ 2 ≤ 2 * s ^ 2 := by rw [← hR]; exact pow_le_pow_left₀ hx hx' 2
  have hys : (t2 + c) ^ 2 ≤ 2 * s ^ 2 := by rw [← hR]; exact pow_le_pow_left₀ hy hy' 2
  have hp := F_sq hxs
  have hq := F_sq hys
  set p := F s (t1 + c)
  set q := F s (t2 + c)
  have key : (a * p + b * q) ^ 2 + (a * (t1 + c) + b * (t2 + c)) ^ 2
      = (a + b) ^ 2 * (2 * s ^ 2) - a * b * ((p - q) ^ 2 + ((t1 + c) - (t2 + c)) ^ 2) := by
    linear_combination (a ^ 2 + a * b) * hp + (b ^ 2 + a * b) * hq
  have hle : (a * p + b * q) ^ 2 ≤ 2 * s ^ 2 - (a * (t1 + c) + b * (t2 + c)) ^ 2 := by
    rw [hab] at key
    nlinarith [mul_nonneg (mul_nonneg ha hb) (add_nonneg (sq_nonneg (p - q))
      (sq_nonneg ((t1 + c) - (t2 + c))))]
  have hge : a * p + b * q ≤ F s (a * t1 + b * t2 + c) := by
    have : a * (t1 + c) + b * (t2 + c) = a * t1 + b * t2 + c := by
      have : c = (a + b) * c := by rw [hab]; ring
      linarith
    rw [← this]
    exact Real.le_sqrt_of_sq_le hle
  unfold Y
  have : a * (F s (t1 + c) - c) + b * (F s (t2 + c) - c) = a * p + b * q - c := by
    have : c = (a + b) * c := by rw [hab]; ring
    simp only [p, q]; linarith
  rw [this]
  linarith

lemma Y_continuous (s : ℝ) : Continuous (Y s) := by
  unfold Y F; fun_prop

/-! ### Antiderivative of the circle -/

/-- `Phi s w = ∫_0^w F s`. -/
def Phi (s w : ℝ) : ℝ := (w * F s w + 2 * s ^ 2 * Real.arcsin (w / (√2 * s))) / 2

lemma hasDerivAt_Phi {s w : ℝ} (hs : 0 < s) (hw : |w| < √2 * s) : HasDerivAt (Phi s) (F s w) w := by
  set R := √2 * s with hRdef
  have hR0 : 0 < R := by positivity
  have hR : R ^ 2 = 2 * s ^ 2 := by
    rw [hRdef, mul_pow, Real.sq_sqrt (by norm_num)]
  have hw2 : w ^ 2 < R ^ 2 := by
    have := sq_lt_sq' (abs_lt.1 hw).1 (abs_lt.1 hw).2
    exact this
  set S := √(R ^ 2 - w ^ 2) with hS
  have hSpos : 0 < S := Real.sqrt_pos.2 (by linarith)
  have hS2 : S ^ 2 = R ^ 2 - w ^ 2 := Real.sq_sqrt (by linarith)
  have hFS : F s w = S := by unfold F; rw [hS, ← hR]
  have hq : √(1 - (w / R) ^ 2) = S / R := by
    rw [show 1 - (w / R) ^ 2 = (R ^ 2 - w ^ 2) / R ^ 2 by field_simp, Real.sqrt_div (by linarith),
      Real.sqrt_sq hR0.le]
  have hSdef : S = √(2 * s ^ 2 - w ^ 2) := by rw [hS, hR]
  have hF : HasDerivAt (F s) (-w / S) w := by
    have h0 : HasDerivAt (fun w => 2 * s ^ 2 - w ^ 2) (-(2 * w)) w := by
      simpa using ((hasDerivAt_pow 2 w).const_sub (2 * s ^ 2))
    have := h0.sqrt (by rw [← hR]; linarith)
    refine this.congr_deriv ?_
    rw [← hSdef]; field_simp
  have h1 : HasDerivAt (fun w => w * F s w) (1 * F s w + w * (-w / S)) w :=
    (hasDerivAt_id' w).mul hF
  have h2 : HasDerivAt (fun w => Real.arcsin (w / R)) (1 / (S / R) / R) w := by
    have hne : w / R ≠ 1 ∧ w / R ≠ -1 := by
      constructor <;> intro h
      · have := (div_eq_iff hR0.ne').1 h; nlinarith
      · have := (div_eq_iff hR0.ne').1 h; nlinarith
    have := (Real.hasDerivAt_arcsin hne.2 hne.1).comp w ((hasDerivAt_id' w).div_const R)
    rw [hq] at this
    exact this.congr_deriv (by field_simp)
  have h3 := (h1.add (h2.const_mul (2 * s ^ 2))).div_const 2
  show HasDerivAt (fun w => (w * F s w + 2 * s ^ 2 * Real.arcsin (w / R)) / 2) _ w
  refine h3.congr_deriv ?_
  rw [hFS]
  have : 2 * s ^ 2 = R ^ 2 := hR.symm
  rw [this]
  field_simp
  nlinarith [hS2]

lemma F_continuous (s : ℝ) : Continuous (F s) := by unfold F; fun_prop

lemma int_F {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < √2 * s) :
    ∫ u in a..b, F s u = Phi s b - Phi s a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro u hu
    rw [Set.uIcc_of_le hab] at hu
    apply hasDerivAt_Phi hs
    rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
  · exact (F_continuous s).intervalIntegrable (μ := MeasureTheory.volume) _ _

lemma Phi_zero (s : ℝ) : Phi s 0 = 0 := by simp [Phi]

lemma Phi_s {s : ℝ} (hs : 0 < s) : Phi s s = s ^ 2 / 2 + π * s ^ 2 / 4 := by
  unfold Phi F
  have h1 : 2 * s ^ 2 - s ^ 2 = s ^ 2 := by ring
  rw [h1, Real.sqrt_sq hs.le]
  have h2 : s / (√2 * s) = √2 / 2 := by
    have : (0:ℝ) < √2 := by positivity
    field_simp
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [h2, ← Real.sin_pi_div_four, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

lemma F_le {s : ℝ} (hs : 0 < s) (u : ℝ) : F s u ≤ √2 * s := by
  unfold F
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith [sq_nonneg u]

lemma F_ge {s : ℝ} (hs : 0 < s) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ √2 * s) :
    √2 * s - u ^ 2 / (√2 * s) ≤ F s u := by
  have hR0 : 0 < √2 * s := by positivity
  have hR : (√2 * s) ^ 2 = 2 * s ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have h1 : u ^ 2 ≤ (√2 * s) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  unfold F
  rw [← hR]
  set R := √2 * s
  have hv : R * (u ^ 2 / R) = u ^ 2 := by field_simp
  have hv0 : 0 ≤ u ^ 2 / R := by positivity
  have hvu : u ^ 2 / R ≤ u := by
    rw [div_le_iff₀ hR0]; nlinarith
  apply Real.le_sqrt_of_sq_le
  nlinarith

lemma F_near {s η : ℝ} (hs : 1 ≤ s) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    s - 1 ≤ F s (s - η) ∧ F s (s - η) ≤ s + 1 := by
  unfold F
  constructor
  · apply Real.le_sqrt_of_sq_le; nlinarith
  · apply Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

lemma Phi_near {s η : ℝ} (hs : 2 ≤ s) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    η * (s - 1) ≤ Phi s s - Phi s (s - η) ∧ Phi s s - Phi s (s - η) ≤ η * (s + 1) := by
  have hs0 : 0 < s := by linarith
  have h2 : (0:ℝ) < √2 := by positivity
  have hsr : s < √2 * s := by
    have : 1 < √2 := by linarith [sqrt2_bounds.1]
    nlinarith
  have := int_F hs0 (a := s - η) (b := s) (by linarith) (by linarith) hsr
  rw [← this]
  have hc : ∀ u ∈ Set.uIcc (s - η) s, s - 1 ≤ F s u ∧ F s u ≤ s + 1 := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    have := F_near (s := s) (η := s - u) (by linarith) (by linarith [hu.2]) (by linarith [hu.1])
    simpa using this
  have hint : IntervalIntegrable (F s) MeasureTheory.volume (s - η) s := (F_continuous s).intervalIntegrable _ _
  constructor
  · have := intervalIntegral.integral_mono_on (by linarith : s - η ≤ s)
      (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable (fun _ : ℝ => s - 1) MeasureTheory.volume (s - η) s)
      hint (fun u hu => (hc u (by rwa [Set.uIcc_of_le (by linarith)])).1)
    simp at this; nlinarith
  · have := intervalIntegral.integral_mono_on (by linarith : s - η ≤ s) hint
      (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable (fun _ : ℝ => s + 1) MeasureTheory.volume (s - η) s)
      (fun u hu => (hc u (by rwa [Set.uIcc_of_le (by linarith)])).2)
    simp at this; nlinarith

lemma Phi_small {s a : ℝ} (hs : 0 < s) (h0 : 0 ≤ a) (h1 : a < √2 * s) :
    √2 * s * a - a ^ 3 / (3 * (√2 * s)) ≤ Phi s a ∧ Phi s a ≤ √2 * s * a := by
  have hR0 : 0 < √2 * s := by positivity
  have := int_F hs (le_refl 0) h0 h1
  rw [Phi_zero, sub_zero] at this
  rw [← this]
  have hint : IntervalIntegrable (F s) MeasureTheory.volume 0 a := (F_continuous s).intervalIntegrable _ _
  constructor
  · have := intervalIntegral.integral_mono_on h0
      (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable (fun u : ℝ => √2 * s - u ^ 2 / (√2 * s)) MeasureTheory.volume 0 a)
      hint (fun u hu => F_ge hs hu.1 (by linarith [hu.2]))
    have e : ∫ u in (0:ℝ)..a, (√2 * s - u ^ 2 / (√2 * s)) = √2 * s * a - a ^ 3 / (3 * (√2 * s)) := by
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      simp [div_eq_mul_inv, intervalIntegral.integral_mul_const, integral_pow]
      field_simp
      ring
    linarith
  · have := intervalIntegral.integral_mono_on h0 hint
      (by apply Continuous.intervalIntegrable; fun_prop : IntervalIntegrable (fun _ : ℝ => √2 * s) MeasureTheory.volume 0 a)
      (fun u hu => F_le hs u)
    simp at this; linarith

/-- `∫_1^J Y s` in terms of `Phi`. -/
lemma int_Y {s : ℝ} (hs : 0 < s) {J : ℝ} (hJ1 : 1 ≤ J) (hJs : J + c < √2 * s) :
    ∫ t in (1:ℝ)..J, Y s t = Phi s (J + c) - Phi s (1 + c) - c * (J - 1) := by
  have hc := c_pos
  have h1 : ∫ t in (1:ℝ)..J, Y s t = (∫ t in (1:ℝ)..J, F s (t + c)) - c * (J - 1) := by
    have hF : IntervalIntegrable (fun t : ℝ => F s (t + c)) MeasureTheory.volume 1 J :=
      ((F_continuous s).comp (by fun_prop : Continuous fun t : ℝ => t + c)).intervalIntegrable _ _
    have hC : IntervalIntegrable (fun _ : ℝ => c) MeasureTheory.volume 1 J :=
      continuous_const.intervalIntegrable _ _
    have : ∫ t in (1:ℝ)..J, Y s t = ∫ t in (1:ℝ)..J, (F s (t + c) - c) := rfl
    rw [this, intervalIntegral.integral_sub hF hC]
    simp
    ring
  rw [h1, intervalIntegral.integral_comp_add_right (fun u => F s u) c,
    int_F hs (by linarith) (by linarith) hJs]

lemma Y_one_bounds {s : ℝ} (hs : 30 ≤ s) :
    √2 * s - c - (1 + c) ^ 2 / (√2 * s) ≤ Y s 1 ∧ Y s 1 ≤ √2 * s - c := by
  have hc := c_pos
  have h2 := sqrt2_bounds
  have hR : 0 < √2 * s := by positivity
  have hle : 1 + c ≤ √2 * s := by nlinarith [c_bounds.2]
  have := F_ge (s := s) (by linarith) (u := 1 + c) (by linarith) hle
  have := F_le (s := s) (by linarith) (1 + c)
  unfold Y
  constructor <;> linarith

lemma c_mul_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : c * η ≤ 3 := by
  have := c_bounds; nlinarith

lemma sq_le_one_of_le {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) : η ^ 2 ≤ 1 := by nlinarith

lemma c_sq_bounds : c ^ 2 ≤ 8.2 ∧ 8.1 ≤ c ^ 2 := by
  have := c_bounds; constructor <;> nlinarith

lemma F_near2 {s δ : ℝ} (hs : 3 ≤ s) (h0 : -1 ≤ δ) (h1 : δ ≤ 2) :
    s - 3 ≤ F s (s - δ) ∧ F s (s - δ) ≤ s + 2 := by
  unfold F
  constructor
  · apply Real.le_sqrt_of_sq_le; nlinarith
  · apply Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩

lemma Y_small_bounds {s : ℝ} (hs : 30 ≤ s) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2) :
    √2 * s - c - 1 ≤ Y s t ∧ Y s t ≤ √2 * s - c := by
  have hc := c_pos
  have h2 := sqrt2_bounds
  have hcb := c_bounds
  have hR : 0 < √2 * s := by positivity
  have hle : t + c ≤ √2 * s := by nlinarith
  have hA := F_ge (s := s) (by linarith) (u := t + c) (by linarith) hle
  have hB := F_le (s := s) (by linarith) (t + c)
  have hq : (t + c) ^ 2 / (√2 * s) ≤ 1 := by
    rw [div_le_one hR]; nlinarith
  unfold Y
  constructor <;> linarith


lemma sumY_approx {s : ℝ} (hs : 30 ≤ s) :
    |∑ j ∈ Icc 1 ⌊s - c⌋₊, Y s j - (⌊s - c⌋₊ : ℝ) ^ 2 / 2
      - (π * s ^ 2 / 4 - ((c + 1 / 2) * √2 - 1 / 2) * s)| ≤ 40 := by
  have hc := c_pos
  have hcb := c_bounds
  have h2 := sqrt2_bounds
  have hs0 : 0 < s := by linarith
  have hR : 0 < √2 * s := by positivity
  obtain ⟨n, hn⟩ : ∃ n, ⌊s - c⌋₊ = n + 1 := ⟨⌊s - c⌋₊ - 1, by
    have : 1 ≤ ⌊s - c⌋₊ := Nat.le_floor (by push_cast; linarith)
    omega⟩
  have hf1 : ((⌊s - c⌋₊ : ℕ) : ℝ) ≤ s - c := Nat.floor_le (by linarith)
  have hf2 : s - c < ((⌊s - c⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one (s - c)
  rw [hn] at hf1 hf2 ⊢
  push_cast at hf1 hf2 ⊢
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = s - c - ((n : ℝ) + 1) := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by linarith
  have hη1 : η < 1 := by linarith
  have hJ : (n : ℝ) + 1 = s - c - η := by linarith
  have hn1 : (25:ℝ) < n := by linarith
  have htop : (n : ℝ) + 2 ≤ √2 * s - c := by nlinarith
  obtain ⟨hT1, hT2⟩ := trap_sum (Y_concave s hs0.le) (Y_continuous s).continuousOn n htop
  have hI := int_Y hs0 (J := (n : ℝ) + 1) (by linarith) (by rw [hJ]; nlinarith)
  have hP := Phi_near (s := s) (η := η) (by linarith) hη0 hη1.le
  have hPs := Phi_s hs0
  have hP1 := Phi_small hs0 (a := 1 + c) (by linarith) (by nlinarith)
  have hY1 := Y_one_bounds hs
  -- the value at the right end
  have hYJ : s - 1 - c ≤ Y s ((n : ℝ) + 1) ∧ Y s ((n : ℝ) + 1) ≤ s + 1 - c := by
    have := F_near (s := s) (η := η) (by linarith) hη0 hη1.le
    unfold Y
    have e : (n : ℝ) + 1 + c = s - η := by linarith
    rw [e]; constructor <;> linarith [this.1, this.2]
  have e1 : (n : ℝ) + 1 + c = s - η := by linarith
  rw [e1] at hI
  have hE0 := Y_small_bounds hs (t := 0) le_rfl (by norm_num)
  have hE2 := Y_small_bounds hs (t := 2) (by norm_num) le_rfl
  have hEn : s - 3 - c ≤ Y s n ∧ Y s n ≤ s + 2 - c := by
    have := F_near2 (s := s) (δ := η + 1) (by linarith) (by linarith) (by linarith)
    unfold Y
    have e : (n : ℝ) + c = s - (η + 1) := by linarith
    rw [e]; constructor <;> linarith [this.1, this.2]
  have hEn2 : s - 3 - c ≤ Y s ((n : ℝ) + 2) ∧ Y s ((n : ℝ) + 2) ≤ s + 2 - c := by
    have := F_near2 (s := s) (δ := η - 1) (by linarith) (by linarith) (by linarith)
    unfold Y
    have e : (n : ℝ) + 2 + c = s - (η - 1) := by linarith
    rw [e]; constructor <;> linarith [this.1, this.2]
  have ha1 : (1 + c) ^ 2 / (√2 * s) ≤ 1 := by rw [div_le_one hR]; nlinarith
  have ha3 : (1 + c) ^ 3 / (3 * (√2 * s)) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  rw [abs_le]
  have hJ' : ((n : ℝ) + 1) ^ 2 = (s - c - η) ^ 2 := by rw [hJ]
  have hnn : (n : ℝ) = s - c - η - 1 := by linarith
  have hcn : c * ((n : ℝ) + 1 - 1) = c * (s - c - η - 1) := by rw [hnn]; ring
  have hcη0 : 0 ≤ c * η := mul_nonneg hc.le hη0
  have hcη1 : c * η ≤ 3 := c_mul_le hη0 hη1.le
  have hη2 : η ^ 2 ≤ 1 := sq_le_one_of_le hη0 hη1.le
  have hη2' : 0 ≤ η ^ 2 := sq_nonneg _
  have hc2 := c_sq_bounds
  clear hn hf1 hf2 hη hJ hn1 htop hnn e1 hs0 hR
  generalize ∑ j ∈ Icc 1 (n + 1), Y s j = SY at *
  generalize ∫ t in (1:ℝ)..((n : ℝ) + 1), Y s t = I at *
  generalize Phi s (s - η) = P1 at *
  generalize Phi s (1 + c) = P2 at *
  generalize Phi s s = P3 at *
  generalize Y s 1 = y1 at *
  generalize Y s ((n : ℝ) + 1) = yJ at *
  generalize Y s 0 = y0 at *
  generalize Y s 2 = y2 at *
  generalize Y s n = yn at *
  generalize Y s ((n : ℝ) + 2) = yn2 at *
  generalize (1 + c) ^ 2 / (√2 * s) = q1 at *
  generalize (1 + c) ^ 3 / (3 * (√2 * s)) = q3 at *
  constructor
  · linarith
  · linarith

/-! ### Decomposing the pairs of `B` -/

open scoped Classical in
/-- The pairs counted by the theorem, as a finset. -/
def Pset (x : ℕ) : Finset (ℕ × ℕ) :=
  ((range (x + 1)) ×ˢ (range (x + 1))).filter
    fun p => p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x

lemma natCard_eq (x : ℕ) :
    Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x}
      = (Pset x).card := by
  classical
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨by omega, by omega⟩, h1, h2, h3, h4, h5⟩
  · rintro ⟨_, h⟩; exact h

lemma le_v (k : ℕ) (hk : 1 ≤ k) : k ≤ v k := by
  have : ∀ n, 1 ≤ n → n ≤ u n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [u_one]
    | succ n hn ih => have := u_succ n hn; omega
  have := this k hk; unfold v; omega

lemma v_le_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : v a ≤ v b ↔ a ≤ b := by
  constructor
  · intro h; by_contra hh; push Not at hh
    have := v_strictMonoOn hb hh; omega
  · intro h
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact le_rfl
    · exact (v_strictMonoOn ha h).le

open scoped Classical in
/-- Number of main elements `v k ≤ x - a`. -/
def cnt (x a : ℕ) : ℕ := ((Icc 1 x).filter (fun k => v k + a ≤ x)).card

open scoped Classical in
def cnt7 (x : ℕ) : ℕ := ((Icc 1 x).filter (fun k => 7 ≤ v k ∧ v k + 7 ≤ x)).card

open scoped Classical in
/-- Pairs of main elements. -/
def Dc (x : ℕ) : ℕ :=
  ((Icc 1 x ×ˢ Icc 1 x).filter (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ v p.1 + v p.2 ≤ x)).card

open scoped Classical in
lemma Pset_bounds (x : ℕ) :
    cnt x 0 + cnt x 1 + cnt7 x + Dc x ≤ (Pset x).card ∧
    (Pset x).card ≤ cnt x 0 + cnt x 1 + cnt7 x + Dc x + 6 := by
  unfold cnt cnt7 Dc
  set S0 := ((Icc 1 x).filter (fun k => v k + 0 ≤ x)).image (fun k => (0, v k)) with hS0
  set S1 := ((Icc 1 x).filter (fun k => v k + 1 ≤ x)).image (fun k => (1, v k)) with hS1
  set S7 := ((Icc 1 x).filter (fun k => 7 ≤ v k ∧ v k + 7 ≤ x)).image (fun k => (7, v k)) with hS7
  set Sm := ((Icc 1 x ×ˢ Icc 1 x).filter (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ v p.1 + v p.2 ≤ x)).image
    (fun p => (v p.1, v p.2)) with hSm
  have c0 : S0.card = ((Icc 1 x).filter (fun k => v k + 0 ≤ x)).card :=
    Finset.card_image_of_injOn (fun a ha b hb h => by
      simp only [Prod.mk.injEq] at h; exact v_inj (by simp at ha; omega) (by simp at hb; omega) h.2)
  have c1 : S1.card = ((Icc 1 x).filter (fun k => v k + 1 ≤ x)).card :=
    Finset.card_image_of_injOn (fun a ha b hb h => by
      simp only [Prod.mk.injEq] at h; exact v_inj (by simp at ha; omega) (by simp at hb; omega) h.2)
  have c7 : S7.card = ((Icc 1 x).filter (fun k => 7 ≤ v k ∧ v k + 7 ≤ x)).card :=
    Finset.card_image_of_injOn (fun a ha b hb h => by
      simp only [Prod.mk.injEq] at h; exact v_inj (by simp at ha; omega) (by simp at hb; omega) h.2)
  have cm : Sm.card = ((Icc 1 x ×ˢ Icc 1 x).filter
      (fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ v p.1 + v p.2 ≤ x)).card :=
    Finset.card_image_of_injOn (fun a ha b hb h => by
      simp only [Prod.mk.injEq] at h
      simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_Icc, Set.mem_ofPred_eq] at ha hb
      exact Prod.ext (v_inj (by omega) (by omega) h.1) (v_inj (by omega) (by omega) h.2))
  rw [← c0, ← c1, ← c7, ← cm]
  have hsub : S0 ∪ S1 ∪ S7 ∪ Sm ⊆ Pset x := by
    intro p hp
    simp only [Finset.mem_union, hS0, hS1, hS7, hSm, Finset.mem_image, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_product] at hp
    simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    rcases hp with ((⟨k, ⟨hk, h⟩, rfl⟩ | ⟨k, ⟨hk, h⟩, rfl⟩) | ⟨k, ⟨hk, h⟩, rfl⟩) | ⟨⟨j, k⟩, ⟨⟨⟨hj, hj'⟩, hk, hk'⟩, hjk, h⟩, rfl⟩
    · have := v_ge_four hk.1
      exact ⟨⟨by omega, by omega⟩, mem_B.2 (Or.inl rfl), mem_B.2 (Or.inr (Or.inr (Or.inr ⟨k, hk.1, rfl⟩))), by omega, by omega, by omega⟩
    · have := v_ge_four hk.1
      exact ⟨⟨by omega, by omega⟩, mem_B.2 (Or.inr (Or.inl rfl)), mem_B.2 (Or.inr (Or.inr (Or.inr ⟨k, hk.1, rfl⟩))), by omega, by omega, by omega⟩
    · exact ⟨⟨by omega, by omega⟩, mem_B.2 (Or.inr (Or.inr (Or.inl rfl))), mem_B.2 (Or.inr (Or.inr (Or.inr ⟨k, hk.1, rfl⟩))), by omega, by omega, by omega⟩
    · have h1 : 4 ≤ v (j, k).2 := v_ge_four hk
      have h2 : 4 ≤ v (j, k).1 := v_ge_four hj
      have h3 : v (j, k).1 + v (j, k).2 ≤ x := h
      exact ⟨⟨by omega, by omega⟩, mem_B.2 (Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))),
        mem_B.2 (Or.inr (Or.inr (Or.inr ⟨k, hk, rfl⟩))), (v_le_iff hj hk).2 hjk, by omega, h⟩
  have hdisj : Disjoint (S0 ∪ S1 ∪ S7) Sm ∧ Disjoint (S0 ∪ S1) S7 ∧ Disjoint S0 S1 := by
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_union, hS0, hS1, hS7, hSm, Finset.mem_image, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_product] at hp hq
      obtain ⟨⟨j, k⟩, ⟨⟨⟨hj, _⟩, hk, _⟩, _, _⟩, rfl⟩ := hq
      have h1 : 4 ≤ v j := v_ge_four hj
      have h2 : v j ≠ 7 := v_ne_seven j hj
      rcases hp with ((⟨k', _, e⟩ | ⟨k', _, e⟩) | ⟨k', _, e⟩) <;>
        simp only [Prod.mk.injEq] at e <;> omega
    · rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_union, hS0, hS1, hS7, Finset.mem_image] at hp hq
      obtain ⟨k, _, rfl⟩ := hq
      rcases hp with ⟨k', _, e⟩ | ⟨k', _, e⟩ <;> simp only [Prod.mk.injEq] at e <;> omega
    · rw [Finset.disjoint_left]
      intro p hp hq
      simp only [hS0, hS1, Finset.mem_image] at hp hq
      obtain ⟨k, _, rfl⟩ := hq
      obtain ⟨k', _, e⟩ := hp
      simp only [Prod.mk.injEq] at e; omega
  constructor
  · calc S0.card + S1.card + S7.card + Sm.card
        = (S0 ∪ S1 ∪ S7 ∪ Sm).card := by
          rw [Finset.card_union_of_disjoint hdisj.1, Finset.card_union_of_disjoint hdisj.2.1,
            Finset.card_union_of_disjoint hdisj.2.2]
      _ ≤ (Pset x).card := Finset.card_le_card hsub
  · set Exc : Finset (ℕ × ℕ) := {(0, 1), (0, 7), (1, 1), (1, 7), (7, 7), (4, 7)} with hExc
    have hsup : Pset x ⊆ (S0 ∪ S1 ∪ S7 ∪ Sm) ∪ Exc := by
      intro p hp
      simp only [Pset, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hp1, hp2⟩, ha, hb, hab, hb1, hsum⟩ := hp
      obtain ⟨a, b⟩ := p
      simp only at ha hb hab hb1 hsum hp1 hp2
      have m0 : ∀ k, 1 ≤ k → v k + 0 ≤ x → (0, v k) ∈ (S0 ∪ S1 ∪ S7 ∪ Sm) ∪ Exc := by
        intro k hk h
        have : (0, v k) ∈ S0 := Finset.mem_image.2 ⟨k, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨hk, by have := le_v k hk; omega⟩, h⟩, rfl⟩
        simp [this]
      have m1 : ∀ k, 1 ≤ k → v k + 1 ≤ x → (1, v k) ∈ (S0 ∪ S1 ∪ S7 ∪ Sm) ∪ Exc := by
        intro k hk h
        have : (1, v k) ∈ S1 := Finset.mem_image.2 ⟨k, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨hk, by have := le_v k hk; omega⟩, h⟩, rfl⟩
        simp [this]
      have m7 : ∀ k, 1 ≤ k → 7 ≤ v k → v k + 7 ≤ x → (7, v k) ∈ (S0 ∪ S1 ∪ S7 ∪ Sm) ∪ Exc := by
        intro k hk h7 h
        have : (7, v k) ∈ S7 := Finset.mem_image.2 ⟨k, Finset.mem_filter.2
          ⟨Finset.mem_Icc.2 ⟨hk, by have := le_v k hk; omega⟩, h7, h⟩, rfl⟩
        simp [this]
      have mm : ∀ j k, 1 ≤ j → j ≤ k → v j + v k ≤ x → (v j, v k) ∈ (S0 ∪ S1 ∪ S7 ∪ Sm) ∪ Exc := by
        intro j k hj hjk h
        have : (v j, v k) ∈ Sm := Finset.mem_image.2 ⟨(j, k), Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨hj, by have := le_v k (by omega); have := le_v j hj; omega⟩,
            Finset.mem_Icc.2 ⟨by omega, by have := le_v k (by omega); omega⟩⟩, hjk, h⟩, rfl⟩
        simp [this]
      have mx : ∀ q ∈ Exc, q ∈ (S0 ∪ S1 ∪ S7 ∪ Sm) ∪ Exc := fun q hq => Finset.mem_union_right _ hq
      rcases mem_B.1 ha with rfl | rfl | rfl | ⟨j, hj, rfl⟩ <;>
        rcases mem_B.1 hb with rfl | rfl | rfl | ⟨k, hk, rfl⟩
      · omega
      · exact mx _ (by simp [hExc])
      · exact mx _ (by simp [hExc])
      · exact m0 k hk (by omega)
      · omega
      · exact mx _ (by simp [hExc])
      · exact mx _ (by simp [hExc])
      · exact m1 k hk (by omega)
      · omega
      · omega
      · exact mx _ (by simp [hExc])
      · exact m7 k hk (by omega) (by omega)
      · have := v_ge_four hj; omega
      · have := v_ge_four hj; omega
      · have h1 := v_ne_seven j hj
        have : j = 1 := by
          by_contra hne
          have := v_ge (by omega : 2 ≤ j); omega
        subst this
        exact mx _ (by simp [hExc, v_one])
      · exact mm j k hj ((v_le_iff hj hk).1 hab) hsum
    have h1 := Finset.card_le_card hsup
    have h2 := Finset.card_union_le (S0 ∪ S1 ∪ S7 ∪ Sm) Exc
    have h3 : Exc.card ≤ 6 := by
      rw [hExc]; exact Finset.card_le_six
    have h4 : (S0 ∪ S1 ∪ S7 ∪ Sm).card ≤ S0.card + S1.card + S7.card + Sm.card := by
      calc (S0 ∪ S1 ∪ S7 ∪ Sm).card ≤ (S0 ∪ S1 ∪ S7).card + Sm.card := Finset.card_union_le _ _
        _ ≤ (S0 ∪ S1).card + S7.card + Sm.card := by
          have := Finset.card_union_le (S0 ∪ S1) S7; omega
        _ ≤ S0.card + S1.card + S7.card + Sm.card := by
          have := Finset.card_union_le S0 S1; omega
    omega

/-! ### The count `Nlat` up to the sum of `psi` -/

/-- The oscillating part. -/
def Spsi (s : ℝ) : ℝ := ∑ j ∈ Icc 1 ⌊s - c⌋₊, psi (Y s j)

lemma const_eq : (c + 1 / 2) * √2 - 1 / 2 = 3 * √2 := by
  rw [c_eq]
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith

lemma Nlat_approx {s : ℝ} (hs : 30 ≤ s) :
    |(Nlat s : ℝ) - (π * s ^ 2 / 4 - 3 * √2 * s)| ≤ 40 + |Spsi s| := by
  have h := sumY_approx hs
  rw [const_eq] at h
  rw [Nlat_real (by linarith)]
  unfold Spsi
  have := abs_le.1 h
  rw [abs_le]
  have hh := abs_nonneg (∑ j ∈ Icc 1 ⌊s - c⌋₊, psi (Y s j))
  have := neg_abs_le (∑ j ∈ Icc 1 ⌊s - c⌋₊, psi (Y s j))
  have := le_abs_self (∑ j ∈ Icc 1 ⌊s - c⌋₊, psi (Y s j))
  constructor <;> linarith

/-! ### Counting the main elements -/

/-- `√(τ/β)`: the radius, in the `u = k + c` coordinate, at level `τ`. -/
def Rt (τ : ℝ) : ℝ := √(τ / β)

lemma β_pos : 0 < β := by linarith [β_bounds.1]

lemma g_lt_iff {k : ℕ} {τ : ℝ} : g k < τ ↔ (k : ℝ) + c < Rt τ := by
  have hk : 0 ≤ (k : ℝ) + c := by have := c_pos; positivity
  unfold g Rt
  rw [Real.lt_sqrt hk, lt_div_iff₀ β_pos]
  constructor <;> intro h <;> linarith [mul_comm β (((k : ℝ) + c) ^ 2)]

lemma u_le_iff {k m : ℕ} : u k ≤ m ↔ g k < (m : ℝ) + 1 := by
  unfold u
  rw [← Nat.lt_succ_iff, Nat.floor_lt (g_pos k).le]
  push_cast; rfl

open scoped Classical in
lemma cnt_eq {x a : ℕ} (hxa : 1 + a ≤ x) :
    cnt x a = ⌈Rt ((((x - 1 - a) / 3 : ℕ) : ℝ) + 1) - c⌉₊ - 1 := by
  unfold cnt
  set m := (x - 1 - a) / 3 with hm
  have : (Icc 1 x).filter (fun k => v k + a ≤ x) = Ico 1 ⌈Rt ((m : ℝ) + 1) - c⌉₊ := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    have key : ∀ k : ℕ, 1 ≤ k → (v k + a ≤ x ↔ (k : ℝ) < Rt ((m : ℝ) + 1) - c) := by
      intro k hk
      have h1 : v k + a ≤ x ↔ u k ≤ m := by
        unfold v; omega
      rw [h1, u_le_iff, g_lt_iff]
      constructor <;> intro h <;> linarith
    constructor
    · rintro ⟨⟨hk1, _⟩, h⟩
      exact ⟨hk1, Nat.lt_ceil.2 ((key k hk1).1 h)⟩
    · rintro ⟨hk1, h⟩
      have h' := (key k hk1).2 (Nat.lt_ceil.1 h)
      have := le_v k hk1
      exact ⟨⟨hk1, by omega⟩, h'⟩
  rw [this, Nat.card_Ico]

lemma cnt_bounds {x a : ℕ} (hxa : 1 + a ≤ x) (hRt : c + 1 ≤ Rt ((((x - 1 - a) / 3 : ℕ) : ℝ) + 1)) :
    Rt ((((x - 1 - a) / 3 : ℕ) : ℝ) + 1) - c - 1 ≤ cnt x a ∧
    (cnt x a : ℝ) ≤ Rt ((((x - 1 - a) / 3 : ℕ) : ℝ) + 1) - c := by
  rw [cnt_eq hxa]
  set ρ := Rt ((((x - 1 - a) / 3 : ℕ) : ℝ) + 1) - c with hρ
  have h1 : 1 ≤ ⌈ρ⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  rw [Nat.cast_sub h1]
  have := Nat.le_ceil ρ
  have := Nat.ceil_lt_add_one (a := ρ) (by linarith)
  push_cast
  constructor <;> linarith

open scoped Classical in
lemma cnt7_bounds (x : ℕ) : cnt7 x ≤ cnt x 7 ∧ cnt x 7 ≤ cnt7 x + 1 := by
  unfold cnt cnt7
  constructor
  · apply Finset.card_le_card
    intro k hk; simp only [Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.2⟩
  · have : (Icc 1 x).filter (fun k => v k + 7 ≤ x) ⊆
        insert 1 ((Icc 1 x).filter (fun k => 7 ≤ v k ∧ v k + 7 ≤ x)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert] at hk ⊢
      by_cases h : k = 1
      · exact Or.inl h
      · right
        have := v_ge (by omega : 2 ≤ k)
        exact ⟨hk.1, by omega, hk.2⟩
    calc _ ≤ (insert 1 ((Icc 1 x).filter (fun k => 7 ≤ v k ∧ v k + 7 ≤ x))).card :=
          Finset.card_le_card this
      _ ≤ _ := Finset.card_insert_le _ _

/-- Radius parameter `s` of the circle at level `τ`: `2 s² = τ/β`. -/
def sτ (τ : ℝ) : ℝ := √(τ / (2 * β))

lemma sτ_sq {τ : ℝ} (hτ : 0 ≤ τ) : 2 * sτ τ ^ 2 = τ / β := by
  unfold sτ
  rw [Real.sq_sqrt (by have := β_pos; positivity)]
  field_simp

lemma sτ_nonneg (τ : ℝ) : 0 ≤ sτ τ := Real.sqrt_nonneg _

lemma sqrt2_sτ {τ : ℝ} (hτ : 0 ≤ τ) : √2 * sτ τ = Rt τ := by
  unfold sτ Rt
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  have := β_pos
  field_simp

lemma region_iff {τ : ℝ} (hτ : 0 ≤ τ) (j k : ℕ) :
    ((j : ℝ) + c) ^ 2 + ((k : ℝ) + c) ^ 2 ≤ 2 * sτ τ ^ 2 ↔ g j + g k ≤ τ := by
  rw [sτ_sq hτ, le_div_iff₀ β_pos]
  unfold g
  constructor <;> intro h <;> nlinarith

lemma u_add_le {j k m : ℕ} (h : g j + g k ≤ (m : ℝ) + 1 / 2) : u j + u k ≤ m := by
  have h1 : (u j : ℝ) ≤ g j := Nat.floor_le (g_pos j).le
  have h2 : (u k : ℝ) ≤ g k := Nat.floor_le (g_pos k).le
  by_contra hh
  have : (m : ℝ) + 1 ≤ u j + u k := by exact_mod_cast (by omega : m + 1 ≤ u j + u k)
  linarith

lemma g_add_le {j k m : ℕ} (h : u j + u k ≤ m) : g j + g k ≤ (m : ℝ) + 2 := by
  have h1 : g j < (u j : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2 : g k < (u k : ℝ) + 1 := Nat.lt_floor_add_one _
  have : ((u j + u k : ℕ) : ℝ) ≤ m := by exact_mod_cast h
  push_cast at this
  linarith

open scoped Classical in
lemma Dc_ge {x : ℕ} (hx : 2 ≤ x) :
    Nlat (sτ ((((x - 2) / 3 : ℕ) : ℝ) + 1 / 2)) ≤ Dc x := by
  unfold Nlat Dc
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  obtain ⟨⟨⟨hj, _⟩, hk, _⟩, hjk, h⟩ := hp
  have hτ : (0:ℝ) ≤ (((x - 2) / 3 : ℕ) : ℝ) + 1 / 2 := by positivity
  have := (region_iff hτ p.1 p.2).1 h
  have hu := u_add_le this
  have hv : v p.1 + v p.2 ≤ x := by unfold v; omega
  have := le_v p.2 hk; have := le_v p.1 hj
  exact ⟨⟨⟨hj, by omega⟩, hk, by omega⟩, hjk, hv⟩

open scoped Classical in
lemma Dc_le {x : ℕ} (hx : 2 ≤ x) :
    Dc x ≤ Nlat (sτ ((((x - 2) / 3 : ℕ) : ℝ) + 2)) := by
  unfold Nlat Dc
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  obtain ⟨⟨⟨hj, _⟩, hk, _⟩, hjk, h⟩ := hp
  have hτ : (0:ℝ) ≤ (((x - 2) / 3 : ℕ) : ℝ) + 2 := by positivity
  have hu : u p.1 + u p.2 ≤ (x - 2) / 3 := by unfold v at h; omega
  have hg := g_add_le hu
  have hreg := (region_iff hτ p.1 p.2).2 (by linarith)
  have hs0 := sτ_nonneg ((((x - 2) / 3 : ℕ) : ℝ) + 2)
  set s := sτ ((((x - 2) / 3 : ℕ) : ℝ) + 2)
  have hc := c_pos
  have hk' : (p.2 : ℝ) + c ≤ 2 * s := by
    have h1 : ((p.2 : ℝ) + c) ^ 2 ≤ (2 * s) ^ 2 := by nlinarith [sq_nonneg ((p.1 : ℝ) + c)]
    have := abs_le_of_sq_le_sq' h1 (by linarith)
    linarith [this.2]
  have hk2 : p.2 ≤ ⌈2 * s⌉₊ := by
    have : (p.2 : ℝ) ≤ ⌈2 * s⌉₊ := by linarith [Nat.le_ceil (2 * s)]
    exact_mod_cast this
  exact ⟨⟨⟨hj, by omega⟩, hk, hk2⟩, hjk, hreg⟩

lemma sqrt_close {a b δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ δ) :
    |√a - √b| ≤ √δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h
  have h1 := abs_le.1 h
  have e1 := Real.sq_sqrt hδ; have e2 := Real.sq_sqrt ha; have e3 := Real.sq_sqrt hb
  have s1 := Real.sqrt_nonneg a; have s2 := Real.sqrt_nonneg b; have s3 := Real.sqrt_nonneg δ
  rw [abs_le]
  constructor
  · have : √b ≤ √a + √δ := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg s1 s3]
    linarith
  · have : √a ≤ √b + √δ := by
      apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      nlinarith [mul_nonneg s2 s3]
    linarith

lemma Rt_close {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : |a - b| ≤ 3) : |Rt a - Rt b| ≤ 5 := by
  have hβ := β_pos
  have := sqrt_close (a := a / β) (b := b / β) (δ := 25) (by positivity) (by positivity) (by
    rw [← sub_div, abs_div, abs_of_pos hβ, div_le_iff₀ hβ]
    have := β_bounds.1
    nlinarith)
  have h5 : √(25:ℝ) = 5 := by
    rw [show (25:ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h5] at this
  exact this

lemma Rt_ge {τ : ℝ} (h : 30 ≤ τ) : 15 ≤ Rt τ := by
  unfold Rt
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ β_pos]
  have := β_bounds.2
  nlinarith

lemma Nlat_main {τ : ℝ} (hτ : 240 ≤ τ) :
    |(Nlat (sτ τ) : ℝ) - (3 * τ - 3 * Rt τ)| ≤ 40 + |Spsi (sτ τ)| := by
  have hτ0 : 0 ≤ τ := by linarith
  have hs : 30 ≤ sτ τ := by
    have h1 := sτ_sq hτ0
    have hβ := β_bounds
    have : 900 ≤ sτ τ ^ 2 := by
      have : 2 * sτ τ ^ 2 = τ / β := h1
      rw [eq_div_iff β_pos.ne'] at this
      nlinarith
    nlinarith [sτ_nonneg τ]
  have h := Nlat_approx hs
  have e1 : π * sτ τ ^ 2 / 4 = 3 * τ := by
    have h1 := sτ_sq hτ0
    have hβ := β_pos
    have : sτ τ ^ 2 = τ / (2 * β) := by field_simp at h1 ⊢; linarith
    rw [this]; unfold β; field_simp; norm_num
  have e2 : 3 * √2 * sτ τ = 3 * Rt τ := by rw [mul_assoc, sqrt2_sτ hτ0]
  rw [e1, e2] at h
  exact h

set_option maxHeartbeats 1600000 in
/-- The pair count differs from `x` by a constant and the two oscillating sums. -/
theorem count_close {x : ℕ} (hx : 1000 ≤ x) :
    |(Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x} : ℝ) - x|
      ≤ 140 + |Spsi (sτ ((((x - 2) / 3 : ℕ) : ℝ) + 1 / 2))|
        + |Spsi (sτ ((((x - 2) / 3 : ℕ) : ℝ) + 2))| := by
  rw [natCard_eq]
  obtain ⟨hP1, hP2⟩ := Pset_bounds x
  set m2 := (x - 2) / 3 with hm2
  have hm2' : 3 * m2 ≤ x - 2 ∧ x - 2 < 3 * m2 + 3 := by omega
  have hm2x : 332 ≤ m2 := by omega
  -- the counts of main elements
  have hc0 := cnt_bounds (x := x) (a := 0) (by omega) (by
    have := Rt_ge (τ := ((((x - 1 - 0) / 3 : ℕ) : ℝ) + 1)) (by
      have : (332:ℝ) ≤ (((x - 1 - 0) / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 332 ≤ (x - 1 - 0) / 3)
      linarith)
    have := c_bounds.2; linarith)
  have hc1 := cnt_bounds (x := x) (a := 1) (by omega) (by
    have := Rt_ge (τ := ((((x - 1 - 1) / 3 : ℕ) : ℝ) + 1)) (by
      have : (332:ℝ) ≤ (((x - 1 - 1) / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 332 ≤ (x - 1 - 1) / 3)
      linarith)
    have := c_bounds.2; linarith)
  have hc7 := cnt_bounds (x := x) (a := 7) (by omega) (by
    have := Rt_ge (τ := ((((x - 1 - 7) / 3 : ℕ) : ℝ) + 1)) (by
      have : (330:ℝ) ≤ (((x - 1 - 7) / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 330 ≤ (x - 1 - 7) / 3)
      linarith)
    have := c_bounds.2; linarith)
  obtain ⟨h7a, h7b⟩ := cnt7_bounds x
  -- the pair counts
  have hD1 := Dc_ge (x := x) (by omega)
  have hD2 := Dc_le (x := x) (by omega)
  have hm2r : (332:ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hm2x
  have hN1 := Nlat_main (τ := (m2 : ℝ) + 1 / 2) (by linarith)
  have hN2 := Nlat_main (τ := (m2 : ℝ) + 2) (by linarith)
  -- closeness of the radii
  have n0 : (x - 1 - 0) / 3 = m2 ∨ (x - 1 - 0) / 3 = m2 + 1 := by omega
  have n1 : (x - 1 - 1) / 3 = m2 := by omega
  have n7 : (x - 1 - 7) / 3 + 2 = m2 := by omega
  have hx3 : 3 * (m2 : ℝ) ≤ (x : ℝ) - 2 ∧ (x : ℝ) - 2 < 3 * m2 + 3 := by
    constructor
    · have : ((3 * m2 : ℕ) : ℝ) ≤ ((x - 2 : ℕ) : ℝ) := by exact_mod_cast hm2'.1
      push_cast [Nat.cast_sub (by omega : 2 ≤ x)] at this; linarith
    · have : ((x - 2 : ℕ) : ℝ) < ((3 * m2 + 3 : ℕ) : ℝ) := by exact_mod_cast hm2'.2
      push_cast [Nat.cast_sub (by omega : 2 ≤ x)] at this; linarith
  have r0 : |Rt ((((x - 1 - 0) / 3 : ℕ) : ℝ) + 1) - Rt ((m2 : ℝ) + 1 / 2)| ≤ 5 := by
    apply Rt_close (by positivity) (by positivity)
    rcases n0 with h | h <;> rw [h] <;> [skip; push_cast] <;> rw [abs_le] <;> constructor <;> linarith
  have r1 : |Rt ((((x - 1 - 1) / 3 : ℕ) : ℝ) + 1) - Rt ((m2 : ℝ) + 1 / 2)| ≤ 5 := by
    apply Rt_close (by positivity) (by positivity)
    rw [n1, abs_le]; constructor <;> linarith
  have r7 : |Rt ((((x - 1 - 7) / 3 : ℕ) : ℝ) + 1) - Rt ((m2 : ℝ) + 1 / 2)| ≤ 5 := by
    apply Rt_close (by positivity) (by positivity)
    have : (((x - 1 - 7) / 3 : ℕ) : ℝ) + 2 = m2 := by exact_mod_cast n7
    rw [abs_le]; constructor <;> linarith
  have r2 : |Rt ((m2 : ℝ) + 2) - Rt ((m2 : ℝ) + 1 / 2)| ≤ 5 := by
    apply Rt_close (by positivity) (by positivity)
    rw [abs_le]; constructor <;> linarith
  have e0 : |((((x - 1 - 0) / 3 : ℕ) : ℝ) + 1) - ((m2 : ℝ) + 1 / 2)| ≤ 3 := by
    rcases n0 with h | h <;> rw [h] <;> [skip; push_cast] <;> rw [abs_le] <;> constructor <;> linarith
  have hP1' : (((cnt x 0 + cnt x 1 + cnt7 x + Dc x : ℕ)) : ℝ) ≤ (Pset x).card := by exact_mod_cast hP1
  have hP2' : ((Pset x).card : ℝ) ≤ ((cnt x 0 + cnt x 1 + cnt7 x + Dc x + 6 : ℕ) : ℝ) := by exact_mod_cast hP2
  have h7a' : (cnt7 x : ℝ) ≤ cnt x 7 := by exact_mod_cast h7a
  have h7b' : (cnt x 7 : ℝ) ≤ cnt7 x + 1 := by exact_mod_cast h7b
  have hD1' : (Nlat (sτ ((m2 : ℝ) + 1 / 2)) : ℝ) ≤ Dc x := by exact_mod_cast hD1
  have hD2' : (Dc x : ℝ) ≤ Nlat (sτ ((m2 : ℝ) + 2)) := by exact_mod_cast hD2
  push_cast at hP1' hP2'
  have hcc := c_bounds
  have a1 := abs_le.1 hN1
  have a2 := abs_le.1 hN2
  have b1 := abs_le.1 r1; have b7 := abs_le.1 r7; have b2 := abs_le.1 r2
  have b0 := abs_le.1 r0
  have q1 := abs_nonneg (Spsi (sτ ((m2 : ℝ) + 1 / 2)))
  have q2 := abs_nonneg (Spsi (sτ ((m2 : ℝ) + 2)))
  rw [abs_le]
  constructor <;> linarith [hc0.1, hc0.2, hc1.1, hc1.2, hc7.1, hc7.2]

lemma abs_psi_le (y : ℝ) : |psi y| ≤ 1 / 2 := by
  unfold psi
  have := Int.fract_nonneg y; have := Int.fract_lt_one y
  rw [abs_le]; constructor <;> linarith

/-- Trivial bound on the oscillating sum. -/
lemma Spsi_trivial {s : ℝ} (hs : 0 ≤ s) : |Spsi s| ≤ s / 2 := by
  unfold Spsi
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (1 / 2 : ℝ)) (fun (j : ℕ) _ => abs_psi_le (Y s (j : ℝ)))).trans ?_
  simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have : (⌊s - c⌋₊ : ℝ) ≤ s := (Nat.cast_le.2 (Nat.floor_le_floor (by linarith [c_pos]))).trans
    (Nat.floor_le hs)
  linarith

lemma sτ_le {τ : ℝ} (hτ : 0 ≤ τ) : sτ τ ≤ 2 * √τ := by
  unfold sτ
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hτ, div_le_iff₀ (by linarith [β_pos])]
  have := β_bounds.1; nlinarith

/-- Fallback: the error is `O(√x)`. -/
theorem count_sqrt {x : ℕ} (hx : 1000 ≤ x) :
    |(Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x} : ℝ) - x|
      ≤ 140 + 2 * √x := by
  have h := count_close hx
  set m2 := (x - 2) / 3
  have hx3 : 3 * (m2 : ℝ) ≤ (x : ℝ) := by
    have : 3 * m2 ≤ x := by omega
    exact_mod_cast this
  have hxr : (1000 : ℝ) ≤ x := by exact_mod_cast hx
  have b1 : |Spsi (sτ ((m2 : ℝ) + 1 / 2))| ≤ √x := by
    have h0 : (0:ℝ) ≤ (m2 : ℝ) + 1 / 2 := by positivity
    have := Spsi_trivial (sτ_nonneg ((m2 : ℝ) + 1 / 2))
    have h2 := sτ_le h0
    have : √((m2 : ℝ) + 1 / 2) ≤ √x := Real.sqrt_le_sqrt (by linarith)
    linarith
  have b2 : |Spsi (sτ ((m2 : ℝ) + 2))| ≤ √x := by
    have h0 : (0:ℝ) ≤ (m2 : ℝ) + 2 := by positivity
    have := Spsi_trivial (sτ_nonneg ((m2 : ℝ) + 2))
    have h2 := sτ_le h0
    have : √((m2 : ℝ) + 2) ≤ √x := Real.sqrt_le_sqrt (by linarith)
    linarith
  linarith

lemma count_le (x : ℕ) :
    Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x} ≤ (x + 1) ^ 2 := by
  classical
  rw [natCard_eq]
  calc (Pset x).card ≤ (range (x + 1) ×ˢ range (x + 1)).card := Finset.card_le_card (by
        intro p hp; simp only [Pset, Finset.mem_filter] at hp; exact hp.1)
    _ = (x + 1) ^ 2 := by simp [sq]

theorem main_half : (∀ a ∈ B, ∀ b ∈ B, ∀ d ∈ B, 1 ≤ a → 1 ≤ b → a + b ≠ d) ∧
    ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
      |(Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x} : ℝ) - x|
        ≤ C * (x : ℝ) ^ (1 / 2 : ℝ) := by
  refine ⟨sumFree, 2000000, fun x hx => ?_⟩
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hsq : (x : ℝ) ^ (1 / 2 : ℝ) = √x := (Real.sqrt_eq_rpow _).symm
  rw [hsq]
  have h1 : (1 : ℝ) ≤ √x := by rw [Real.one_le_sqrt]; exact hxr
  by_cases hbig : 1000 ≤ x
  · have := count_sqrt hbig
    nlinarith
  · push Not at hbig
    have hc := count_le x
    have hc' : (Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x} : ℝ)
        ≤ ((x : ℝ) + 1) ^ 2 := by exact_mod_cast hc
    have hx1000 : (x : ℝ) ≤ 1000 := by exact_mod_cast hbig.le
    rw [abs_le]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x})]

/-! ### Power saving for the oscillating sum

Everything in this section is about `psi` and abstract sequences. -/

/-- Hermite's identity `∑_{r<d} ⌊w + r/d⌋ = ⌊d w⌋`. -/
lemma hermite (d : ℕ) (hd : 0 < d) (w : ℝ) :
    ∑ r ∈ range d, ⌊w + (r : ℝ) / d⌋ = ⌊(d : ℝ) * w⌋ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set n := ⌊w⌋ with hn
  set t := Int.fract w with ht
  have hw : w = n + t := (Int.floor_add_fract w).symm
  have ht0 : 0 ≤ t := Int.fract_nonneg w
  have ht1 : t < 1 := Int.fract_lt_one w
  set k := ⌊(d : ℝ) * t⌋ with hk
  have hk1 : (k : ℝ) ≤ d * t := Int.floor_le _
  have hk2 : (d : ℝ) * t < k + 1 := Int.lt_floor_add_one _
  have hk0 : 0 ≤ k := Int.floor_nonneg.2 (by positivity)
  have hkd : k ≤ d := by
    have : (k : ℝ) < d := by nlinarith
    exact_mod_cast this.le
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, (k' : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
  have hk'd : k' ≤ d := by omega
  have h1 : ∀ r ∈ range d, ⌊w + (r : ℝ) / d⌋ = n + if d - k' ≤ r then 1 else 0 := by
    intro r hr
    have hr' : r < d := Finset.mem_range.1 hr
    have hrd : (r : ℝ) / d < 1 := by rw [div_lt_one hd']; exact_mod_cast hr'
    have hr0 : (0 : ℝ) ≤ (r : ℝ) / d := by positivity
    have e : w + (r : ℝ) / d = (n : ℝ) + (t + (r : ℝ) / d) := by rw [hw]; ring
    rw [e, Int.floor_intCast_add]
    congr 1
    have hk'r : (k' : ℝ) = k := by exact_mod_cast hk'
    split_ifs with h
    · rw [Int.floor_eq_iff]
      constructor
      · have : (d : ℝ) - k' ≤ r := by
          have : d - k' ≤ r := h
          have : ((d - k' : ℕ) : ℝ) ≤ r := by exact_mod_cast this
          rw [Nat.cast_sub hk'd] at this; exact this
        have : (1 : ℝ) ≤ t + r / d := by
          rw [← sub_nonneg]
          have : (t + r / d - 1) * d = d * t + r - d := by field_simp
          have h2 : 0 ≤ (t + r / d - 1) * d := by rw [this]; linarith
          exact nonneg_of_mul_nonneg_left h2 hd'
        push_cast; linarith
      · push_cast; linarith
    · rw [Int.floor_eq_iff]
      constructor
      · push_cast; linarith
      · have : (r : ℝ) + k' + 1 ≤ d := by
          have : r + k' + 1 ≤ d := by omega
          exact_mod_cast this
        have : t + r / d < 1 := by
          have h2 : (t + r / d) * d < d := by
            have : (t + r / d) * d = d * t + r := by field_simp
            rw [this]; linarith
          by_contra hh; push Not at hh; nlinarith
        push_cast; linarith
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_boole]
  have hcard : (((range d).filter (fun r => d - k' ≤ r)).card : ℤ) = k := by
    have : (range d).filter (fun r => d - k' ≤ r) = Ico (d - k') d := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [this, Nat.card_Ico, ← hk']; omega
  have e2 : ⌊(d : ℝ) * w⌋ = d * n + k := by
    have : (d : ℝ) * w = ((d * n : ℤ) : ℝ) + d * t := by rw [hw]; push_cast; ring
    rw [this, Int.floor_intCast_add]
  rw [e2]
  push_cast
  rw [hcard]

lemma psi_add_int (y : ℝ) (z : ℤ) : psi (y + z) = psi y := by
  unfold psi; rw [Int.fract_add_intCast]

/-- A complete residue system: `∑_{r<d} psi (w + r/d) = psi (d w)`. -/
lemma sum_psi_residues (d : ℕ) (hd : 0 < d) (w : ℝ) :
    ∑ r ∈ range d, psi (w + (r : ℝ) / d) = psi ((d : ℝ) * w) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ∀ r ∈ range d, psi (w + (r : ℝ) / d) = (w + (r : ℝ) / d - ⌊w + (r : ℝ) / d⌋) - 1 / 2 := by
    intro r _; unfold psi; rw [← Int.self_sub_floor]
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h2 := hermite d hd w
  have h3 : ∑ r ∈ range d, ((⌊w + (r : ℝ) / d⌋ : ℤ) : ℝ) = ((⌊(d : ℝ) * w⌋ : ℤ) : ℝ) := by
    rw [← h2]; push_cast; rfl
  rw [h3]
  have h4 : ∑ r ∈ range d, (r : ℝ) / d = ((d : ℝ) - 1) / 2 := by
    rw [← Finset.sum_div]
    have := Finset.sum_range_id_mul_two d
    have h5 : ∑ r ∈ range d, (r : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
      have h6 : ((∑ r ∈ range d, r : ℕ) : ℝ) * 2 = (d * (d - 1) : ℕ) := by exact_mod_cast this
      push_cast [Nat.cast_sub (by omega : 1 ≤ d)] at h6
      linarith
    rw [h5]; field_simp
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [h4]
  unfold psi
  rw [← Int.self_sub_floor]
  field_simp
  ring

/-- Multiplying by a unit permutes the residues. -/
lemma sum_psi_prog (d : ℕ) (hd : 0 < d) (a : ℤ) (ha : IsCoprime a (d : ℤ)) (w : ℝ) :
    ∑ h ∈ range d, psi (w + ((a : ℝ) * h) / d) = psi ((d : ℝ) * w) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  set g : ℕ → ℕ := fun h => ((a * h) % (d : ℤ)).toNat with hg
  have hg_cast : ∀ h : ℕ, (((g h : ℕ) : ℤ)) = (a * h) % (d : ℤ) := fun h =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hdz.ne')
  have hg_lt : ∀ h, g h < d := fun h => by
    have := Int.emod_lt_of_pos (a * h) hdz
    have := hg_cast h; omega
  have step : ∀ h ∈ range d, psi (w + ((a : ℝ) * h) / d) = psi (w + ((g h : ℕ) : ℝ) / d) := by
    intro h _
    have e : ((a : ℝ) * h) / d = (((a * h) / (d : ℤ) : ℤ) : ℝ) + ((g h : ℕ) : ℝ) / d := by
      have := Int.mul_ediv_add_emod (a * h) (d : ℤ)  -- d * (ah / d) + ah % d = ah
      have h2 : (((d : ℤ) * ((a * h) / (d : ℤ)) + (a * h) % (d : ℤ) : ℤ) : ℝ) = ((a * h : ℤ) : ℝ) := by
        rw [this]
      rw [← hg_cast h] at h2
      push_cast at h2
      field_simp
      linarith
    have e2 : w + ((((a * h) / (d : ℤ) : ℤ) : ℝ) + ((g h : ℕ) : ℝ) / d)
        = (w + ((g h : ℕ) : ℝ) / d) + (((a * h) / (d : ℤ) : ℤ) : ℝ) := by ring
    rw [e, e2, psi_add_int]
  have hinj : Set.InjOn g (range d : Finset ℕ) := by
    intro h hh h' hh' hgg
    have hh1 : h < d := Finset.mem_range.1 hh
    have hh2 : h' < d := Finset.mem_range.1 hh'
    have e1 : (a * h) % (d : ℤ) = (a * h') % (d : ℤ) := by
      rw [← hg_cast h, ← hg_cast h']; exact congrArg _ hgg
    have h3 : (d : ℤ) ∣ a * h' - a * h := (Int.ModEq.dvd e1)
    have h4 : (d : ℤ) ∣ ((h' : ℤ) - h) := by
      have : (d : ℤ) ∣ ((h' : ℤ) - h) * a := by rw [mul_comm, mul_sub]; exact h3
      exact ha.symm.dvd_of_dvd_mul_right this
    have h5 : ((h' : ℤ) - h) = 0 := Int.eq_zero_of_abs_lt_dvd h4 (by
      rw [abs_lt]; constructor <;> omega)
    omega
  have himg : (range d).image g = range d := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨h, _, rfl⟩ := Finset.mem_image.1 hr
      exact Finset.mem_range.2 (hg_lt h)
    · rw [Finset.card_image_of_injOn hinj]
  rw [Finset.sum_congr rfl step, ← sum_psi_residues d hd w]
  calc ∑ h ∈ range d, psi (w + ((g h : ℕ) : ℝ) / d)
      = ∑ r ∈ (range d).image g, psi (w + (r : ℝ) / d) := (Finset.sum_image (f := fun r : ℕ => psi (w + (r : ℝ) / d)) hinj).symm
    _ = _ := by rw [himg]

lemma psi_eq (y : ℝ) : psi y = y - ⌊y⌋ - 1 / 2 := by
  unfold psi; rw [← Int.self_sub_floor]

/-- A block of `d` consecutive terms close to an arithmetic progression of step `a/d`
with `gcd (a, d) = 1` has `psi`-sum `O(1 + d ε)`. -/
lemma block_bound (d : ℕ) (hd : 0 < d) (a : ℤ) (ha : IsCoprime a (d : ℤ)) (w ε : ℝ)
    (hε : 0 ≤ ε) (z : ℕ → ℝ) (hz : ∀ h < d, |z h - (w + ((a : ℝ) * h) / d)| ≤ ε) :
    |∑ h ∈ range d, psi (z h)| ≤ 1 / 2 + 2 * d * ε := by
  have hup : ∑ h ∈ range d, psi (z h) ≤ 1 / 2 + 2 * d * ε := by
    have h1 : ∀ h ∈ range d, psi (z h) ≤ psi ((w - ε) + ((a : ℝ) * h) / d) + 2 * ε := by
      intro h hh
      have := abs_le.1 (hz h (Finset.mem_range.1 hh))
      have hf : ⌊(w - ε) + ((a : ℝ) * h) / d⌋ ≤ ⌊z h⌋ := Int.floor_le_floor (by linarith)
      have hf' : (⌊(w - ε) + ((a : ℝ) * h) / d⌋ : ℝ) ≤ ⌊z h⌋ := by exact_mod_cast hf
      rw [psi_eq, psi_eq]; linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, sum_psi_prog d hd a ha]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have := abs_psi_le ((d : ℝ) * (w - ε))
    have := (abs_le.1 this).2
    linarith
  have hlo : -(1 / 2 + 2 * d * ε) ≤ ∑ h ∈ range d, psi (z h) := by
    have h1 : ∀ h ∈ range d, psi ((w + ε) + ((a : ℝ) * h) / d) - 2 * ε ≤ psi (z h) := by
      intro h hh
      have := abs_le.1 (hz h (Finset.mem_range.1 hh))
      have hf : ⌊z h⌋ ≤ ⌊(w + ε) + ((a : ℝ) * h) / d⌋ := Int.floor_le_floor (by linarith)
      have hf' : (⌊z h⌋ : ℝ) ≤ ⌊(w + ε) + ((a : ℝ) * h) / d⌋ := by exact_mod_cast hf
      rw [psi_eq, psi_eq]; linarith
    refine le_trans ?_ (Finset.sum_le_sum h1)
    rw [Finset.sum_sub_distrib, sum_psi_prog d hd a ha]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have := abs_psi_le ((d : ℝ) * (w + ε))
    have := (abs_le.1 this).1
    linarith
  exact abs_le.2 ⟨hlo, hup⟩

/-- Dirichlet: `|α - a/d| ≤ 1/(d (N+1))` with `d ≤ N` and `gcd (a, d) = 1`. -/
lemma dirichlet (α : ℝ) (N : ℕ) (hN : 0 < N) :
    ∃ (a : ℤ) (d : ℕ), 0 < d ∧ d ≤ N ∧ IsCoprime a (d : ℤ) ∧
      |α - (a : ℝ) / d| ≤ 1 / ((d : ℝ) * ((N : ℝ) + 1)) := by
  obtain ⟨q, hq, hqd⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  refine ⟨q.num, q.den, q.den_pos, hqd, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    exact q.reduced
  · have : (q : ℝ) = (q.num : ℝ) / q.den := Rat.cast_def q
    rw [← this, mul_comm]; exact hq

section Seq

variable (y : ℕ → ℝ) (J : ℕ) (l1 l2 : ℝ)

/-- First difference. -/
def Dl (j : ℕ) : ℝ := y (j + 1) - y j

/-- Second differences are between `l1` and `l2` (and `Dl` lives in `[-2, 0]`). -/
structure SeqHyp : Prop where
  l1_nonneg : 0 ≤ l1
  l2_nonneg : 0 ≤ l2
  second : ∀ j, 1 ≤ j → j ≤ J → l1 ≤ Dl y j - Dl y (j + 1) ∧ Dl y j - Dl y (j + 1) ≤ l2
  slope : ∀ j, 1 ≤ j → j ≤ J → -2 ≤ Dl y j ∧ Dl y j ≤ 0

variable {y J l1 l2}

lemma SeqHyp.diff (H : SeqHyp y J l1 l2) {j0 : ℕ} (hj0 : 1 ≤ j0) :
    ∀ i, j0 + i ≤ J + 1 → (i : ℝ) * l1 ≤ Dl y j0 - Dl y (j0 + i) ∧
      Dl y j0 - Dl y (j0 + i) ≤ i * l2 := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := H.second (j0 + i) (by omega) (by omega)
    push_cast
    have e : j0 + (i + 1) = j0 + i + 1 := by ring
    rw [e]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma SeqHyp.taylor (H : SeqHyp y J l1 l2) {j0 : ℕ} (hj0 : 1 ≤ j0) :
    ∀ h, j0 + h ≤ J + 1 → |y (j0 + h) - y j0 - h * Dl y j0| ≤ l2 * h ^ 2 / 2 := by
  have hl2 : 0 ≤ l2 := H.l2_nonneg
  intro h
  induction h with
  | zero => intro _; simp
  | succ h ih =>
    intro hi
    have h1 := ih (by omega)
    have h2 := H.diff hj0 h (by omega)
    have e : y (j0 + (h + 1)) - y j0 - ((h + 1 : ℕ) : ℝ) * Dl y j0
        = (y (j0 + h) - y j0 - h * Dl y j0) + (Dl y (j0 + h) - Dl y j0) := by
      unfold Dl; push_cast; rw [show j0 + (h + 1) = j0 + h + 1 by ring]; ring
    rw [e]
    have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
    have := H.l1_nonneg
    rw [abs_le] at h1 ⊢
    push_cast
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, mul_nonneg hh this, mul_nonneg hh hl2]

end Seq

/-- Pairwise `d`-separated naturals inside a window of width `L`. -/
lemma card_sep_le {F : Finset ℕ} {d : ℕ} (hd : 0 < d) {L : ℝ} (hL : 0 ≤ L)
    (hsep : ∀ s ∈ F, ∀ s' ∈ F, s < s' → s + d ≤ s')
    (hspread : ∀ s ∈ F, ∀ s' ∈ F, s ≤ s' → ((s' : ℝ) - s) ≤ L) :
    (F.card : ℝ) ≤ L / d + 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases F.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  set m := F.min' hne with hm
  have hmF : m ∈ F := F.min'_mem hne
  have hle : ∀ s ∈ F, m ≤ s := fun s hs => F.min'_le s hs
  have hmap : ∀ s ∈ F, (s - m) / d ∈ Finset.range (⌊L / d⌋₊ + 1) := by
    intro s hs
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    have h1 := hspread m hmF s hs (hle s hs)
    calc (((s - m) / d : ℕ) : ℝ) ≤ ((s - m : ℕ) : ℝ) / d := Nat.cast_div_le
      _ ≤ L / d := by
        apply div_le_div_of_nonneg_right _ hd'.le
        rw [Nat.cast_sub (hle s hs)]; exact h1
  have hinj : Set.InjOn (fun s => (s - m) / d) (F : Set ℕ) := by
    intro s hs s' hs' h
    simp only at h
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h1 | h1
    · have h3 := hsep s hs s' hs' h1
      have h2 := hle s hs
      have h4 : (s - m + d) / d = (s - m) / d + 1 := Nat.add_div_right _ hd
      have h5 : (s - m + d) / d ≤ (s' - m) / d := Nat.div_le_div_right (by omega)
      omega
    · have h3 := hsep s' hs' s hs h1
      have h2 := hle s' hs'
      have h4 : (s' - m + d) / d = (s' - m) / d + 1 := Nat.add_div_right _ hd
      have h5 : (s' - m + d) / d ≤ (s - m) / d := Nat.div_le_div_right (by omega)
      omega
  have := Finset.card_le_card_of_injOn _ (fun s hs => hmap s hs) hinj
  simp only [Finset.card_range] at this
  have h5 : (⌊L / d⌋₊ : ℝ) ≤ L / d := Nat.floor_le (by positivity)
  calc (F.card : ℝ) ≤ ((⌊L / d⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ L / d + 1 := by push_cast; linarith

section Seq2

variable {y : ℕ → ℝ} {J : ℕ} {l1 l2 : ℝ}

/-- One block of the covering. -/
lemma SeqHyp.block (H : SeqHyp y J l1 l2) {N : ℕ} {j0 d : ℕ} (hj0 : 1 ≤ j0) (hd : 0 < d)
    (hjd : j0 + d ≤ J + 1) {a : ℤ} (ha : IsCoprime a (d : ℤ))
    (hDa : |Dl y j0 - (a : ℝ) / d| ≤ 1 / ((d : ℝ) * ((N : ℝ) + 1))) :
    |∑ h ∈ range d, psi (y (j0 + h))| ≤ 1 / 2 + 2 * d * (1 / ((N : ℝ) + 1) + l2 * d ^ 2 / 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hN : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hl2 := H.l2_nonneg
  refine block_bound d hd a ha (y j0) (1 / ((N : ℝ) + 1) + l2 * d ^ 2 / 2) (by positivity)
    (fun h => y (j0 + h)) ?_
  intro h hh
  have ht := H.taylor hj0 h (by omega)
  rw [abs_le] at ht
  have hh' : (h : ℝ) + 1 ≤ d := by exact_mod_cast hh
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have e : y (j0 + h) - (y j0 + (a : ℝ) * h / d)
      = (y (j0 + h) - y j0 - h * Dl y j0) + h * (Dl y j0 - (a : ℝ) / d) := by ring
  rw [e]
  have h1 : |(h : ℝ) * (Dl y j0 - (a : ℝ) / d)| ≤ 1 / ((N : ℝ) + 1) := by
    rw [abs_mul, abs_of_nonneg hh0]
    calc (h : ℝ) * |Dl y j0 - (a : ℝ) / d| ≤ d * (1 / ((d : ℝ) * ((N : ℝ) + 1))) :=
          mul_le_mul (by linarith) hDa (abs_nonneg _) hd'.le
      _ = 1 / ((N : ℝ) + 1) := by field_simp
  have h2 : l2 * (h : ℝ) ^ 2 / 2 ≤ l2 * d ^ 2 / 2 := by
    have : (h : ℝ) ^ 2 ≤ d ^ 2 := by nlinarith
    nlinarith
  have := abs_le.1 h1
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2]

/-- Greedy covering of `[j0, J]` by blocks. -/
lemma SeqHyp.chain (H : SeqHyp y J l1 l2) {N : ℕ} (hN : 0 < N) (T : ℕ → ℤ × ℕ)
    (hT : ∀ j, 0 < (T j).2 ∧ (T j).2 ≤ N ∧ IsCoprime (T j).1 ((T j).2 : ℤ) ∧
      |Dl y j - ((T j).1 : ℝ) / (T j).2| ≤ 1 / (((T j).2 : ℝ) * ((N : ℝ) + 1))) :
    ∀ n j0, 1 ≤ j0 → J + 1 - j0 ≤ n → ∃ S : Finset ℕ,
      (∀ s ∈ S, j0 ≤ s ∧ s + (T s).2 ≤ J + 1) ∧
      (∀ s ∈ S, ∀ s' ∈ S, s < s' → s + (T s).2 ≤ s') ∧
      |∑ j ∈ Ico j0 (J + 1), psi (y j)| ≤
        (1 / 2 + 2 * N * (1 / ((N : ℝ) + 1) + l2 * N ^ 2 / 2)) * S.card + N / 2 := by
  have hl2 := H.l2_nonneg
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set B := 1 / 2 + 2 * (N : ℝ) * (1 / ((N : ℝ) + 1) + l2 * N ^ 2 / 2) with hB
  have hB0 : 0 ≤ B := by positivity
  intro n
  induction n with
  | zero =>
    intro j0 hj0 hn
    refine ⟨∅, by simp, by simp, ?_⟩
    have : Ico j0 (J + 1) = ∅ := by ext; simp; omega
    simp [this]; positivity
  | succ n ih =>
    intro j0 hj0 hn
    by_cases hJ : J + 1 ≤ j0
    · refine ⟨∅, by simp, by simp, ?_⟩
      have : Ico j0 (J + 1) = ∅ := by ext; simp; omega
      simp [this]; positivity
    · obtain ⟨hd, hdN, hcop, hDa⟩ := hT j0
      set d := (T j0).2 with hdd
      by_cases hfit : j0 + d ≤ J + 1
      · obtain ⟨S', hS1, hS2, hS3⟩ := ih (j0 + d) (by omega) (by omega)
        refine ⟨insert j0 S', ?_, ?_, ?_⟩
        · intro s hs
          rcases Finset.mem_insert.1 hs with h | h
          · rw [h]; exact ⟨le_rfl, hfit⟩
          · have := hS1 s h; exact ⟨by omega, this.2⟩
        · intro s hs s' hs' hlt
          rcases Finset.mem_insert.1 hs with h | h
          · rcases Finset.mem_insert.1 hs' with h' | h'
            · omega
            · rw [h]; exact (hS1 s' h').1
          · rcases Finset.mem_insert.1 hs' with h' | h'
            · have := (hS1 s h).1; omega
            · exact hS2 s h s' h' hlt
        · have hnot : j0 ∉ S' := fun h => by have := (hS1 j0 h).1; omega
          rw [Finset.card_insert_of_notMem hnot]
          have hblock := H.block (N := N) hj0 hd hfit hcop hDa
          have hsplit : ∑ j ∈ Ico j0 (J + 1), psi (y j) =
              ∑ h ∈ range d, psi (y (j0 + h)) + ∑ j ∈ Ico (j0 + d) (J + 1), psi (y j) := by
            rw [← Finset.sum_Ico_consecutive _ (by omega : j0 ≤ j0 + d) hfit,
              Finset.sum_Ico_eq_sum_range]
            simp
          rw [hsplit]
          have hd1 : (d : ℝ) ≤ N := by exact_mod_cast hdN
          have hblock' : |∑ h ∈ range d, psi (y (j0 + h))| ≤ B := by
            refine hblock.trans ?_
            rw [hB]
            have : (d : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
              have : (0:ℝ) ≤ d := Nat.cast_nonneg d
              nlinarith
            have h2 : l2 * (d : ℝ) ^ 2 ≤ l2 * (N : ℝ) ^ 2 := by nlinarith
            have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
            have h4 : (d : ℝ) * (1 / ((N : ℝ) + 1) + l2 * d ^ 2 / 2) ≤
                N * (1 / ((N : ℝ) + 1) + l2 * N ^ 2 / 2) := by
              apply mul_le_mul hd1 (by linarith) (by positivity) hNr.le
            linarith
          push_cast
          calc _ ≤ |∑ h ∈ range d, psi (y (j0 + h))| + |∑ j ∈ Ico (j0 + d) (J + 1), psi (y j)| :=
                abs_add_le _ _
            _ ≤ B + (B * S'.card + N / 2) := add_le_add hblock' hS3
            _ = B * (S'.card + 1) + N / 2 := by ring
      · refine ⟨∅, by simp, by simp, ?_⟩
        simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_add]
        have hcard : ((Ico j0 (J + 1)).card : ℝ) ≤ N := by
          rw [Nat.card_Ico]
          have : J + 1 - j0 ≤ N := by omega
          exact_mod_cast this
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine (Finset.sum_le_sum (g := fun _ => (1 / 2 : ℝ)) (fun j _ => abs_psi_le _)).trans ?_
        simp only [Finset.sum_const, nsmul_eq_mul]
        linarith

/-- Counting the blocks of the covering by their type `(d, a)`. -/
lemma SeqHyp.count_blocks (H : SeqHyp y J l1 l2) (hl1 : 0 < l1) {N : ℕ} (hN : 0 < N)
    (T : ℕ → ℤ × ℕ)
    (hT : ∀ j, 0 < (T j).2 ∧ (T j).2 ≤ N ∧ IsCoprime (T j).1 ((T j).2 : ℤ) ∧
      |Dl y j - ((T j).1 : ℝ) / (T j).2| ≤ 1 / (((T j).2 : ℝ) * ((N : ℝ) + 1)))
    (S : Finset ℕ) (hS1 : ∀ s ∈ S, 1 ≤ s ∧ s + (T s).2 ≤ J + 1)
    (hS2 : ∀ s ∈ S, ∀ s' ∈ S, s < s' → s + (T s).2 ≤ s') :
    (S.card : ℝ) ≤ ∑ d ∈ Icc 1 N, (2 * (d : ℝ) + 1) * (2 / ((d : ℝ) * ((N : ℝ) + 1) * l1) / d + 1) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set Tset : Finset (Σ _ : ℕ, ℤ) := (Icc 1 N).sigma (fun d => Icc (-2 * (d : ℤ)) 0) with hTset
  set τ : ℕ → (Σ _ : ℕ, ℤ) := fun s => ⟨(T s).2, (T s).1⟩ with hτ
  have hmem : ∀ s ∈ S, τ s ∈ Tset := by
    intro s hs
    obtain ⟨hd, hdN, _, hDa⟩ := hT s
    obtain ⟨hs1, hs2⟩ := hS1 s hs
    have hsl := H.slope s hs1 (by omega)
    have hd' : (0 : ℝ) < (T s).2 := by exact_mod_cast hd
    set a := (T s).1
    set d := (T s).2
    have habs := abs_le.1 hDa
    have h1 : (a : ℝ) / d ≤ 1 / ((d : ℝ) * ((N : ℝ) + 1)) := by linarith [hsl.2]
    have h2 : -2 - 1 / ((d : ℝ) * ((N : ℝ) + 1)) ≤ (a : ℝ) / d := by linarith [hsl.1]
    have h4 : 1 / ((d : ℝ) * ((N : ℝ) + 1)) * d = 1 / ((N : ℝ) + 1) := by field_simp
    have h5 : 1 / ((N : ℝ) + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith [hNr]
    have h3 : (a : ℝ) < 1 := by
      have := (div_le_iff₀ hd').1 h1
      linarith
    have h6 : -2 * (d : ℝ) - 1 < a := by
      have := (le_div_iff₀ hd').1 h2
      nlinarith
    have h7 : a ≤ 0 := by
      have : a < 1 := by exact_mod_cast h3
      omega
    have h8 : -2 * (d : ℤ) ≤ a := by
      have : -2 * (d : ℤ) - 1 < a := by exact_mod_cast h6
      omega
    simp only [hTset, hτ, Finset.mem_sigma, Finset.mem_Icc]
    exact ⟨⟨hd, hdN⟩, h8, h7⟩
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  push_cast
  rw [hTset, Finset.sum_sigma]
  refine Finset.sum_le_sum (fun d hd => ?_)
  have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have hfib : ∀ a ∈ Icc (-2 * (d : ℤ)) 0,
      ((S.filter (fun s => τ s = ⟨d, a⟩)).card : ℝ) ≤ 2 / ((d : ℝ) * ((N : ℝ) + 1) * l1) / d + 1 := by
    intro a _
    set F := S.filter (fun s => τ s = ⟨d, a⟩) with hF
    have hFT : ∀ s ∈ F, (T s).2 = d ∧ (T s).1 = a := by
      intro s hs
      have := (Finset.mem_filter.1 hs).2
      simp only [hτ, Sigma.mk.inj_iff, heq_eq_eq] at this
      exact this
    have hL : (0 : ℝ) ≤ 2 / ((d : ℝ) * ((N : ℝ) + 1) * l1) := by positivity
    apply card_sep_le hd1 hL
    · intro s hs s' hs' hlt
      have := hS2 s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 hlt
      rw [(hFT s hs).1] at this; exact this
    · intro s hs s' hs' hle
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · simp; exact hL
      · obtain ⟨hs1, hs2⟩ := hS1 s (Finset.mem_filter.1 hs).1
        obtain ⟨hs1', hs2'⟩ := hS1 s' (Finset.mem_filter.1 hs').1
        have hdiff := (H.diff hs1 (s' - s) (by omega)).1
        have e : s + (s' - s) = s' := by omega
        rw [e] at hdiff
        have hc : ((s' - s : ℕ) : ℝ) = (s' : ℝ) - s := by rw [Nat.cast_sub hle]
        rw [hc] at hdiff
        have ha1 := (hT s).2.2.2
        have ha2 := (hT s').2.2.2
        rw [(hFT s hs).1, (hFT s hs).2] at ha1
        rw [(hFT s' hs').1, (hFT s' hs').2] at ha2
        have b1 := abs_le.1 ha1; have b2 := abs_le.1 ha2
        have hlen : ((s' : ℝ) - s) * l1 ≤ 2 * (1 / ((d : ℝ) * ((N : ℝ) + 1))) := by linarith
        rw [le_div_iff₀ (by positivity : (0:ℝ) < (d : ℝ) * ((N : ℝ) + 1) * l1)]
        have hq : (0:ℝ) < (d : ℝ) * ((N : ℝ) + 1) := by positivity
        have h9 := mul_le_mul_of_nonneg_right hlen hq.le
        have h10 : 2 * (1 / ((d : ℝ) * ((N : ℝ) + 1))) * ((d : ℝ) * ((N : ℝ) + 1)) = 2 := by
          field_simp
        nlinarith
  refine (Finset.sum_le_sum hfib).trans ?_
  simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  have : ((0 + 1 - -2 * (d : ℤ)).toNat : ℝ) = 2 * d + 1 := by
    have : (0 + 1 - -2 * (d : ℤ)).toNat = 2 * d + 1 := by omega
    rw [this]; push_cast; ring
  rw [this]

lemma sum_inv_le (N : ℕ) : ∑ d ∈ Icc 1 N, (1 / (d : ℝ)) ≤ 1 + Real.log N := by
  have := harmonic_le_one_add_log N
  have e : ((harmonic N : ℚ) : ℝ) = ∑ d ∈ Icc 1 N, (1 / (d : ℝ)) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp only [one_div]
  rw [← e]; exact this

/-- The abstract power-saving bound for the `psi`-sum, for any block length cap `N`. -/
theorem SeqHyp.psi_sum (H : SeqHyp y J l1 l2) (hl1 : 0 < l1) {N : ℕ} (hN : 0 < N) :
    |∑ j ∈ Icc 1 J, psi (y j)| ≤
      (1 / 2 + 2 * N * (1 / ((N : ℝ) + 1) + l2 * N ^ 2 / 2)) *
        (6 * (1 + Real.log N) / (((N : ℝ) + 1) * l1) + 3 * N ^ 2) + N / 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hex : ∀ j : ℕ, ∃ p : ℤ × ℕ, 0 < p.2 ∧ p.2 ≤ N ∧ IsCoprime p.1 (p.2 : ℤ) ∧
      |Dl y j - (p.1 : ℝ) / p.2| ≤ 1 / ((p.2 : ℝ) * ((N : ℝ) + 1)) := by
    intro j
    obtain ⟨a, d, h1, h2, h3, h4⟩ := dirichlet (Dl y j) N hN
    exact ⟨(a, d), h1, h2, h3, h4⟩
  choose T hT using hex
  have hT' : ∀ j, 0 < (T j).2 ∧ (T j).2 ≤ N ∧ IsCoprime (T j).1 ((T j).2 : ℤ) ∧
      |Dl y j - ((T j).1 : ℝ) / (T j).2| ≤ 1 / (((T j).2 : ℝ) * ((N : ℝ) + 1)) := hT
  obtain ⟨S, hS1, hS2, hS3⟩ := H.chain hN T hT' J 1 le_rfl (by omega)
  have hIcc : Icc 1 J = Ico 1 (J + 1) := by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hIcc]
  have hcnt := H.count_blocks hl1 hN T hT' S (fun s hs => ⟨by have := (hS1 s hs).1; omega, (hS1 s hs).2⟩) hS2
  have hbound : ∑ d ∈ Icc 1 N, (2 * (d : ℝ) + 1) * (2 / ((d : ℝ) * ((N : ℝ) + 1) * l1) / d + 1)
      ≤ 6 * (1 + Real.log N) / (((N : ℝ) + 1) * l1) + 3 * N ^ 2 := by
    have h1 : ∀ d ∈ Icc 1 N, (2 * (d : ℝ) + 1) * (2 / ((d : ℝ) * ((N : ℝ) + 1) * l1) / d + 1)
        ≤ 6 / (((N : ℝ) + 1) * l1) * (1 / (d : ℝ)) + 3 * d := by
      intro d hd
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Finset.mem_Icc.1 hd).1
      have hd0 : (0 : ℝ) < d := by linarith
      have hpos : 0 < ((N : ℝ) + 1) * l1 := by positivity
      have e : 2 / ((d : ℝ) * ((N : ℝ) + 1) * l1) / d = 2 / (((N : ℝ) + 1) * l1) * (1 / (d : ℝ) ^ 2) := by
        field_simp
      rw [e]
      have h2 : 0 ≤ 2 / (((N : ℝ) + 1) * l1) * (1 / (d : ℝ) ^ 2) := by positivity
      have h3 : (2 * (d : ℝ) + 1) ≤ 3 * d := by linarith
      calc (2 * (d : ℝ) + 1) * (2 / (((N : ℝ) + 1) * l1) * (1 / (d : ℝ) ^ 2) + 1)
          ≤ (3 * d) * (2 / (((N : ℝ) + 1) * l1) * (1 / (d : ℝ) ^ 2) + 1) :=
            mul_le_mul_of_nonneg_right h3 (by linarith)
        _ = 6 / (((N : ℝ) + 1) * l1) * (1 / (d : ℝ)) + 3 * d := by field_simp; ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h2 := sum_inv_le N
    have h3 : ∑ d ∈ Icc 1 N, (d : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : ∑ d ∈ Icc 1 N, (d : ℝ) ≤ ∑ d ∈ Icc 1 N, (N : ℝ) :=
        Finset.sum_le_sum (fun d hd => by exact_mod_cast (Finset.mem_Icc.1 hd).2)
      simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
      nlinarith
    have hpos : 0 < ((N : ℝ) + 1) * l1 := by positivity
    have h4 : 6 / (((N : ℝ) + 1) * l1) * ∑ d ∈ Icc 1 N, (1 / (d : ℝ))
        ≤ 6 / (((N : ℝ) + 1) * l1) * (1 + Real.log N) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h5 : 6 / (((N : ℝ) + 1) * l1) * (1 + Real.log N) = 6 * (1 + Real.log N) / (((N : ℝ) + 1) * l1) := by
      field_simp
    linarith
  have hB : 0 ≤ 1 / 2 + 2 * (N : ℝ) * (1 / ((N : ℝ) + 1) + l2 * N ^ 2 / 2) := by
    have := H.l2_nonneg; positivity
  calc _ ≤ _ := hS3
    _ ≤ _ := by
      have := mul_le_mul_of_nonneg_left (hcnt.trans hbound)
        hB
      linarith

/-! ### The sequence `Y s` satisfies the hypotheses -/

lemma F_ge_s5 {s u : ℝ} (hs : 5 ≤ s) (hu : u ≤ s + 2) (hu0 : 0 ≤ u) : s - 5 ≤ F s u := by
  unfold F
  apply Real.le_sqrt_of_sq_le
  nlinarith

lemma F_le_s {s : ℝ} (hs : 0 < s) (u : ℝ) : F s u ≤ 1.4143 * s := by
  have := F_le hs u
  have h2 := sqrt2_bounds.2
  nlinarith

/-- Second difference of the circle, purely algebraic. -/
lemma second_diff_aux {s u A B C : ℝ} (hs : 100 ≤ s) (hu : u ≤ s + 1)
    (hA2 : A ^ 2 = 2 * s ^ 2 - (u - 1) ^ 2) (hC2 : C ^ 2 = 2 * s ^ 2 - u ^ 2)
    (hB2 : B ^ 2 = 2 * s ^ 2 - (u + 1) ^ 2) (hA5 : s - 5 ≤ A) (hB5 : s - 5 ≤ B)
    (hC5 : s - 5 ≤ C) (hAu : A ≤ 1.4143 * s) (hBu : B ≤ 1.4143 * s) (hCu : C ≤ 1.4143 * s)
    (hu0 : 0 ≤ u) :
    7 / (10 * s) ≤ 2 * C - A - B ∧ 2 * C - A - B ≤ 3 / s := by
  have hs0 : 0 < s := by linarith
  have key : (2 * C - A - B) * (C + (A + B) / 2) = 2 * (1 + ((A - B) / 2) ^ 2) := by
    linear_combination (2 : ℝ) * hC2 - hA2 - hB2
  have hAB : B ≤ A := by
    have : B ^ 2 ≤ A ^ 2 := by nlinarith
    exact le_of_sq_le_sq this (by linarith)
  have hsum : 2 * (s - 5) ≤ A + B := by linarith
  have hdiff : (A - B) * (A + B) = 4 * u := by nlinarith
  have hAB' : A - B ≤ 2.2 := by
    have h1 : (A - B) * (2 * (s - 5)) ≤ (A - B) * (A + B) := by
      apply mul_le_mul_of_nonneg_left hsum (by linarith)
    nlinarith
  set P := 2 * C - A - B with hP
  have hCμ : C + (A + B) / 2 ≤ 2.8286 * s := by linarith
  have hCμ' : 2 * (s - 5) ≤ C + (A + B) / 2 := by linarith
  have hσ2 : ((A - B) / 2) ^ 2 ≤ 1.21 := by
    have h0 : 0 ≤ (A - B) / 2 := by linarith
    nlinarith
  have hσ0 : 0 ≤ ((A - B) / 2) ^ 2 := sq_nonneg _
  have hP0 : 0 ≤ P := by
    by_contra h; push Not at h
    have hpos : 0 < C + (A + B) / 2 := by linarith
    have := mul_neg_of_neg_of_pos h hpos
    linarith
  have h1 : P * (C + (A + B) / 2) ≤ P * (2.8286 * s) := mul_le_mul_of_nonneg_left hCμ hP0
  have h2 : P * (2 * (s - 5)) ≤ P * (C + (A + B) / 2) := mul_le_mul_of_nonneg_left hCμ' hP0
  have h3 : P * 95 ≤ P * (s - 5) := mul_le_mul_of_nonneg_left (by linarith) hP0
  constructor
  · rw [div_le_iff₀ (by positivity)]
    linarith
  · rw [le_div_iff₀ hs0]
    linarith

lemma slope_aux {s u A C : ℝ} (hs : 100 ≤ s) (hu : u ≤ s + 1)
    (hA2 : A ^ 2 = 2 * s ^ 2 - (u - 1) ^ 2) (hC2 : C ^ 2 = 2 * s ^ 2 - u ^ 2)
    (hA5 : s - 5 ≤ A) (hC5 : s - 5 ≤ C) (hu0 : 1 ≤ u) : -2 ≤ C - A ∧ C - A ≤ 0 := by
  have hCA : C ≤ A := by
    have : C ^ 2 ≤ A ^ 2 := by nlinarith
    exact le_of_sq_le_sq this (by linarith)
  have hdiff : (A - C) * (A + C) = 2 * u - 1 := by nlinarith
  have h1 : (A - C) * (2 * (s - 5)) ≤ (A - C) * (A + C) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  refine ⟨?_, by linarith⟩
  by_contra h; push Not at h
  have : 2 < A - C := by linarith
  nlinarith

lemma Y_seqHyp {s : ℝ} (hs : 100 ≤ s) :
    SeqHyp (fun j : ℕ => Y s (j : ℝ)) ⌊s - c⌋₊ (7 / (10 * s)) (3 / s) := by
  have hs0 : 0 < s := by linarith
  have hc := c_pos
  refine ⟨by positivity, by positivity, ?_, ?_⟩
  · intro j hj1 hjJ
    have hjs : (j : ℝ) + c ≤ s := by
      have := (Nat.le_floor_iff' (by omega)).1 hjJ; linarith
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hA2 := F_sq (s := s) (u := (j : ℝ) + c) (by nlinarith)
    have hC2 := F_sq (s := s) (u := (j : ℝ) + 1 + c) (by nlinarith)
    have hB2 := F_sq (s := s) (u := (j : ℝ) + 2 + c) (by nlinarith)
    have h := second_diff_aux (s := s) (u := (j : ℝ) + 1 + c) hs (by linarith)
      (by rw [hA2]; ring) hC2 (by rw [hB2]; ring)
      (F_ge_s5 (by linarith) (by linarith) (by linarith))
      (F_ge_s5 (by linarith) (by linarith) (by linarith))
      (F_ge_s5 (by linarith) (by linarith) (by linarith))
      (F_le_s hs0 _) (F_le_s hs0 _) (F_le_s hs0 _) (by linarith)
    have e : Dl (fun j : ℕ => Y s (j : ℝ)) j - Dl (fun j : ℕ => Y s (j : ℝ)) (j + 1)
        = 2 * F s ((j : ℝ) + 1 + c) - F s ((j : ℝ) + c) - F s ((j : ℝ) + 2 + c) := by
      unfold Dl Y
      push_cast
      have e1 : (j : ℝ) + 1 + 1 + c = (j : ℝ) + 2 + c := by ring
      rw [e1]; ring
    rw [e]; exact h
  · intro j hj1 hjJ
    have hjs : (j : ℝ) + c ≤ s := by
      have := (Nat.le_floor_iff' (by omega)).1 hjJ; linarith
    have hj1' : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    have hA2 := F_sq (s := s) (u := (j : ℝ) + c) (by nlinarith)
    have hC2 := F_sq (s := s) (u := (j : ℝ) + 1 + c) (by nlinarith)
    have h := slope_aux (s := s) (u := (j : ℝ) + 1 + c) hs (by linarith)
      (by rw [hA2]; ring) hC2
      (F_ge_s5 (by linarith) (by linarith) (by linarith))
      (F_ge_s5 (by linarith) (by linarith) (by linarith)) (by linarith)
    have e : Dl (fun j : ℕ => Y s (j : ℝ)) j = F s ((j : ℝ) + 1 + c) - F s ((j : ℝ) + c) := by
      unfold Dl Y; push_cast; ring_nf
    rw [e]; exact h

/-- Pure arithmetic: the bound of `psi_sum` for `N ≈ s^(1/3)`. -/
lemma final_arith {n r s L : ℝ} (hn4 : 4 ≤ n) (hnr : n ≤ r) (hrn : r < n + 1) (hr3 : r ^ 3 = s)
    (hL : 1 + Real.log n ≤ L) (hL1 : 1 ≤ L) :
    (1 / 2 + 2 * n * (1 / (n + 1) + 3 / s * n ^ 2 / 2)) *
        (6 * (1 + Real.log n) / ((n + 1) * (7 / (10 * s))) + 3 * n ^ 2) + n / 2
      ≤ 270 * r ^ 2 * L := by
  have hn0 : 0 < n := by linarith
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by rw [← hr3]; positivity
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hs1 : n ^ 3 ≤ s := by rw [← hr3]; exact pow_le_pow_left₀ hn0.le hnr 3
  have hs2 : s < (n + 1) ^ 3 := by rw [← hr3]; exact pow_lt_pow_left₀ hrn hr0.le (by norm_num)
  have hB : 1 / 2 + 2 * n * (1 / (n + 1) + 3 / s * n ^ 2 / 2) ≤ 5.5 := by
    have h1 : 2 * n * (1 / (n + 1)) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    have h2 : 2 * n * (3 / s * n ^ 2 / 2) ≤ 3 := by
      have : 2 * n * (3 / s * n ^ 2 / 2) = 3 * n ^ 3 / s := by field_simp
      rw [this, div_le_iff₀ hs0]; linarith
    have : 2 * n * (1 / (n + 1) + 3 / s * n ^ 2 / 2) =
        2 * n * (1 / (n + 1)) + 2 * n * (3 / s * n ^ 2 / 2) := by ring
    linarith
  have hB0 : 0 ≤ 1 / 2 + 2 * n * (1 / (n + 1) + 3 / s * n ^ 2 / 2) := by positivity
  have hS : 6 * (1 + Real.log n) / ((n + 1) * (7 / (10 * s))) ≤ 60 / 7 * (1 + Real.log n) * (n + 1) ^ 2 := by
    have : 6 * (1 + Real.log n) / ((n + 1) * (7 / (10 * s))) = 60 / 7 * (1 + Real.log n) * (s / (n + 1)) := by
      field_simp; norm_num
    rw [this]
    have h3 : s / (n + 1) ≤ (n + 1) ^ 2 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    apply mul_le_mul_of_nonneg_left h3 (by positivity)
  have hS0 : 0 ≤ 6 * (1 + Real.log n) / ((n + 1) * (7 / (10 * s))) + 3 * n ^ 2 := by positivity
  have hn1 : n + 1 ≤ 2 * r := by linarith
  have hsq : (n + 1) ^ 2 ≤ 4 * r ^ 2 := by nlinarith
  have hn2 : n ^ 2 ≤ r ^ 2 := by nlinarith
  have hLn : 0 ≤ 1 + Real.log n := by linarith
  calc _ ≤ 5.5 * (60 / 7 * (1 + Real.log n) * (n + 1) ^ 2 + 3 * n ^ 2) + n / 2 := by
        have := mul_le_mul hB (add_le_add hS le_rfl) hS0 (by norm_num)
        linarith
    _ ≤ 5.5 * (60 / 7 * L * (4 * r ^ 2) + 3 * r ^ 2) + r ^ 2 := by
        have h1 : 60 / 7 * (1 + Real.log n) * (n + 1) ^ 2 ≤ 60 / 7 * L * (4 * r ^ 2) := by
          apply mul_le_mul (by nlinarith) hsq (by positivity) (by positivity)
        nlinarith
    _ ≤ 270 * r ^ 2 * L := by nlinarith [sq_nonneg r, mul_nonneg (sq_nonneg r) (sub_nonneg.2 hL1)]

/-- Power saving for the oscillating sum. -/
theorem Spsi_power {s : ℝ} (hs : 100 ≤ s) :
    |Spsi s| ≤ 270 * s ^ (2 / 3 : ℝ) * (1 + Real.log s) := by
  have hs0 : 0 < s := by linarith
  set r := s ^ (1 / 3 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hs0 _
  have hr3 : r ^ 3 = s := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have hr2 : s ^ (2 / 3 : ℝ) = r ^ 2 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; norm_num
  have hr4 : 4 ≤ r := by
    by_contra h; push Not at h
    have : r ^ 3 < 4 ^ 3 := pow_lt_pow_left₀ h hr0.le (by norm_num)
    linarith
  set N := ⌊r⌋₊ with hN
  have hN4 : 4 ≤ N := Nat.le_floor (by exact_mod_cast hr4)
  have hNr : (N : ℝ) ≤ r := Nat.floor_le hr0.le
  have hrN : r < (N : ℝ) + 1 := Nat.lt_floor_add_one r
  have hN4' : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have H := Y_seqHyp hs
  have hl1 : (0 : ℝ) < 7 / (10 * s) := by positivity
  have hpsi := H.psi_sum hl1 (by omega : 0 < N)
  have hsum : Spsi s = ∑ j ∈ Icc 1 ⌊s - c⌋₊, psi ((fun j : ℕ => Y s (j : ℝ)) j) := rfl
  rw [hsum, hr2]
  refine hpsi.trans ?_
  have hL : 1 + Real.log (N : ℝ) ≤ 1 + Real.log s := by
    have : Real.log (N : ℝ) ≤ Real.log s := Real.log_le_log (by linarith) (by
      have : (N : ℝ) ≤ r ^ 3 := by nlinarith
      linarith)
    linarith
  have hL1 : (1 : ℝ) ≤ 1 + Real.log s := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ s); linarith
  exact final_arith hN4' hNr hrN hr3 hL hL1

end Seq2

lemma sτ_ge {τ : ℝ} (hτ : 2700 ≤ τ) : 100 ≤ sτ τ := by
  have hτ0 : 0 ≤ τ := by linarith
  have h1 := sτ_sq hτ0
  have hβ := β_bounds
  have : 10000 ≤ sτ τ ^ 2 := by
    rw [eq_div_iff β_pos.ne'] at h1
    nlinarith
  nlinarith [sτ_nonneg τ]

/-- Converting the `s`-bound into an `x`-bound. -/
lemma Spsi_x {x s : ℝ} (hx : 1 ≤ x) (hs : 100 ≤ s) (hsx : s ≤ 2 * √x) :
    270 * s ^ (2 / 3 : ℝ) * (1 + Real.log s) ≤ 540 * x ^ (1 / 3 : ℝ) * (1 + Real.log (x + 2)) := by
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < s := by linarith
  have h1 : s ^ (2 / 3 : ℝ) ≤ (2 * √x) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hs0.le hsx (by norm_num)
  have h2 : (2 * √x) ^ (2 / 3 : ℝ) ≤ 2 * x ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
    have : (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have h3 : x ^ (1 / 2 * (2 / 3) : ℝ) = x ^ (1 / 3 : ℝ) := by norm_num
    rw [h3]
    have h4 : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
    nlinarith
  have h5 : Real.log s ≤ Real.log (x + 2) := by
    apply Real.log_le_log hs0
    have h6 := Real.sq_sqrt hx0.le
    nlinarith [sq_nonneg (√x - 1)]
  have h7 : 0 ≤ x ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0.le _
  have h8 : 0 ≤ 1 + Real.log s := by
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ s); linarith
  calc 270 * s ^ (2 / 3 : ℝ) * (1 + Real.log s) ≤ 270 * (2 * x ^ (1 / 3 : ℝ)) * (1 + Real.log (x + 2)) := by
        apply mul_le_mul _ (by linarith) h8 (by positivity)
        linarith
    _ = 540 * x ^ (1 / 3 : ℝ) * (1 + Real.log (x + 2)) := by ring

theorem count_power {x : ℕ} (hx : 10000 ≤ x) :
    |(Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x} : ℝ) - x|
      ≤ 2300 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2) := by
  have h := count_close (x := x) (by omega)
  set m2 := (x - 2) / 3 with hm2
  have hm2x : 3332 ≤ m2 := by omega
  have hm2r : (3332 : ℝ) ≤ m2 := by exact_mod_cast hm2x
  have hx3 : 3 * (m2 : ℝ) ≤ (x : ℝ) := by
    have : 3 * m2 ≤ x := by omega
    exact_mod_cast this
  have hxr : (10000 : ℝ) ≤ x := by exact_mod_cast hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hb : ∀ τ : ℝ, 2700 ≤ τ → τ ≤ x →
      |Spsi (sτ τ)| ≤ 540 * (x : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log ((x : ℝ) + 2)) := by
    intro τ h1 h2
    have hs := sτ_ge h1
    have hsx : sτ τ ≤ 2 * √x := by
      have := sτ_le (by linarith : (0 : ℝ) ≤ τ)
      have h3 : √τ ≤ √x := Real.sqrt_le_sqrt h2
      linarith
    exact (Spsi_power hs).trans (Spsi_x hx1 hs hsx)
  have b1 := hb ((m2 : ℝ) + 1 / 2) (by linarith) (by linarith)
  have b2 := hb ((m2 : ℝ) + 2) (by linarith) (by linarith)
  have hxx : 1 ≤ (x : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hL : 1 ≤ Real.log ((x : ℝ) + 2) := by
    have : Real.exp 1 ≤ (x : ℝ) + 2 := by
      have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hprod : 1 ≤ (x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2) := by nlinarith
  set Q := (x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2) with hQ
  have e1 : (x : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log ((x : ℝ) + 2)) ≤ 2 * Q := by
    have : (x : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log ((x : ℝ) + 2)) =
        (x : ℝ) ^ (1 / 3 : ℝ) + Q := by rw [hQ]; ring
    rw [this]
    have : (x : ℝ) ^ (1 / 3 : ℝ) ≤ Q := by
      rw [hQ]; nlinarith
    linarith
  have hfin : 2300 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2) = 2300 * Q := by rw [hQ]; ring
  rw [hfin]
  have hb1 : 540 * (x : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log ((x : ℝ) + 2)) ≤ 1080 * Q := by
    have : 540 * (x : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log ((x : ℝ) + 2)) =
        540 * ((x : ℝ) ^ (1 / 3 : ℝ) * (1 + Real.log ((x : ℝ) + 2))) := by ring
    rw [this]; linarith
  linarith

theorem main : (∀ a ∈ B, ∀ b ∈ B, ∀ d ∈ B, 1 ≤ a → 1 ≤ b → a + b ≠ d) ∧
    ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x →
      |(Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x} : ℝ) - x|
        ≤ C * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2) := by
  refine ⟨sumFree, 300000000, fun x hx => ?_⟩
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxx : 1 ≤ (x : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hxr (by norm_num)
  have hL : 1 ≤ Real.log ((x : ℝ) + 2) := by
    have : Real.exp 1 ≤ (x : ℝ) + 2 := by
      have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_le_log (Real.exp_pos 1) this
  have hprod : 1 ≤ (x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2) := by nlinarith
  by_cases hbig : 10000 ≤ x
  · have := count_power hbig
    have h2 : 2300 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2) ≤
        300000000 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2) := by
      have : 0 ≤ (x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2) := by linarith
      nlinarith
    linarith
  · push Not at hbig
    have hc := count_le x
    have hc' : (Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x} : ℝ)
        ≤ ((x : ℝ) + 1) ^ 2 := by exact_mod_cast hc
    have hx10000 : (x : ℝ) ≤ 10000 := by exact_mod_cast hbig.le
    have h0 := Nat.cast_nonneg (α := ℝ) (Nat.card {p : ℕ × ℕ // p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ p.1 + p.2 ≤ x})
    have hfin : 300000000 * (x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2) =
        300000000 * ((x : ℝ) ^ (1 / 3 : ℝ) * Real.log ((x : ℝ) + 2)) := by ring
    rw [hfin, abs_le]
    constructor <;> nlinarith

end

end Rosen954.SumFree

#print axioms Rosen954.SumFree.main_half
#print axioms Rosen954.SumFree.main






