import Rosen954.Refute

open Finset Real MeasureTheory Erdos954
open OMA.R_Erdos954_erdos_954_variants_upper_R1
open scoped Classical

namespace Rosen954
open Cluster

/-! ## The series `U(z) = √2 (1-z)^(-1/2)` -/

/-- Coefficients of `(1-z)^(-1/2)`: `C(2n,n)/4^n`. -/
noncomputable def gc (n : ℕ) : ℝ := Ring.choose ((1 / 2 : ℝ) + n - 1) n

lemma gc_zero : gc 0 = 1 := by simp [gc]

lemma gc_succ (n : ℕ) : gc (n + 1) = gc n * ((2 * n + 1) / (2 * n + 2)) := by
  have h1 := Ring.choose_succ_succ ((1 / 2 : ℝ) + n - 1) n
  have h2 := Ring.choose_smul_choose ((1 / 2 : ℝ) + n - 1) (n := n + 1) (k := n) (by omega)
  simp only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    nsmul_eq_mul] at h2
  have e : (1 / 2 : ℝ) + ((n + 1 : ℕ) : ℝ) - 1 = (1 / 2 + n - 1) + 1 := by push_cast; ring
  unfold gc
  rw [e, h1]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h3 : Ring.choose ((1 / 2 : ℝ) + n - 1) (n + 1) =
      Ring.choose ((1 / 2 : ℝ) + n - 1) n * (-(1 / 2) / ((n : ℝ) + 1)) := by
    rw [← mul_div_assoc, eq_div_iff hn.ne']
    push_cast at h2
    linear_combination h2 + 0
  rw [h3]; field_simp; ring


lemma gc_pos (n : ℕ) : 0 < gc n := by
  induction n with
  | zero => rw [gc_zero]; norm_num
  | succ n ih => rw [gc_succ]; positivity

lemma gc_le_one (n : ℕ) : gc n ≤ 1 := by
  induction n with
  | zero => rw [gc_zero]
  | succ n ih =>
    rw [gc_succ]
    have : (2 * (n : ℝ) + 1) / (2 * n + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith [gc_pos n]

lemma gc_sq_ge (n : ℕ) : 1 ≤ (4 * (n : ℝ) + 1) * gc n ^ 2 := by
  induction n with
  | zero => rw [gc_zero]; norm_num
  | succ n ih =>
    rw [gc_succ]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have e : (4 * ((n + 1 : ℕ) : ℝ) + 1) * (gc n * ((2 * n + 1) / (2 * n + 2))) ^ 2 =
        (4 * (n : ℝ) + 1) * gc n ^ 2 * ((4 * n + 5) * (2 * n + 1) ^ 2 /
          ((4 * n + 1) * (2 * n + 2) ^ 2)) := by
      push_cast; field_simp; ring
    rw [e]
    have : 1 ≤ (4 * (n : ℝ) + 5) * (2 * n + 1) ^ 2 / ((4 * n + 1) * (2 * n + 2) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith

/-- Coefficients of `U(z) = √2 (1-z)^(-1/2)`. -/
noncomputable def uc (n : ℕ) : ℝ := √2 * gc n

lemma uc_pos (n : ℕ) : 0 < uc n := mul_pos (by positivity) (gc_pos n)

lemma uc_sq (n : ℕ) : uc n ^ 2 = 2 * gc n ^ 2 := by
  rw [uc, mul_pow, Real.sq_sqrt (by norm_num)]

lemma uc_sq_le (n : ℕ) : uc n ^ 2 ≤ 2 := by
  rw [uc_sq]; nlinarith [gc_pos n, gc_le_one n]

lemma uc_le (n : ℕ) : uc n ≤ 2 := by
  have := uc_sq_le n
  nlinarith [uc_pos n]

lemma uc_sq_ge (n : ℕ) : 2 ≤ (4 * (n : ℝ) + 1) * uc n ^ 2 := by
  rw [uc_sq]; nlinarith [gc_sq_ge n]

/-- `U(z) = ∑ uc n z^n`. -/
noncomputable def Uf (z : ℂ) : ℂ := ∑' n : ℕ, (uc n : ℂ) * z ^ n

lemma summable_Uf {z : ℂ} (hz : ‖z‖ < 1) : Summable fun n : ℕ => ‖(uc n : ℂ) * z ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left 2)
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (uc_pos n).le]
  exact mul_le_mul_of_nonneg_right (uc_le n) (by positivity)

lemma Uf_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (uc n : ℂ) * z ^ n) (√2 / (1 - z) ^ (1 / 2 : ℂ)) := by
  have h := Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℂ)
  have hz' : z ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right]
    rw [← ENNReal.ofReal_one, ← ofReal_norm]
    exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg _) |>.mpr hz
  have := h.hasSum (y := z) (by simpa using hz')
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add] at this
  have h2 := this.mul_left (√2 : ℂ)
  have e : (fun n : ℕ => (uc n : ℂ) * z ^ n) =
      fun n : ℕ => (√2 : ℂ) * (Ring.choose (1 / 2 + (n : ℂ) - 1) n • z ^ n) := by
    funext n
    simp only [uc, gc, smul_eq_mul]
    rw [Complex.ofReal_mul, mul_assoc]
    congr 2
    rw [Complex.ofReal_choose]; push_cast; ring_nf
  rw [e]
  have e2 : (√2 : ℂ) / (1 - z) ^ (1 / 2 : ℂ) = (√2 : ℂ) * (1 / (1 - z) ^ (1 / 2 : ℂ)) := by ring
  rw [e2]
  exact h2


lemma Uf_sq {z : ℂ} (hz : ‖z‖ < 1) : Uf z ^ 2 = 2 / (1 - z) := by
  rw [Uf, (Uf_hasSum hz).tsum_eq, div_pow]
  have h1 : ((1 - z) ^ (1 / 2 : ℂ)) ^ 2 = 1 - z := by
    rw [← Complex.cpow_nat_mul]; norm_num
  rw [h1]
  congr 1
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

lemma Ff_real {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∃ a : ℝ, 0 < a ∧ Ff (r : ℂ) = a := by
  have hs : Summable fun n : ℕ => fA n * r ^ n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (fA_nonneg n) (by positivity))
      (fun n => mul_le_of_le_one_left (by positivity) (fA_le_one n))
      (summable_geometric_of_lt_one h0.le h1)
  refine ⟨∑' n : ℕ, fA n * r ^ n, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (hs.le_tsum 0 (fun n _ => mul_nonneg (fA_nonneg n) (by positivity)))
    simp [fA, zero_mem]
  · rw [Ff, Complex.ofReal_tsum]; push_cast; rfl

lemma Uf_real {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∃ a : ℝ, 0 < a ∧ Uf (r : ℂ) = a := by
  have hs : Summable fun n : ℕ => uc n * r ^ n :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (uc_pos n).le (by positivity))
      (fun n => mul_le_mul_of_nonneg_right (uc_le n) (by positivity))
      ((summable_geometric_of_lt_one h0.le h1).mul_left 2)
  refine ⟨∑' n : ℕ, uc n * r ^ n, ?_, ?_⟩
  · exact hs.tsum_pos (fun n => mul_nonneg (uc_pos n).le (by positivity)) 0
      (mul_pos (uc_pos 0) (by positivity))
  · rw [Uf, Complex.ofReal_tsum]; push_cast; rfl


lemma Uf_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : Uf z ≠ 0 := by
  intro h
  have := Uf_sq hz
  rw [h] at this
  have h1 : (1 - z) ≠ 0 := by
    intro h; have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz
  rw [zero_pow two_ne_zero] at this
  exact absurd this.symm (div_ne_zero two_ne_zero h1)

lemma continuous_Ff_zc {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Continuous fun φ => Ff (zc r φ) := by
  have := continuous_ps (c := fun n => (fA n : ℂ) * (r : ℂ) ^ n)
    (summable_Ff (z := (r : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1))
  have e : (fun φ => Ff (zc r φ)) = ps (fun n => (fA n : ℂ) * (r : ℂ) ^ n) := by
    funext φ; rw [ps_eq (fun n => (fA n : ℂ))]; rfl
  rw [e]; exact this

lemma continuous_Uf_zc {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Continuous fun φ => Uf (zc r φ) := by
  have := continuous_ps (c := fun n => (uc n : ℂ) * (r : ℂ) ^ n)
    (summable_Uf (z := (r : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1))
  have e : (fun φ => Uf (zc r φ)) = ps (fun n => (uc n : ℂ) * (r : ℂ) ^ n) := by
    funext φ; rw [ps_eq (fun n => (uc n : ℂ))]; rfl
  rw [e]; exact this

lemma norm_sub_one_le {t : ℂ} (ht : 0 < t.re) : ‖t - 1‖ ≤ ‖t ^ 2 - 1‖ := by
  have h1 : 1 ≤ ‖t + 1‖ := by
    have := Complex.re_le_norm (t + 1)
    simp only [Complex.add_re, Complex.one_re] at this; linarith
  have : t ^ 2 - 1 = (t - 1) * (t + 1) := by ring
  rw [this, norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) h1

/-- Branch selection: on an arc where `|f² - U²| < |U|²`, `f` stays on the branch of `U`. -/
lemma branch {r : ℝ} (h0 : 0 < r) (h1 : r < 1) {Φ : ℝ}
    (hD : ∀ φ : ℝ, |φ| ≤ Φ → ‖Ff (zc r φ) ^ 2 - Uf (zc r φ) ^ 2‖ < ‖Uf (zc r φ)‖ ^ 2) :
    ∀ φ : ℝ, |φ| ≤ Φ →
      ‖Ff (zc r φ) - Uf (zc r φ)‖ * ‖Uf (zc r φ)‖ ≤ ‖Ff (zc r φ) ^ 2 - Uf (zc r φ) ^ 2‖ := by
  have hU : ∀ φ, Uf (zc r φ) ≠ 0 := fun φ => Uf_ne_zero (by rw [norm_zc h0]; exact h1)
  set q : ℝ → ℂ := fun φ => Ff (zc r φ) / Uf (zc r φ) with hq
  have hqc : Continuous q := (continuous_Ff_zc h0 h1).div (continuous_Uf_zc h0 h1) hU
  have hqe : ∀ φ, Ff (zc r φ) ^ 2 - Uf (zc r φ) ^ 2 = Uf (zc r φ) ^ 2 * (q φ ^ 2 - 1) := by
    intro φ; simp only [hq]; field_simp [hU φ]
  have hne : ∀ φ, |φ| ≤ Φ → (q φ).re ≠ 0 := by
    intro φ hφ hre
    have h := hD φ hφ
    rw [hqe, norm_mul, norm_pow] at h
    have hUp : 0 < ‖Uf (zc r φ)‖ ^ 2 := by have := norm_pos_iff.mpr (hU φ); positivity
    have h2 : ‖q φ ^ 2 - 1‖ < 1 := by nlinarith
    have h3 : (q φ ^ 2 - 1).re ≤ -1 := by
      simp only [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re, hre]
      nlinarith [sq_nonneg (q φ).im]
    have := Complex.abs_re_le_norm (q φ ^ 2 - 1)
    rw [abs_of_nonpos (by linarith)] at this
    linarith
  have hq0 : 0 < (q 0).re := by
    obtain ⟨a, ha, hfa⟩ := Ff_real h0 h1
    obtain ⟨b, hb, hub⟩ := Uf_real h0 h1
    have hz : zc r 0 = (r : ℂ) := by simp [zc]
    simp only [hq, hz, hfa, hub]
    rw [← Complex.ofReal_div, Complex.ofReal_re]; positivity
  have hpos : ∀ φ, |φ| ≤ Φ → 0 < (q φ).re := by
    intro φ hφ
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousOn (fun x => (q x).re) (Set.uIcc 0 φ) :=
      (Complex.continuous_re.comp hqc).continuousOn
    have := intermediate_value_uIcc hcont (show (0 : ℝ) ∈ Set.uIcc ((q 0).re) ((q φ).re) from
      Set.mem_uIcc.mpr (Or.inr ⟨hneg, hq0.le⟩))
    obtain ⟨x, hx, hx0⟩ := this
    have hxΦ : |x| ≤ Φ := by
      refine le_trans ?_ hφ
      rcases Set.mem_uIcc.mp hx with ⟨a, b⟩ | ⟨a, b⟩
      · rw [abs_of_nonneg a, abs_of_nonneg (a.trans b)]; exact b
      · rw [abs_of_nonpos b, abs_of_nonpos (a.trans b)]; linarith
    exact hne x hxΦ hx0
  intro φ hφ
  have hb := norm_sub_one_le (hpos φ hφ)
  have e1 : Ff (zc r φ) - Uf (zc r φ) = Uf (zc r φ) * (q φ - 1) := by
    simp only [hq]; field_simp [hU φ]
  rw [e1, hqe, norm_mul, norm_mul, norm_pow]
  have hUp : 0 ≤ ‖Uf (zc r φ)‖ := norm_nonneg _
  calc ‖Uf (zc r φ)‖ * ‖q φ - 1‖ * ‖Uf (zc r φ)‖ = ‖Uf (zc r φ)‖ ^ 2 * ‖q φ - 1‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)


/- ## Pointwise bounds on a circle -/

lemma norm_one_sub_le {r : ℝ} (h0 : 0 < r) (h1 : r ≤ 1) (φ : ℝ) :
    ‖(1 : ℂ) - zc r φ‖ ≤ (1 - r) + |φ| := by
  have hs : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := Real.sin_sq_le_sq
  have h := norm_sq_one_sub r φ
  have hr : 0 ≤ 1 - r := by linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [h]
  have : (|φ|) ^ 2 = φ ^ 2 := sq_abs φ
  nlinarith [abs_nonneg φ, mul_nonneg hr (abs_nonneg φ), sq_nonneg φ,
    mul_nonneg h0.le (sq_nonneg φ), mul_nonneg (sub_nonneg.2 h1) (sq_nonneg φ)]

lemma ident_D {z : ℂ} (hz : ‖z‖ < 1) :
    Ff z ^ 2 - Uf z ^ 2 = 2 * (1 - z) * Hf z - Ff (z ^ 2) := by
  rw [Uf_sq hz]; linear_combination ident hz

/-- Real values of the series. -/
noncomputable def Fr (r : ℝ) : ℝ := ∑' n : ℕ, fA n * r ^ n
noncomputable def Hr (r : ℝ) : ℝ := ∑' n : ℕ, E n * r ^ n

lemma summable_Fr {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Summable fun n : ℕ => fA n * r ^ n :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (fA_nonneg n) (by positivity))
    (fun n => mul_le_of_le_one_left (by positivity) (fA_le_one n))
    (summable_geometric_of_lt_one h0.le h1)

lemma summable_Hr {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Summable fun n : ℕ => E n * r ^ n :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (E_nonneg n) (by positivity))
    (fun n => mul_le_mul_of_nonneg_right (E_le n) (by positivity)) (summable_poly 2 h0 h1)

lemma Ff_ofReal {r : ℝ} : Ff (r : ℂ) = (Fr r : ℂ) := by
  rw [Ff, Fr, Complex.ofReal_tsum]; push_cast; rfl

lemma Hf_ofReal {r : ℝ} : Hf (r : ℂ) = (Hr r : ℂ) := by
  rw [Hf, Hr, Complex.ofReal_tsum]; push_cast; rfl

lemma Fr_nonneg (r : ℝ) (h0 : 0 ≤ r) : 0 ≤ Fr r :=
  tsum_nonneg fun n => mul_nonneg (fA_nonneg n) (by positivity)

lemma Hr_nonneg (r : ℝ) (h0 : 0 ≤ r) : 0 ≤ Hr r :=
  tsum_nonneg fun n => mul_nonneg (E_nonneg n) (by positivity)

lemma norm_Ff_le {z : ℂ} (hz : ‖z‖ < 1) : ‖Ff z‖ ≤ Fr ‖z‖ := by
  refine (norm_tsum_le_tsum_norm (summable_Ff hz)).trans (le_of_eq (tsum_congr fun n => ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (fA_nonneg n)]

lemma norm_Hf_le {z : ℂ} (hz : ‖z‖ < 1) : ‖Hf z‖ ≤ Hr ‖z‖ := by
  refine (norm_tsum_le_tsum_norm (summable_Hf hz)).trans (le_of_eq (tsum_congr fun n => ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (E_nonneg n)]

/-- Real form of `ident` at a real point. -/
lemma Fr_sq_le {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Fr r ^ 2 ≤ 2 / (1 - r) + 2 * (1 - r) * Hr r := by
  have h := ident (z := (r : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1)
  have e : ((r : ℂ)) ^ 2 = ((r ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, Ff_ofReal, Ff_ofReal, Hf_ofReal] at h
  have h2 : Fr r ^ 2 + Fr (r ^ 2) = 2 / (1 - r) + 2 * (1 - r) * Hr r := by
    have : ((Fr r ^ 2 + Fr (r ^ 2) : ℝ) : ℂ) = ((2 / (1 - r) + 2 * (1 - r) * Hr r : ℝ) : ℂ) := by
      push_cast; rw [h]; ring
    exact_mod_cast this
  have := Fr_nonneg (r ^ 2) (by positivity)
  linarith

variable {C a : ℝ}

lemma Hr_le_crude (hC : 0 < C) (ha1 : a ≤ 1) (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ a)
    {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : Hr r ≤ C / (1 - r) ^ 2 := by
  have hg := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := r)
    (by rw [Real.norm_eq_abs, abs_of_pos h0]; exact h1)
  have hg0 := hasSum_geometric_of_lt_one h0.le h1
  have hsum : HasSum (fun n : ℕ => C * ((n : ℝ) * r ^ n + r ^ n)) (C * (r / (1 - r) ^ 2 + (1 - r)⁻¹)) :=
    (hg.add hg0).mul_left C
  have hle := hasSum_le (fun n => ?_) (summable_Hr h0 h1).hasSum hsum
  · unfold Hr
    rw [(summable_Hr h0 h1).hasSum.tsum_eq] at *
    have hr1 : 0 < 1 - r := by linarith
    calc _ ≤ _ := hle
      _ = C / (1 - r) ^ 2 := by field_simp; ring
  · have hp : ((1 : ℝ) + n) ^ a ≤ (1 + n) := by
      calc ((1 : ℝ) + n) ^ a ≤ ((1 : ℝ) + n) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith) ha1
        _ = _ := Real.rpow_one _
    have := mul_le_mul_of_nonneg_right (((hE n).trans (mul_le_mul_of_nonneg_left hp hC.le)))
      (by positivity : 0 ≤ r ^ n)
    calc E n * r ^ n ≤ C * (1 + n) * r ^ n := this
      _ = _ := by ring


lemma Hr_le (hC : 0 < C) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ a)
    {x : ℝ} (hx : 1 ≤ x) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (hr : 1 / (2 * x) ≤ 1 - r) :
    Hr r ≤ 8 * C * x ^ (a + 1) := by
  have hx0 : 0 < x := by linarith
  have hapos : 0 < 1 - r := by linarith
  have hA : (1 - r)⁻¹ ≤ 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ hapos]
    rw [div_le_iff₀ (by positivity)] at hr; nlinarith
  have pt : ∀ n : ℕ, E n * r ^ n ≤ C * x ^ a * (r ^ n + (1 / x) * ((n : ℝ) * r ^ n + r ^ n)) := by
    intro n
    have hy : 0 < (1 : ℝ) + n := by positivity
    have h2 := rpow_le_aux (s := a) ha0 ha1 hx0 hy
    have h3 : E n ≤ C * (x ^ a * (1 + (1 + n) / x)) :=
      (hE n).trans (mul_le_mul_of_nonneg_left h2 hC.le)
    have := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ r ^ n)
    calc E n * r ^ n ≤ C * (x ^ a * (1 + (1 + n) / x)) * r ^ n := this
      _ = _ := by field_simp; ring
  have hg := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := r)
    (by rw [Real.norm_eq_abs, abs_of_pos h0]; exact h1)
  have hg0 := hasSum_geometric_of_lt_one h0.le h1
  have hsum : HasSum (fun n : ℕ => C * x ^ a * (r ^ n + (1 / x) * ((n : ℝ) * r ^ n + r ^ n)))
      (C * x ^ a * ((1 - r)⁻¹ + (1 / x) * (r / (1 - r) ^ 2 + (1 - r)⁻¹))) :=
    (hg0.add ((hg.add hg0).mul_left (1 / x))).mul_left _
  have hle := hasSum_le pt (summable_Hr h0 h1).hasSum hsum
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx0 a
  have hval : (1 - r)⁻¹ + (1 / x) * (r / (1 - r) ^ 2 + (1 - r)⁻¹) ≤ 8 * x := by
    have hr2 : r / (1 - r) ^ 2 ≤ (1 - r)⁻¹ ^ 2 := by
      calc r / (1 - r) ^ 2 ≤ 1 / (1 - r) ^ 2 := div_le_div_of_nonneg_right h1.le (by positivity)
        _ = _ := by rw [inv_pow, one_div]
    have h4 : (1 - r)⁻¹ ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
    have h5 : (1 / x) * (r / (1 - r) ^ 2 + (1 - r)⁻¹) ≤ (1 / x) * ((2 * x) ^ 2 + 2 * x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h6 : (1 / x) * ((2 * x) ^ 2 + 2 * x) = 4 * x + 2 := by field_simp; ring
    linarith
  have e2 : x ^ (a + 1) = x ^ a * x := Real.rpow_add_one hx0.ne' a
  unfold Hr
  rw [e2]
  have : C * x ^ a * ((1 - r)⁻¹ + (1 / x) * (r / (1 - r) ^ 2 + (1 - r)⁻¹)) ≤ C * x ^ a * (8 * x) :=
    mul_le_mul_of_nonneg_left hval (by positivity)
  rw [(summable_Hr h0 h1).hasSum.tsum_eq] at *
  nlinarith [hsum.tsum_eq, hle]


lemma Fr_le (hC : 0 < C) (ha1 : a ≤ 1) (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ a)
    {x : ℝ} (hx : 1 ≤ x) {y : ℝ} (h0 : 0 < y) (h1 : y < 1) (hy : 1 / (2 * x) ≤ 1 - y) :
    Fr y ≤ √((4 + 4 * C) * x) := by
  have hx0 : 0 < x := by linarith
  have hapos : 0 < 1 - y := by linarith
  have hA : (1 - y)⁻¹ ≤ 2 * x := by
    rw [inv_eq_one_div, div_le_iff₀ hapos]
    rw [div_le_iff₀ (by positivity)] at hy; nlinarith
  have h1' := Fr_sq_le h0 h1
  have h2 := Hr_le_crude hC ha1 hE h0 h1
  have h3 : 2 * (1 - y) * Hr y ≤ 2 * (1 - y) * (C / (1 - y) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : 2 * (1 - y) * (C / (1 - y) ^ 2) = 2 * C * (1 - y)⁻¹ := by field_simp
  have h5 : 2 / (1 - y) = 2 * (1 - y)⁻¹ := by rw [div_eq_mul_inv]
  have h6 : Fr y ^ 2 ≤ (4 + 4 * C) * x := by nlinarith
  exact Real.le_sqrt_of_sq_le h6

lemma norm_sq_Uf {z : ℂ} (hz : ‖z‖ < 1) : ‖Uf z‖ ^ 2 = 2 / ‖1 - z‖ := by
  rw [← norm_pow, Uf_sq hz, norm_div]; simp

lemma norm_one_sub_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ‖1 - z‖ := by
  refine norm_pos_iff.mpr fun h => ?_
  have : z = 1 := by linear_combination -h
  rw [this] at hz; simp at hz

lemma arc_hD (hC : 0 < C) (ha1 : a ≤ 1) (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ a)
    (ha0 : 0 ≤ a) {x : ℝ} (hx : 1 ≤ x) {r : ℝ} (h0 : 0 < r) (h1 : r < 1)
    (hr : 1 / (2 * x) ≤ 1 - r) {Φ L : ℝ} (hL0 : 0 < L)
    (hL : ∀ φ : ℝ, |φ| ≤ Φ → ‖(1 : ℂ) - zc r φ‖ ≤ L)
    (hcond : 16 * C * L * x ^ (a + 1) + √((4 + 4 * C) * x) < 2 / L) :
    ∀ φ : ℝ, |φ| ≤ Φ → ‖Ff (zc r φ) ^ 2 - Uf (zc r φ) ^ 2‖ < ‖Uf (zc r φ)‖ ^ 2 := by
  intro φ hφ
  have hzn : ‖zc r φ‖ = r := norm_zc h0 φ
  have hz1 : ‖zc r φ‖ < 1 := by rw [hzn]; exact h1
  set z := zc r φ with hz
  set u := ‖(1 : ℂ) - z‖ with hu
  have hu0 : 0 < u := norm_one_sub_pos hz1
  have huL : u ≤ L := hL φ hφ
  rw [norm_sq_Uf hz1, ident_D hz1]
  have hH : ‖Hf z‖ ≤ 8 * C * x ^ (a + 1) := by
    refine (norm_Hf_le hz1).trans ?_
    rw [hzn]; exact Hr_le hC ha0 ha1 hE hx h0 h1 hr
  have hF : ‖Ff (z ^ 2)‖ ≤ √((4 + 4 * C) * x) := by
    have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow, hzn]; nlinarith
    refine (norm_Ff_le hz2).trans ?_
    rw [norm_pow, hzn]
    refine Fr_le hC ha1 hE hx (by positivity) (by nlinarith) ?_
    nlinarith
  have hn : ‖2 * (1 - z) * Hf z - Ff (z ^ 2)‖ ≤ 2 * u * ‖Hf z‖ + ‖Ff (z ^ 2)‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]; simp [hu]
  have hC8 : 0 ≤ 8 * C * x ^ (a + 1) := by positivity
  have h2 : 2 * u * ‖Hf z‖ ≤ 16 * C * L * x ^ (a + 1) := by
    calc 2 * u * ‖Hf z‖ ≤ 2 * L * (8 * C * x ^ (a + 1)) := by
          apply mul_le_mul (by linarith) hH (norm_nonneg _) (by linarith)
      _ = _ := by ring
  have h3 : 2 / L ≤ 2 / u := by gcongr
  linarith


lemma alg_main {z : ℂ} (hz : ‖z‖ < 1) {L : ℝ} (hL : ‖(1 : ℂ) - z‖ ≤ L) (h1p : 1 ≤ ‖1 + z‖)
    (H1 : ‖Ff z - Uf z‖ * ‖Uf z‖ ≤ ‖Ff z ^ 2 - Uf z ^ 2‖)
    (H2 : ‖Ff (z ^ 2)‖ ≤ 2 * ‖Uf (z ^ 2)‖) :
    ‖Ff z - Uf z‖ ^ 2 ≤ 4 * L ^ 3 * ‖Hf z‖ ^ 2 + 8 := by
  have hz2 : ‖z ^ 2‖ < 1 := by rw [norm_pow]; nlinarith [norm_nonneg z]
  set u := ‖(1 : ℂ) - z‖ with hu
  have hu0 : 0 < u := norm_one_sub_pos hz
  have hUz : ‖Uf z‖ ^ 2 * u = 2 := by rw [norm_sq_Uf hz, ← hu]; field_simp
  have hw : u ≤ ‖(1 : ℂ) - z ^ 2‖ := by
    have : (1 : ℂ) - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [this, norm_mul]; exact le_mul_of_one_le_right (norm_nonneg _) h1p
  have hUw : ‖Uf (z ^ 2)‖ ^ 2 * ‖(1 : ℂ) - z ^ 2‖ = 2 := by
    rw [norm_sq_Uf hz2]; field_simp [(norm_one_sub_pos hz2).ne']
  have hfw : u * ‖Ff (z ^ 2)‖ ^ 2 ≤ 8 := by
    have h1 : ‖Ff (z ^ 2)‖ ^ 2 ≤ 4 * ‖Uf (z ^ 2)‖ ^ 2 := by
      nlinarith [norm_nonneg (Ff (z ^ 2)), norm_nonneg (Uf (z ^ 2))]
    have h2 : u * ‖Uf (z ^ 2)‖ ^ 2 ≤ 2 := by
      calc u * ‖Uf (z ^ 2)‖ ^ 2 ≤ ‖(1 : ℂ) - z ^ 2‖ * ‖Uf (z ^ 2)‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hw (by positivity)
        _ = 2 := by rw [mul_comm]; exact hUw
    nlinarith
  have hD : ‖Ff z ^ 2 - Uf z ^ 2‖ ≤ 2 * u * ‖Hf z‖ + ‖Ff (z ^ 2)‖ := by
    rw [ident_D hz]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]; simp [hu]
  have hD2 : ‖Ff z ^ 2 - Uf z ^ 2‖ ^ 2 ≤ 8 * u ^ 2 * ‖Hf z‖ ^ 2 + 2 * ‖Ff (z ^ 2)‖ ^ 2 := by
    have h0 : 0 ≤ ‖Ff z ^ 2 - Uf z ^ 2‖ := norm_nonneg _
    have := pow_le_pow_left₀ h0 hD 2
    nlinarith [sq_nonneg (2 * u * ‖Hf z‖ - ‖Ff (z ^ 2)‖)]
  have hH2 : ‖Ff z - Uf z‖ ^ 2 * ‖Uf z‖ ^ 2 ≤ ‖Ff z ^ 2 - Uf z ^ 2‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) H1 2
  have key : ‖Ff z - Uf z‖ ^ 2 = ‖Ff z - Uf z‖ ^ 2 * ‖Uf z‖ ^ 2 * u / 2 := by
    rw [mul_assoc, hUz]; ring
  have hLu : u ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ hu0.le hL 3
  have hHn : 0 ≤ ‖Hf z‖ ^ 2 := by positivity
  have h3 : ‖Ff z - Uf z‖ ^ 2 ≤ (8 * u ^ 2 * ‖Hf z‖ ^ 2 + 2 * ‖Ff (z ^ 2)‖ ^ 2) * u / 2 := by
    rw [key]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hH2.trans hD2) hu0.le) (by norm_num)
  have h4 : (8 * u ^ 2 * ‖Hf z‖ ^ 2 + 2 * ‖Ff (z ^ 2)‖ ^ 2) * u / 2 =
      4 * u ^ 3 * ‖Hf z‖ ^ 2 + u * ‖Ff (z ^ 2)‖ ^ 2 := by ring
  have h5 : 4 * u ^ 3 * ‖Hf z‖ ^ 2 ≤ 4 * L ^ 3 * ‖Hf z‖ ^ 2 := by gcongr
  linarith


lemma zc_sq (r φ : ℝ) : zc r φ ^ 2 = zc (r ^ 2) (2 * φ) := by
  simp only [zc, mul_pow, ← Complex.exp_nat_mul]
  push_cast; ring_nf

lemma one_le_norm_one_add {ρ θ : ℝ} (h0 : 0 < ρ) (hθ : |θ| ≤ π / 2) : 1 ≤ ‖1 + zc ρ θ‖ := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [zc, Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero]
  nlinarith [mul_nonneg h0.le hc]

/-- On `|θ| ≤ θ0` the integrand `|f - U|²` is controlled by `|H|²`. -/
lemma main_pt (hC : 0 < C) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ a)
    {x : ℝ} (hx : 1 ≤ x) {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hρ1 : 1 - ρ ≤ 1 / x)
    (hρ2 : 1 / (2 * x) ≤ 1 - ρ) {θ0 : ℝ} (hθ0 : 1 / x ≤ θ0) (hθπ : θ0 ≤ π / 2)
    (hcond : 64 * C * θ0 * x ^ (a + 1) + √((4 + 4 * C) * x) < 2 / (4 * θ0)) :
    ∀ θ : ℝ, |θ| ≤ θ0 →
      ‖Ff (zc ρ θ) - Uf (zc ρ θ)‖ ^ 2 ≤ 4 * (2 * θ0) ^ 3 * ‖Hf (zc ρ θ)‖ ^ 2 + 8 := by
  intro θ hθ
  have hx0 : 0 < x := by linarith
  have hθ0p : 0 < θ0 := lt_of_lt_of_le (by positivity) hθ0
  have hρsq0 : 0 < ρ ^ 2 := by positivity
  have hρsq1 : ρ ^ 2 < 1 := by nlinarith
  have hρsq2 : 1 / (2 * x) ≤ 1 - ρ ^ 2 := by nlinarith
  have hρsq3 : 1 - ρ ^ 2 ≤ 2 / x := by
    have : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
    rw [this]
    calc (1 - ρ) * (1 + ρ) ≤ (1 / x) * 2 := by
          apply mul_le_mul hρ1 (by linarith) (by positivity) (by positivity)
      _ = 2 / x := by ring
  have hx1 : 2 / x ≤ 2 * θ0 := by
    rw [div_eq_mul_one_div]; linarith
  have hL1 : ∀ φ : ℝ, |φ| ≤ 2 * θ0 → ‖(1 : ℂ) - zc ρ φ‖ ≤ 4 * θ0 := fun φ hφ =>
    (norm_one_sub_le h0 h1.le φ).trans (by linarith)
  have hL2 : ∀ φ : ℝ, |φ| ≤ 2 * θ0 → ‖(1 : ℂ) - zc (ρ ^ 2) φ‖ ≤ 4 * θ0 := fun φ hφ =>
    (norm_one_sub_le hρsq0 hρsq1.le φ).trans (by linarith)
  have hcond' : 16 * C * (4 * θ0) * x ^ (a + 1) + √((4 + 4 * C) * x) < 2 / (4 * θ0) := by
    have : 16 * C * (4 * θ0) * x ^ (a + 1) = 64 * C * θ0 * x ^ (a + 1) := by ring
    rw [this]; exact hcond
  have hD1 := arc_hD hC ha1 hE ha0 hx h0 h1 hρ2 (Φ := 2 * θ0) (L := 4 * θ0) (by positivity) hL1 hcond'
  have hD2 := arc_hD hC ha1 hE ha0 hx hρsq0 hρsq1 hρsq2 (Φ := 2 * θ0) (L := 4 * θ0)
    (by positivity) hL2 hcond'
  have hb1 := branch h0 h1 hD1
  have hb2 := branch hρsq0 hρsq1 hD2
  have hθ2 : |2 * θ| ≤ 2 * θ0 := by rw [abs_mul]; simp; linarith
  have hz1 : ‖zc ρ θ‖ < 1 := by rw [norm_zc h0]; exact h1
  have H1 := hb1 θ (by linarith)
  have H2 : ‖Ff (zc ρ θ ^ 2)‖ ≤ 2 * ‖Uf (zc ρ θ ^ 2)‖ := by
    rw [zc_sq]
    have hlt := hD2 (2 * θ) hθ2
    have hbb := hb2 (2 * θ) hθ2
    set w := zc (ρ ^ 2) (2 * θ)
    have hU0 : 0 < ‖Uf w‖ := norm_pos_iff.mpr (Uf_ne_zero (by rw [norm_zc hρsq0]; exact hρsq1))
    have : ‖Ff w - Uf w‖ < ‖Uf w‖ := by
      by_contra hcon
      push Not at hcon
      nlinarith [mul_le_mul_of_nonneg_right hcon hU0.le]
    have h3 := norm_sub_norm_le (Ff w) (Uf w)
    linarith
  exact alg_main hz1 (L := 2 * θ0) ((norm_one_sub_le h0 h1.le θ).trans (by linarith))
    (one_le_norm_one_add h0 (by linarith)) H1 H2


/- ## The kernel `S^j` as a polynomial -/

open Polynomial in
/-- Coefficients of `(1 + z + ... + z^(W-1))^j`. -/
noncomputable def bp (W j : ℕ) (n : ℕ) : ℝ := ((∑ i ∈ range W, (X : ℝ[X]) ^ i) ^ j).coeff n

open Polynomial in
lemma bp_nonneg (W j n : ℕ) : 0 ≤ bp W j n := by
  have hQ : ∀ m, 0 ≤ (∑ i ∈ range W, (X : ℝ[X]) ^ i).coeff m := by
    intro m
    rw [finsetSum_coeff]
    exact sum_nonneg fun i _ => by rw [coeff_X_pow]; split_ifs <;> norm_num
  induction j generalizing n with
  | zero => unfold bp; rw [pow_zero, coeff_one]; split_ifs <;> norm_num
  | succ j ih =>
    unfold bp at ih ⊢
    rw [pow_succ, coeff_mul]
    exact sum_nonneg fun p _ => mul_nonneg (ih _) (hQ _)

open Polynomial in
lemma natDegree_bp_le (W j : ℕ) : ((∑ i ∈ range W, (X : ℝ[X]) ^ i) ^ j).natDegree ≤ j * (W - 1) := by
  refine (natDegree_pow_le).trans ?_
  refine Nat.mul_le_mul_left _ ?_
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [natDegree_X_pow]; have := mem_range.mp hi; omega

open Polynomial in
lemma bp_eq_zero (W j n : ℕ) (h : j * (W - 1) < n) : bp W j n = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_bp_le W j).trans_lt h)

open Polynomial in
lemma sum_bp (W j N : ℕ) (h : j * (W - 1) < N) : ∑ i ∈ range N, bp W j i = (W : ℝ) ^ j := by
  have := eval_eq_sum_range' (p := (∑ i ∈ range W, (X : ℝ[X]) ^ i) ^ j) (n := N)
    ((natDegree_bp_le W j).trans_lt h) 1
  simp only [one_pow, mul_one, eval_pow, eval_finsetSum, eval_X] at this
  unfold bp
  rw [← this]; simp

open Polynomial in
lemma tsum_bp {z : ℂ} (W j : ℕ) : ∑' n : ℕ, (bp W j n : ℂ) * z ^ n = Sf W z ^ j := by
  have hz : ∀ n ∉ range (j * (W - 1) + 1), (bp W j n : ℂ) * z ^ n = 0 := by
    intro n hn
    have := bp_eq_zero W j n (by simpa using hn)
    simp [this]
  rw [tsum_eq_sum hz]
  have h := aeval_eq_sum_range' (R := ℝ) (S := ℂ) (p := (∑ i ∈ range W, (X : ℝ[X]) ^ i) ^ j)
    (n := j * (W - 1) + 1) (by have := natDegree_bp_le W j; omega) z
  simp only [map_pow, map_sum, aeval_X] at h
  have e : ∑ i ∈ range W, z ^ i = Sf W z := rfl
  rw [e] at h
  rw [h]
  refine sum_congr rfl fun n _ => ?_
  rw [Complex.real_smul]; rfl


lemma conv_facts {a b : ℕ → ℝ} {z : ℂ} (ha : Summable fun n => ‖(a n : ℂ) * z ^ n‖)
    (hb : Summable fun n => ‖(b n : ℂ) * z ^ n‖) :
    Summable (fun n => ‖((∑ p ∈ antidiagonal n, a p.1 * b p.2 : ℝ) : ℂ) * z ^ n‖) ∧
    HasSum (fun n => ((∑ p ∈ antidiagonal n, a p.1 * b p.2 : ℝ) : ℂ) * z ^ n)
      ((∑' n, (a n : ℂ) * z ^ n) * (∑' n, (b n : ℂ) * z ^ n)) := by
  have e : ∀ n, ∑ kl ∈ antidiagonal n, (a kl.1 : ℂ) * z ^ kl.1 * ((b kl.2 : ℂ) * z ^ kl.2)
      = ((∑ p ∈ antidiagonal n, a p.1 * b p.2 : ℝ) : ℂ) * z ^ n := by
    intro n
    push_cast; rw [sum_mul]
    refine sum_congr rfl fun kl hkl => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hkl
    rw [← hkl, pow_add]; ring
  have hn := summable_norm_sum_mul_antidiagonal_of_summable_norm ha hb
  simp_rw [e] at hn
  refine ⟨hn, ?_⟩
  have := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha hb
  simp_rw [e] at this
  rw [this]
  exact hn.of_norm.hasSum

/-- Coefficients of `S^j (f - U)`. -/
noncomputable def cn (W j n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, bp W j p.1 * (fA p.2 - uc p.2)

lemma conv_cn {z : ℂ} (hz : ‖z‖ < 1) (W j : ℕ) :
    Summable (fun n => ‖(cn W j n : ℂ) * z ^ n‖) ∧
    HasSum (fun n => (cn W j n : ℂ) * z ^ n) (Sf W z ^ j * (Ff z - Uf z)) := by
  have ha : Summable fun n => ‖(bp W j n : ℂ) * z ^ n‖ := by
    refine (summable_of_ne_finset_zero (s := range (j * (W - 1) + 1)) fun n hn => ?_).norm
    have := bp_eq_zero W j n (by simpa using hn)
    simp [this]
  have hb : Summable fun n => ‖((fA n - uc n : ℝ) : ℂ) * z ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_Ff hz).add (summable_Uf hz))
    push_cast
    rw [sub_mul]; exact norm_sub_le _ _
  obtain ⟨h1, h2⟩ := conv_facts ha hb
  refine ⟨h1, ?_⟩
  rw [tsum_bp] at h2
  have e : ∑' n : ℕ, ((fA n - uc n : ℝ) : ℂ) * z ^ n = Ff z - Uf z := by
    simp only [Complex.ofReal_sub, sub_mul]
    rw [Summable.tsum_sub (summable_Ff hz).of_norm (summable_Uf hz).of_norm]; rfl
  rw [e] at h2
  exact h2

lemma ps_cn {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W j : ℕ) (θ : ℝ) :
    ps (fun n => (cn W j n : ℂ) * (ρ : ℂ) ^ n) θ = Sf W (zc ρ θ) ^ j * (Ff (zc ρ θ) - Uf (zc ρ θ)) := by
  rw [ps_eq (fun n => (cn W j n : ℂ))]
  exact (conv_cn (by rw [norm_zc h0]; exact h1) W j).2.tsum_eq

lemma summable_cn {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (W j : ℕ) :
    Summable fun n => ‖(cn W j n : ℂ) * (ρ : ℂ) ^ n‖ :=
  (conv_cn (z := (ρ : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1) W j).1


/- ## Lower bound from the gap -/

lemma uc_ge {m M : ℕ} (h : m ≤ M) : √(2 / (4 * (M : ℝ) + 1)) ≤ uc m := by
  have h1 := uc_sq_ge m
  have hm : (m : ℝ) ≤ M := by exact_mod_cast h
  have hp : (0 : ℝ) < 4 * M + 1 := by positivity
  have h2 : 2 / (4 * (M : ℝ) + 1) ≤ uc m ^ 2 := by
    rw [div_le_iff₀ hp]; nlinarith [sq_nonneg (uc m)]
  calc √(2 / (4 * (M : ℝ) + 1)) ≤ √(uc m ^ 2) := Real.sqrt_le_sqrt h2
    _ = uc m := Real.sqrt_sq (uc_pos m).le

lemma cn_lower {X g W j : ℕ} (hj : 1 ≤ j) (hW : 1 ≤ W) (hWj : 2 * j * W ≤ g)
    (hgap : ∀ m, X < m → m < X + g → m ∉ A) {n : ℕ} (hn1 : X + g / 2 ≤ n) (hn2 : n < X + g)
    {lam : ℝ} (hlam : ∀ m, m ≤ n → lam ≤ uc m) (hlam0 : 0 ≤ lam) :
    lam * (W : ℝ) ^ j ≤ |cn W j n| := by
  have hjW : j * W ≤ g / 2 := by rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
  have hjW1 : j * (W - 1) + 1 ≤ g / 2 := by
    have : j * (W - 1) + j = j * W := by
      rw [← Nat.mul_succ]; congr 1; omega
    omega
  have hterm : ∀ p ∈ antidiagonal n, bp W j p.1 * (fA p.2 - uc p.2) = -(bp W j p.1 * uc p.2) := by
    intro p hp
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    by_cases hb : bp W j p.1 = 0
    · simp [hb]
    · have hle : p.1 ≤ j * (W - 1) := by
        by_contra hc; exact hb (bp_eq_zero W j _ (by omega))
      have : fA p.2 = 0 := by
        unfold fA
        rw [if_neg]
        exact hgap _ (by omega) (by omega)
      rw [this]; ring
  have hcn : cn W j n = -∑ p ∈ antidiagonal n, bp W j p.1 * uc p.2 := by
    unfold cn; rw [sum_congr rfl hterm, sum_neg_distrib]
  have hge : lam * (W : ℝ) ^ j ≤ ∑ p ∈ antidiagonal n, bp W j p.1 * uc p.2 := by
    calc lam * (W : ℝ) ^ j = ∑ p ∈ antidiagonal n, bp W j p.1 * lam := by
          rw [← sum_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => bp W j i) n]
          rw [sum_bp W j (n + 1) (by omega), mul_comm]
      _ ≤ _ := by
          refine sum_le_sum fun p hp => ?_
          rw [HasAntidiagonal.mem_antidiagonal] at hp
          exact mul_le_mul_of_nonneg_left (hlam _ (by omega)) (bp_nonneg W j _)
  rw [hcn, abs_neg]
  refine hge.trans ?_
  exact le_abs_self _


lemma summable_sq_norm {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖) :
    Summable fun n => ‖c n‖ ^ 2 := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) (hc.mul_left (∑' m, ‖c m‖))
  rw [sq]
  exact mul_le_mul_of_nonneg_right (hc.le_tsum n (fun m _ => norm_nonneg _)) (norm_nonneg _)

lemma I_lower {X g W j : ℕ} (hX : 1 ≤ X) (hj : 1 ≤ j) (hW : 1 ≤ W) (hWj : 2 * j * W ≤ g)
    (hgX : g ≤ X) (hgap : ∀ m, X < m → m < X + g → m ∉ A) :
    Real.exp (-4) * ((g - g / 2 : ℕ) : ℝ) * (2 / (8 * (X : ℝ) + 1)) * (W : ℝ) ^ (2 * j) ≤
      ∑' n, ‖(cn W j n : ℂ) * ((Real.exp (-1 / (X : ℝ)) : ℝ) : ℂ) ^ n‖ ^ 2 := by
  set ρ := Real.exp (-1 / (X : ℝ)) with hρ
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have h0 : 0 < ρ := Real.exp_pos _
  have h1 : ρ < 1 := by
    rw [hρ, Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) hx
  have hsum := summable_sq_norm (summable_cn h0 h1 W j)
  set Ico' := Finset.Ico (X + g / 2) (X + g) with hIco
  have hcard : (Ico'.card : ℝ) = ((g - g / 2 : ℕ) : ℝ) := by
    rw [hIco, Nat.card_Ico]; congr 1; omega
  have hterm : ∀ n ∈ Ico', Real.exp (-4) * (√(2 / (8 * (X : ℝ) + 1)) * (W : ℝ) ^ j) ^ 2 ≤
      ‖(cn W j n : ℂ) * (ρ : ℂ) ^ n‖ ^ 2 := by
    intro n hn
    rw [hIco, mem_Ico] at hn
    have hlam : ∀ m, m ≤ n → √(2 / (8 * (X : ℝ) + 1)) ≤ uc m := by
      intro m hm
      have := uc_ge (m := m) (M := 2 * X) (by omega)
      have e : (4 * ((2 * X : ℕ) : ℝ) + 1) = 8 * (X : ℝ) + 1 := by push_cast; ring
      rwa [e] at this
    have hc := cn_lower hj hW hWj hgap hn.1 hn.2 hlam (by positivity)
    rw [norm_coeff_sq h0]
    have h2 : (√(2 / (8 * (X : ℝ) + 1)) * (W : ℝ) ^ j) ^ 2 ≤ cn W j n ^ 2 := by
      rw [← sq_abs (cn W j n)]
      exact pow_le_pow_left₀ (by positivity) hc 2
    have h3 : Real.exp (-4) ≤ ρ ^ (2 * n) := by
      rw [hρ, rho_pow, Real.exp_le_exp]
      have hnX : (n : ℝ) ≤ 2 * X := by exact_mod_cast (by omega : n ≤ 2 * X)
      have : ((2 * n : ℕ) : ℝ) / X ≤ 4 := by
        rw [div_le_iff₀ hx]; push_cast; nlinarith
      linarith
    calc Real.exp (-4) * (√(2 / (8 * (X : ℝ) + 1)) * (W : ℝ) ^ j) ^ 2
        ≤ ρ ^ (2 * n) * cn W j n ^ 2 := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have := hsum.sum_le_tsum Ico' (fun n _ => by positivity)
  have h4 := Finset.card_nsmul_le_sum Ico' _ _ hterm
  rw [nsmul_eq_mul, hcard] at h4
  have e : (√(2 / (8 * (X : ℝ) + 1)) * (W : ℝ) ^ j) ^ 2 = 2 / (8 * (X : ℝ) + 1) * (W : ℝ) ^ (2 * j) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm j 2]
  rw [e] at h4
  nlinarith


/- ## Upper bound by integration -/

lemma continuous_psq {c : ℕ → ℂ} (hc : Summable fun n => ‖c n‖) : Continuous fun θ => ‖ps c θ‖ ^ 2 :=
  ((continuous_ps hc).norm).pow 2

lemma int_indicator_le {θ0 K2 : ℝ} (hθ0 : 0 ≤ θ0) (hK : 0 ≤ K2) :
    ∫ θ in (-π)..π, (Set.Icc (-θ0) θ0).indicator (fun _ => K2) θ ≤ K2 * (2 * θ0) := by
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  rw [intervalIntegral.integral_of_le hle, setIntegral_indicator measurableSet_Icc, setIntegral_const,
    smul_eq_mul]
  have : volume.real (Set.Ioc (-π) π ∩ Set.Icc (-θ0) θ0) ≤ volume.real (Set.Icc (-θ0) θ0) :=
    measureReal_mono Set.inter_subset_right (by simp)
  rw [Real.volume_real_Icc_of_le (by linarith)] at this
  calc _ ≤ (θ0 - -θ0) * K2 := mul_le_mul_of_nonneg_right this hK
    _ = _ := by ring

lemma upper_int {cF cG cH : ℕ → ℂ} (hF : Summable fun n => ‖cF n‖) (hG : Summable fun n => ‖cG n‖)
    (hH : Summable fun n => ‖cH n‖) {τ K1 K2 θ0 : ℝ} (hθ0 : 0 ≤ θ0) (hτ : 0 ≤ τ) (hK1 : 0 ≤ K1)
    (hK2 : 0 ≤ K2)
    (hpt : ∀ θ ∈ Set.Icc (-π) π, ‖ps cF θ‖ ^ 2 ≤ τ * ‖ps cG θ‖ ^ 2 + K1 * ‖ps cH θ‖ ^ 2 +
      (Set.Icc (-θ0) θ0).indicator (fun _ => K2) θ) :
    ∑' n, ‖cF n‖ ^ 2 ≤ τ * ∑' n, ‖cG n‖ ^ 2 + K1 * ∑' n, ‖cH n‖ ^ 2 + K2 * θ0 / π := by
  have hle : -π ≤ π := by linarith [Real.pi_pos]
  have hind : IntervalIntegrable ((Set.Icc (-θ0) θ0).indicator (fun _ => K2)) volume (-π) π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact (integrableOn_const (by simp)).indicator measurableSet_Icc
  have iF : IntervalIntegrable (fun θ => ‖ps cF θ‖ ^ 2) volume (-π) π :=
    (continuous_psq hF).intervalIntegrable _ _
  have iG : IntervalIntegrable (fun θ => τ * ‖ps cG θ‖ ^ 2) volume (-π) π :=
    ((continuous_psq hG).intervalIntegrable (μ := volume) (-π) π).const_mul τ
  have iH : IntervalIntegrable (fun θ => K1 * ‖ps cH θ‖ ^ 2) volume (-π) π :=
    ((continuous_psq hH).intervalIntegrable (μ := volume) (-π) π).const_mul K1
  have hmono : ∫ θ in (-π)..π, ‖ps cF θ‖ ^ 2 ≤
      ∫ θ in (-π)..π, (τ * ‖ps cG θ‖ ^ 2 + K1 * ‖ps cH θ‖ ^ 2 +
        (Set.Icc (-θ0) θ0).indicator (fun _ => K2) θ) :=
    intervalIntegral.integral_mono_on hle iF ((iG.add iH).add hind) hpt
  rw [intervalIntegral.integral_add (iG.add iH) hind, intervalIntegral.integral_add iG iH,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  have p1 := parseval hF
  have p2 := parseval hG
  have p3 := parseval hH
  have hpi : 0 < 2 * π := by positivity
  have h4 := int_indicator_le hθ0 hK2
  have h5 : ∫ θ in (-π)..π, ‖ps cF θ‖ ^ 2 ≤
      τ * (2 * π * ∑' n, ‖cG n‖ ^ 2) + K1 * (2 * π * ∑' n, ‖cH n‖ ^ 2) + K2 * (2 * θ0) := by
    have e2 : ∫ θ in (-π)..π, ‖ps cG θ‖ ^ 2 = 2 * π * ∑' n, ‖cG n‖ ^ 2 := by
      rw [← p2]; field_simp
    have e3 : ∫ θ in (-π)..π, ‖ps cH θ‖ ^ 2 = 2 * π * ∑' n, ‖cH n‖ ^ 2 := by
      rw [← p3]; field_simp
    rw [e2, e3] at hmono; linarith
  have e1 : ∫ θ in (-π)..π, ‖ps cF θ‖ ^ 2 = 2 * π * ∑' n, ‖cF n‖ ^ 2 := by
    rw [← p1]; field_simp
  rw [e1] at h5
  have : 2 * π * ∑' n, ‖cF n‖ ^ 2 ≤ 2 * π * (τ * ∑' n, ‖cG n‖ ^ 2 + K1 * ∑' n, ‖cH n‖ ^ 2 + K2 * θ0 / π) := by
    have e : 2 * π * (K2 * θ0 / π) = K2 * (2 * θ0) := by field_simp
    nlinarith
  exact le_of_mul_le_mul_left this hpi


lemma norm_one_sub_zc_neg (ρ θ : ℝ) : ‖(1 : ℂ) - zc ρ (-θ)‖ = ‖(1 : ℂ) - zc ρ θ‖ := by
  have h1 := norm_sq_one_sub ρ (-θ)
  have h2 := norm_sq_one_sub ρ θ
  have : Real.sin (-θ / 2) ^ 2 = Real.sin (θ / 2) ^ 2 := by
    rw [show -θ / 2 = -(θ / 2) by ring, Real.sin_neg]; ring
  rw [this, ← h2] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1

lemma tail_pt {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (h4 : 1 / 4 ≤ ρ) (W : ℕ) {θ0 θ : ℝ} (hθ0 : 0 < θ0)
    (hθ : θ0 ≤ |θ|) (hπ : |θ| ≤ π) : ‖Sf W (zc ρ θ)‖ ≤ 2 * π / θ0 := by
  have hsq : (1 : ℝ) / 2 ≤ √ρ := by
    rw [show (1 : ℝ) / 2 = √((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hS := norm_Sf_mul_le h0 h1 W θ
  have hlow : |θ| / π ≤ ‖(1 : ℂ) - zc ρ θ‖ := by
    have key : ∀ t : ℝ, 0 ≤ t → t ≤ π → t / π ≤ ‖(1 : ℂ) - zc ρ t‖ := by
      intro t ht htπ
      have := norm_one_sub_ge_c h0 ht htπ
      refine le_trans ?_ this
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right Real.pi_pos]
      nlinarith
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]; exact key θ h (by rwa [abs_of_nonneg h] at hπ)
    · rw [abs_of_nonpos h, ← norm_one_sub_zc_neg]
      exact key (-θ) (by linarith) (by rwa [abs_of_nonpos h] at hπ)
  have hpos : 0 < |θ| / π := by
    have : 0 < |θ| := lt_of_lt_of_le hθ0 hθ
    positivity
  have hu : 0 < ‖(1 : ℂ) - zc ρ θ‖ := lt_of_lt_of_le hpos hlow
  have h1 : ‖Sf W (zc ρ θ)‖ ≤ 2 / ‖(1 : ℂ) - zc ρ θ‖ := by
    rw [le_div_iff₀ hu]; exact hS
  refine h1.trans ?_
  rw [div_le_div_iff₀ hu hθ0]
  have : θ0 / π ≤ ‖(1 : ℂ) - zc ρ θ‖ := by
    refine le_trans ?_ hlow
    exact div_le_div_of_nonneg_right hθ Real.pi_pos.le
  have h2 : θ0 ≤ π * ‖(1 : ℂ) - zc ρ θ‖ := by
    rwa [div_le_iff₀ Real.pi_pos, mul_comm] at this
  nlinarith

lemma G_sum {ρ x : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hq : 1 / x ≤ 1 - ρ ^ 2) (hx : 0 < x) :
    ∑' n, ‖((fA n - uc n : ℝ) : ℂ) * (ρ : ℂ) ^ n‖ ^ 2 ≤ 6 * x := by
  have hq0 : 0 < ρ ^ 2 := by positivity
  have hq1 : ρ ^ 2 < 1 := by nlinarith
  have hg := hasSum_geometric_of_lt_one hq0.le hq1
  have hg6 := hg.mul_left 6
  have hsum : Summable fun n => ‖((fA n - uc n : ℝ) : ℂ) * (ρ : ℂ) ^ n‖ ^ 2 := by
    refine summable_sq_norm ?_
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_Ff (z := (ρ : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1)).add
        (summable_Uf (z := (ρ : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1)))
    push_cast
    rw [sub_mul]; exact norm_sub_le _ _
  have hle := hasSum_le (fun n => ?_) hsum.hasSum hg6
  · have hinv : (1 - ρ ^ 2)⁻¹ ≤ x := by
      have hp : 0 < 1 - ρ ^ 2 := by linarith
      rw [inv_eq_one_div, div_le_iff₀ hp]
      rw [div_le_iff₀ hx] at hq; nlinarith
    rw [hsum.hasSum.tsum_eq]; linarith
  · rw [norm_coeff_sq h0, mul_comm 2 n, pow_mul, ← pow_mul, mul_comm n 2, pow_mul]
    have h1 := uc_sq_le n
    have h2 := fA_le_one n
    have h3 := fA_nonneg n
    have : (fA n - uc n) ^ 2 ≤ 6 := by nlinarith [uc_pos n]
    exact mul_le_mul_of_nonneg_right this (by positivity) |>.trans_eq (by ring)

lemma H_sum {δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ ((1 / 2 + δ) / 2)) (X : ℕ) (hX : 2 ≤ X)
    {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hq : 1 / (X : ℝ) ≤ 1 - ρ ^ 2) :
    ∑' n, ‖(E n : ℂ) * (ρ : ℂ) ^ n‖ ^ 2 ≤ 2 * C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ) + 1) := by
  have := sum_bound hC hδ0 hδ1 hE X hX h0 h1 hq
  refine le_trans (le_of_eq (tsum_congr fun n => ?_)) this
  rw [norm_coeff_sq h0]


lemma rho_facts {x : ℝ} (hx : 2 ≤ x) :
    0 < Real.exp (-1 / x) ∧ Real.exp (-1 / x) < 1 ∧ 1 - Real.exp (-1 / x) ≤ 1 / x ∧
    1 / (2 * x) ≤ 1 - Real.exp (-1 / x) ∧ 1 / x ≤ 1 - Real.exp (-1 / x) ^ 2 ∧
    1 / 4 ≤ Real.exp (-1 / x) := by
  have hx0 : 0 < x := by linarith
  have hxe : -1 / x = -(1 / x) := by ring
  have ht1 : 1 / x ≤ 1 := by rw [div_le_one hx0]; linarith
  have ht0 : 0 ≤ 1 / x := by positivity
  refine ⟨Real.exp_pos _, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) hx0
  · rw [hxe]; exact one_sub_exp_neg_le
  · have := le_one_sub_exp_neg (t := 1 / x) ht0 ht1
    rw [hxe]; convert this using 1; field_simp
  · have e : Real.exp (-1 / x) ^ 2 = Real.exp (-(2 / x)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have := le_one_sub_exp_neg (t := 2 / x) (by positivity) (by rw [div_le_one hx0]; linarith)
    rw [e]; convert this using 1; field_simp
  · have := one_sub_exp_neg_le (t := 1 / x)
    rw [← hxe] at this
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hx
    linarith

lemma ps_cG {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (θ : ℝ) :
    ps (fun n => ((fA n - uc n : ℝ) : ℂ) * (ρ : ℂ) ^ n) θ = Ff (zc ρ θ) - Uf (zc ρ θ) := by
  have hz : ‖zc ρ θ‖ < 1 := by rw [norm_zc h0]; exact h1
  rw [ps_eq (fun n => ((fA n - uc n : ℝ) : ℂ))]
  simp only [Complex.ofReal_sub, sub_mul]
  rw [Summable.tsum_sub (summable_Ff hz).of_norm (summable_Uf hz).of_norm]; rfl

lemma ps_cH (ρ θ : ℝ) :
    ps (fun n => (E n : ℂ) * (ρ : ℂ) ^ n) θ = Hf (zc ρ θ) := by
  rw [ps_eq (fun n => (E n : ℂ))]; rfl

/-- Upper bound for `∑ |c_n|² ρ^(2n)` from the pointwise analysis. -/
lemma I_upper {δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ ((1 / 2 + δ) / 2)) (X W j : ℕ) (hX : 2 ≤ X)
    {θ0 : ℝ} (hθ0x : 1 / (X : ℝ) ≤ θ0) (hθπ : θ0 ≤ π / 2)
    (hcond : 64 * C * θ0 * (X : ℝ) ^ ((1 / 2 + δ) / 2 + 1) + √((4 + 4 * C) * X) < 2 / (4 * θ0)) :
    ∑' n, ‖(cn W j n : ℂ) * ((Real.exp (-1 / (X : ℝ)) : ℝ) : ℂ) ^ n‖ ^ 2 ≤
      ((2 * π / θ0) ^ 2) ^ j * (6 * X) +
      ((W : ℝ) ^ 2) ^ j * (4 * (2 * θ0) ^ 3 * (2 * C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ) + 1))) +
      8 * ((W : ℝ) ^ 2) ^ j * θ0 / π := by
  have hx2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
  obtain ⟨h0, h1, hρ1, hρ2, hq, h4⟩ := rho_facts hx2
  set ρ := Real.exp (-1 / (X : ℝ)) with hρ
  have hx0 : (0 : ℝ) < X := by linarith
  have hθ0p : 0 < θ0 := lt_of_lt_of_le (by positivity) hθ0x
  have ha0 : 0 ≤ (1 / 2 + δ) / 2 := by linarith
  have ha1 : (1 / 2 + δ) / 2 ≤ 1 := by linarith
  have hmain := main_pt hC ha0 ha1 hE (x := X) (by linarith) h0 h1 hρ1 hρ2 hθ0x hθπ hcond
  have hF := summable_cn h0 h1 W j
  have hG : Summable fun n => ‖((fA n - uc n : ℝ) : ℂ) * (ρ : ℂ) ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      ((summable_Ff (z := (ρ : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1)).add
        (summable_Uf (z := (ρ : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1)))
    push_cast
    rw [sub_mul]; exact norm_sub_le _ _
  have hH : Summable fun n => ‖(E n : ℂ) * (ρ : ℂ) ^ n‖ :=
    summable_Hf (z := (ρ : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact h1)
  have hup := upper_int hF hG hH (θ0 := θ0) (τ := ((2 * π / θ0) ^ 2) ^ j)
    (K1 := ((W : ℝ) ^ 2) ^ j * (4 * (2 * θ0) ^ 3)) (K2 := 8 * ((W : ℝ) ^ 2) ^ j) hθ0p.le
    (by positivity) (by positivity) (by positivity) (fun θ hθ => by
      rw [ps_cn h0 h1, ps_cG h0 h1, ps_cH]
      have hz : ‖zc ρ θ‖ < 1 := by rw [norm_zc h0]; exact h1
      have e : ‖Sf W (zc ρ θ) ^ j * (Ff (zc ρ θ) - Uf (zc ρ θ))‖ ^ 2 =
          (‖Sf W (zc ρ θ)‖ ^ 2) ^ j * ‖Ff (zc ρ θ) - Uf (zc ρ θ)‖ ^ 2 := by
        rw [norm_mul, norm_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2]
      rw [e]
      have hnn1 : 0 ≤ ‖Ff (zc ρ θ) - Uf (zc ρ θ)‖ ^ 2 := by positivity
      have hnn2 : 0 ≤ ‖Hf (zc ρ θ)‖ ^ 2 := by positivity
      by_cases hθ' : |θ| ≤ θ0
      · have hmem : θ ∈ Set.Icc (-θ0) θ0 := abs_le.mp hθ'
        rw [Set.indicator_of_mem hmem]
        have hS : (‖Sf W (zc ρ θ)‖ ^ 2) ^ j ≤ ((W : ℝ) ^ 2) ^ j := by
          have := norm_Sf_le h0 h1 W θ
          exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) this 2) j
        have hm := hmain θ hθ'
        have hτG : 0 ≤ ((2 * π / θ0) ^ 2) ^ j * ‖Ff (zc ρ θ) - Uf (zc ρ θ)‖ ^ 2 := by positivity
        calc (‖Sf W (zc ρ θ)‖ ^ 2) ^ j * ‖Ff (zc ρ θ) - Uf (zc ρ θ)‖ ^ 2
            ≤ ((W : ℝ) ^ 2) ^ j * (4 * (2 * θ0) ^ 3 * ‖Hf (zc ρ θ)‖ ^ 2 + 8) :=
              mul_le_mul hS hm hnn1 (by positivity)
          _ = ((W : ℝ) ^ 2) ^ j * (4 * (2 * θ0) ^ 3) * ‖Hf (zc ρ θ)‖ ^ 2 + 8 * ((W : ℝ) ^ 2) ^ j := by ring
          _ ≤ _ := by linarith
      · have hmem : θ ∉ Set.Icc (-θ0) θ0 := fun h => hθ' (abs_le.mpr h)
        rw [Set.indicator_of_notMem hmem]
        have hS := tail_pt h0 h1 h4 W hθ0p (le_of_not_ge hθ') (abs_le.mpr ⟨hθ.1, hθ.2⟩)
        have hS' : (‖Sf W (zc ρ θ)‖ ^ 2) ^ j ≤ ((2 * π / θ0) ^ 2) ^ j :=
          pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hS 2) j
        have hKH : 0 ≤ ((W : ℝ) ^ 2) ^ j * (4 * (2 * θ0) ^ 3) * ‖Hf (zc ρ θ)‖ ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_right hS' hnn1
        linarith)
  have hGs := G_sum h0 h1 hq hx0
  have hHs := H_sum hC hδ0 hδ1 hE X hX h0 h1 (by simpa using hq)
  have hτ0 : 0 ≤ ((2 * π / θ0) ^ 2) ^ j := by positivity
  have hK0 : 0 ≤ ((W : ℝ) ^ 2) ^ j * (4 * (2 * θ0) ^ 3) := by positivity
  calc _ ≤ _ := hup
    _ ≤ ((2 * π / θ0) ^ 2) ^ j * (6 * X) +
        ((W : ℝ) ^ 2) ^ j * (4 * (2 * θ0) ^ 3) * (2 * C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ) + 1)) +
        8 * ((W : ℝ) ^ 2) ^ j * θ0 / π := by
      have := mul_le_mul_of_nonneg_left hGs hτ0
      have := mul_le_mul_of_nonneg_left hHs hK0
      linarith
    _ = _ := by ring


/-- The deterministic core: a gap of length `g` after `X ∈ A` forces an inequality that fails
for large `X`. -/
lemma core {δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ ((1 / 2 + δ) / 2)) {X g W j : ℕ} (hX : 2 ≤ X)
    (hj : 1 ≤ j) (hW : 1 ≤ W) (hWj : 2 * j * W ≤ g) (hgX : g ≤ X)
    (hgap : ∀ m, X < m → m < X + g → m ∉ A) {θ0 : ℝ} (hθ0x : 1 / (X : ℝ) ≤ θ0) (hθπ : θ0 ≤ π / 2)
    (hcond : 64 * C * θ0 * (X : ℝ) ^ ((1 / 2 + δ) / 2 + 1) + √((4 + 4 * C) * X) < 2 / (4 * θ0)) :
    Real.exp (-4) * ((g - g / 2 : ℕ) : ℝ) * (2 / (8 * (X : ℝ) + 1)) * ((W : ℝ) ^ 2) ^ j ≤
      ((2 * π / θ0) ^ 2) ^ j * (6 * X) +
      ((W : ℝ) ^ 2) ^ j * (4 * (2 * θ0) ^ 3 * (2 * C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ) + 1))) +
      8 * ((W : ℝ) ^ 2) ^ j * θ0 / π := by
  have hl := I_lower (by omega) hj hW hWj hgX hgap
  have hu := I_upper hC hδ0 hδ1 hE X W j hX hθ0x hθπ hcond
  rw [pow_mul] at hl
  exact hl.trans hu


/- ## Asymptotics -/

lemma ev_le (K p q ε : ℝ) (hpq : p < q) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, K * x ^ p ≤ ε * x ^ q := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).const_mul K
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_lt_const hε, Filter.eventually_gt_atTop 0] with x hx hx0
  have e : x ^ p = x ^ (-(q - p)) * x ^ q := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg hx0.le _)

lemma ev_lt_one (K p : ℝ) (hp : p < 0) : ∀ᶠ x : ℝ in Filter.atTop, K * x ^ p < 1 := by
  have := ev_le K p 0 (1 / 2) hp (by norm_num)
  filter_upwards [this] with x hx
  rw [Real.rpow_zero] at hx; linarith

lemma rpow_sq_mul {x : ℝ} (hx : 0 < x) (e f : ℝ) : (x ^ e) ^ 2 * x ^ f = x ^ (2 * e + f) := by
  rw [← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hx.le, ← Real.rpow_add hx]
  congr 1; push_cast; ring

lemma rpow_cube {x : ℝ} (hx : 0 < x) (e : ℝ) : (x ^ e) ^ 3 = x ^ (3 * e) := by
  rw [← Real.rpow_natCast (x ^ e) 3, ← Real.rpow_mul hx.le]; push_cast; rw [mul_comm e 3]


/-- The finitely many "for large `x`" facts used in `gap_contra`, with `σ = 5/8 + δ`,
`η = δ/10`, `c = e^(-4)/18`. -/
lemma ev_bundle {δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hC : 0 < C) (j : ℕ)
    (hj : 20 / δ ≤ j) :
    ∀ᶠ x : ℝ in Filter.atTop,
      16 ≤ x ∧ 8 * (j : ℝ) ≤ x ^ (5 / 8 + δ) ∧ 8 * (j : ℝ) * x ^ (δ / 10 - (5 / 8 + δ)) ≤ 1 ∧
      128 * C * (8 * (j : ℝ)) ^ 2 * x ^ (2 * (δ / 10 - (5 / 8 + δ)) + ((1 / 2 + δ / 2) / 2 + 1)) +
        2 * (8 * (j : ℝ)) * √(4 + 4 * C) * x ^ (δ / 10 - (5 / 8 + δ) + 1 / 2) < 1 ∧
      6 * (2 * π) ^ (2 * j) * x ^ (1 - 2 * j * (δ / 10)) ≤
        (Real.exp (-4) / 18 / 4) * x ^ ((5 / 8 + δ) - 1) ∧
      64 * C ^ 2 * (8 * (j : ℝ)) ^ 3 * x ^ (3 * (δ / 10 - (5 / 8 + δ)) + ((1 / 2 + δ / 2) + 1)) ≤
        (Real.exp (-4) / 18 / 4) * x ^ ((5 / 8 + δ) - 1) ∧
      (64 * j / π) * x ^ (δ / 10 - (5 / 8 + δ)) ≤ (Real.exp (-4) / 18 / 4) * x ^ ((5 / 8 + δ) - 1) := by
  have hc : 0 < Real.exp (-4) / 18 / 4 := by positivity
  have hj20 : 20 / δ ≤ j := hj
  have hjδ : 20 ≤ j * δ := by rwa [div_le_iff₀ hδ0] at hj20
  have e1 := Filter.eventually_ge_atTop (16 : ℝ)
  have e2 := (tendsto_rpow_atTop (show 0 < 5 / 8 + δ by linarith)).eventually_ge_atTop (8 * (j : ℝ))
  have e3 := ev_lt_one (8 * (j : ℝ)) (δ / 10 - (5 / 8 + δ)) (by linarith)
  have e4a := ev_lt_one (2 * (128 * C * (8 * (j : ℝ)) ^ 2))
    (2 * (δ / 10 - (5 / 8 + δ)) + ((1 / 2 + δ / 2) / 2 + 1)) (by linarith)
  have e4b := ev_lt_one (2 * (2 * (8 * (j : ℝ)) * √(4 + 4 * C))) (δ / 10 - (5 / 8 + δ) + 1 / 2)
    (by linarith)
  have e5 := ev_le (6 * (2 * π) ^ (2 * j)) (1 - 2 * j * (δ / 10)) ((5 / 8 + δ) - 1)
    (Real.exp (-4) / 18 / 4) (by nlinarith) hc
  have e6 := ev_le (64 * C ^ 2 * (8 * (j : ℝ)) ^ 3)
    (3 * (δ / 10 - (5 / 8 + δ)) + ((1 / 2 + δ / 2) + 1)) ((5 / 8 + δ) - 1)
    (Real.exp (-4) / 18 / 4) (by linarith) hc
  have e7 := ev_le (64 * j / π) (δ / 10 - (5 / 8 + δ)) ((5 / 8 + δ) - 1)
    (Real.exp (-4) / 18 / 4) (by linarith) hc
  filter_upwards [e1, e2, e3.and (e4a.and e4b), e5, e6, e7] with x h1 h2 h3 h5 h6 h7
  refine ⟨h1, h2, h3.1.le, ?_, h5, h6, h7⟩
  have a := h3.2.1
  have b := h3.2.2
  linarith


set_option maxHeartbeats 1600000 in
lemma gap_contra {δ C : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16) (hC : 0 < C)
    (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ ((1 / 2 + δ / 2) / 2)) (j : ℕ) (hj : 20 / δ ≤ j) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ X g : ℕ, (X : ℝ) = x → g = ⌊x ^ (5 / 8 + δ)⌋₊ →
      (∀ m, X < m → m < X + g → m ∉ A) → False := by
  filter_upwards [ev_bundle hδ0 hδ1 hC j hj] with x ⟨h16, h8j, hθb, hcb, h5, h6, h7⟩ X g hXx hg hgap
  subst hXx
  have hx0 : (0 : ℝ) < X := by linarith
  have hX2 : 2 ≤ X := by
    have : (2 : ℝ) ≤ X := by linarith
    exact_mod_cast this
  have hx1 : (1 : ℝ) ≤ X := by linarith
  have hjδ : 20 ≤ j * δ := by rwa [div_le_iff₀ hδ0] at hj
  have hj1' : (1 : ℝ) ≤ j := by nlinarith
  have hj1 : 1 ≤ j := by exact_mod_cast hj1'
  have hjpos : (0 : ℝ) < j := by linarith
  set u : ℝ := (X : ℝ) ^ (5 / 8 + δ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hx0.le _
  have hg1 : (g : ℝ) ≤ u := by rw [hg]; exact Nat.floor_le hu0
  have hg2 : u < g + 1 := by rw [hg]; exact Nat.lt_floor_add_one u
  have hg3 : 4 * (j : ℝ) ≤ g := by linarith
  have huX : u ≤ X := by
    calc u ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      _ = X := Real.rpow_one _
  have hgX : g ≤ X := by exact_mod_cast hg1.trans huX
  set W : ℕ := g / (2 * j) with hW
  have hWj : 2 * j * W ≤ g := Nat.mul_div_le g (2 * j)
  have hWr : (2 * j : ℝ) * W ≤ g := by exact_mod_cast hWj
  have hmod : g < 2 * j * W + 2 * j := by
    have h1 : 2 * j * W + g % (2 * j) = g := Nat.div_add_mod g (2 * j)
    have h2 : g % (2 * j) < 2 * j := Nat.mod_lt g (show 0 < 2 * j by omega)
    calc g = 2 * j * W + g % (2 * j) := h1.symm
      _ < 2 * j * W + 2 * j := Nat.add_lt_add_left h2 _
  have hmodr : (g : ℝ) < 2 * j * W + 2 * j := by exact_mod_cast hmod
  have hWu : u / (8 * j) < W := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hW1 : 1 ≤ W := by
    have : (1 : ℝ) < W := lt_of_le_of_lt (by rw [le_div_iff₀ (by positivity)]; linarith) hWu
    exact_mod_cast this.le
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW1
  have hWX : (W : ℝ) ≤ X := by
    have : W ≤ g := by nlinarith
    exact_mod_cast this.trans hgX
  set η : ℝ := δ / 10 with hη
  set θ0 : ℝ := (X : ℝ) ^ η / W with hθ0
  have hxη : 1 ≤ (X : ℝ) ^ η := Real.one_le_rpow hx1 (by positivity)
  have hθpos : 0 < θ0 := by positivity
  have hθ_ub : θ0 ≤ 8 * j * (X : ℝ) ^ (η - (5 / 8 + δ)) := by
    rw [Real.rpow_sub hx0, ← hu]
    have h8 : (0 : ℝ) < 8 * j := by positivity
    have hupos : 0 < u := by have : 0 < 8 * (j : ℝ) := h8; linarith
    rw [hθ0, div_le_iff₀ hWpos]
    have : 8 * (j : ℝ) * ((X : ℝ) ^ η / u) * W = 8 * j * W * (X : ℝ) ^ η / u := by ring
    rw [this, le_div_iff₀ hupos]
    have h3 : u ≤ 8 * j * W := by
      have := (div_lt_iff₀ h8).mp hWu |>.le
      linarith
    nlinarith [Real.rpow_nonneg hx0.le η]
  have hθ_lb : 1 / (X : ℝ) ≤ θ0 := by
    rw [hθ0]
    calc 1 / (X : ℝ) ≤ 1 / W := one_div_le_one_div_of_le hWpos hWX
      _ ≤ (X : ℝ) ^ η / W := div_le_div_of_nonneg_right hxη hWpos.le
  have hθ1 : θ0 ≤ π / 2 := by
    have := hθ_ub.trans hθb
    linarith [Real.pi_gt_three]
  have hcond : 64 * C * θ0 * (X : ℝ) ^ ((1 / 2 + δ / 2) / 2 + 1) + √((4 + 4 * C) * X) <
      2 / (4 * θ0) := by
    rw [lt_div_iff₀ (by positivity)]
    have hsq : √((4 + 4 * C) * X) = √(4 + 4 * C) * (X : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by positivity) (X : ℝ), Real.sqrt_eq_rpow (X : ℝ)]
    set e := η - (5 / 8 + δ) with he
    set Xa := (X : ℝ) ^ ((1 / 2 + δ / 2) / 2 + 1) with hXa
    have hXa0 : 0 ≤ Xa := Real.rpow_nonneg hx0.le _
    have hXe : 0 ≤ (X : ℝ) ^ e := Real.rpow_nonneg hx0.le _
    have hsq0 : 0 ≤ √(4 + 4 * C) := Real.sqrt_nonneg _
    have hXh : 0 ≤ (X : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have t1 : 128 * C * θ0 ^ 2 * Xa ≤ 128 * C * (8 * j * (X : ℝ) ^ e) ^ 2 * Xa := by
      gcongr
    have t2 : 2 * θ0 * (√(4 + 4 * C) * (X : ℝ) ^ (1 / 2 : ℝ)) ≤
        2 * (8 * j * (X : ℝ) ^ e) * (√(4 + 4 * C) * (X : ℝ) ^ (1 / 2 : ℝ)) := by
      gcongr
    have e1 : 128 * C * (8 * j * (X : ℝ) ^ e) ^ 2 * Xa =
        128 * C * (8 * (j : ℝ)) ^ 2 * (X : ℝ) ^ (2 * e + ((1 / 2 + δ / 2) / 2 + 1)) := by
      rw [← rpow_sq_mul hx0, mul_pow]; ring
    have e2 : 2 * (8 * j * (X : ℝ) ^ e) * (√(4 + 4 * C) * (X : ℝ) ^ (1 / 2 : ℝ)) =
        2 * (8 * (j : ℝ)) * √(4 + 4 * C) * (X : ℝ) ^ (e + 1 / 2) := by
      rw [Real.rpow_add hx0]; ring
    rw [hsq]
    have : (64 * C * θ0 * Xa + √(4 + 4 * C) * (X : ℝ) ^ (1 / 2 : ℝ)) * (4 * θ0) =
        2 * (128 * C * θ0 ^ 2 * Xa + 2 * θ0 * (√(4 + 4 * C) * (X : ℝ) ^ (1 / 2 : ℝ))) := by ring
    rw [this]
    rw [e1] at t1; rw [e2] at t2
    linarith only [t1, t2, hcb]
  have hcore := core (δ := δ / 2) hC (by linarith) (by linarith) hE hX2 hj1 hW1 hWj hgX hgap
    hθ_lb hθ1 hcond
  set P : ℝ := ((W : ℝ) ^ 2) ^ j with hP
  have hPpos : 0 < P := by positivity
  set T : ℝ := (X : ℝ) ^ η with hT
  have hTpos : 0 < T := by positivity
  have hτ : ((2 * π / θ0) ^ 2) ^ j = P * ((2 * π / T) ^ 2) ^ j := by
    have : 2 * π / θ0 = W * (2 * π / T) := by
      rw [hθ0]; field_simp
    rw [this, mul_pow, mul_pow, hP]
  have hdiv : Real.exp (-4) * ((g - g / 2 : ℕ) : ℝ) * (2 / (8 * (X : ℝ) + 1)) ≤
      ((2 * π / T) ^ 2) ^ j * (6 * X) +
        4 * (2 * θ0) ^ 3 * (2 * C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ / 2) + 1)) + 8 * θ0 / π := by
    have h1 : ((2 * π / θ0) ^ 2) ^ j * (6 * X) +
        P * (4 * (2 * θ0) ^ 3 * (2 * C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ / 2) + 1))) + 8 * P * θ0 / π =
        (((2 * π / T) ^ 2) ^ j * (6 * X) +
        4 * (2 * θ0) ^ 3 * (2 * C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ / 2) + 1)) + 8 * θ0 / π) * P := by
      rw [hτ]; ring
    rw [h1] at hcore
    exact le_of_mul_le_mul_right hcore hPpos
  -- lower bound for the left side
  set c : ℝ := Real.exp (-4) / 18 with hc
  have hcpos : 0 < c := by positivity
  have hq : (X : ℝ) ^ ((5 / 8 + δ) - 1) = u / X := Real.rpow_sub_one hx0.ne' _
  have hXq : 0 < (X : ℝ) ^ ((5 / 8 + δ) - 1) := by positivity
  have hL : c * (X : ℝ) ^ ((5 / 8 + δ) - 1) ≤
      Real.exp (-4) * ((g - g / 2 : ℕ) : ℝ) * (2 / (8 * (X : ℝ) + 1)) := by
    have h1 : (g : ℝ) ≤ 2 * ((g - g / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : g ≤ 2 * (g - g / 2))
    have h2 : u / 2 ≤ g := by linarith
    have h3 : 2 / (9 * (X : ℝ)) ≤ 2 / (8 * (X : ℝ) + 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h4 : u / 4 ≤ ((g - g / 2 : ℕ) : ℝ) := by linarith
    have h5' : c * (u / X) = Real.exp (-4) * (u / 4) * (2 / (9 * (X : ℝ))) := by
      rw [hc]; field_simp; ring
    rw [hq, h5']
    have hE4 := Real.exp_pos (-4)
    calc Real.exp (-4) * (u / 4) * (2 / (9 * (X : ℝ))) ≤
        Real.exp (-4) * ((g - g / 2 : ℕ) : ℝ) * (2 / (9 * (X : ℝ))) := by gcongr
      _ ≤ _ := by gcongr
  -- upper bounds on the right side
  have t1 : ((2 * π / T) ^ 2) ^ j * (6 * X) =
      6 * (2 * π) ^ (2 * j) * (X : ℝ) ^ (1 - 2 * (j : ℝ) * η) := by
    have hT2 : T ^ (2 * j) = (X : ℝ) ^ (2 * (j : ℝ) * η) := by
      rw [hT, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; push_cast; ring_nf
    rw [← pow_mul, div_pow, hT2, Real.rpow_sub hx0, Real.rpow_one]
    have : 0 < (X : ℝ) ^ (2 * (j : ℝ) * η) := by positivity
    field_simp
  have t2 : 4 * (2 * θ0) ^ 3 * (2 * C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ / 2) + 1)) ≤
      64 * C ^ 2 * (8 * (j : ℝ)) ^ 3 *
        (X : ℝ) ^ (3 * (η - (5 / 8 + δ)) + ((1 / 2 + δ / 2) + 1)) := by
    have hx3 : (X : ℝ) ^ (3 * (η - (5 / 8 + δ)) + ((1 / 2 + δ / 2) + 1)) =
        ((X : ℝ) ^ (η - (5 / 8 + δ))) ^ 3 * (X : ℝ) ^ ((1 / 2 + δ / 2) + 1) := by
      rw [Real.rpow_add hx0, rpow_cube hx0]
    rw [hx3]
    have h1 : θ0 ^ 3 ≤ (8 * j * (X : ℝ) ^ (η - (5 / 8 + δ))) ^ 3 := by gcongr
    have h2 : 0 ≤ C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ / 2) + 1) := by positivity
    calc 4 * (2 * θ0) ^ 3 * (2 * C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ / 2) + 1))
        = 64 * θ0 ^ 3 * (C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ / 2) + 1)) := by ring
      _ ≤ 64 * (8 * j * (X : ℝ) ^ (η - (5 / 8 + δ))) ^ 3 * (C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ / 2) + 1)) := by
          gcongr
      _ = _ := by rw [mul_pow]; ring
  have t3 : 8 * θ0 / π ≤ 64 * j / π * (X : ℝ) ^ (η - (5 / 8 + δ)) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith) Real.pi_pos.le
  have hfin : c * (X : ℝ) ^ ((5 / 8 + δ) - 1) ≤ 3 * (c / 4 * (X : ℝ) ^ ((5 / 8 + δ) - 1)) := by
    refine hL.trans (hdiv.trans ?_)
    rw [t1]
    have h5' : 6 * (2 * π) ^ (2 * j) * (X : ℝ) ^ (1 - 2 * (j : ℝ) * η) ≤
        c / 4 * (X : ℝ) ^ ((5 / 8 + δ) - 1) := by
      have : c / 4 = Real.exp (-4) / 18 / 4 := by rw [hc]
      rw [this]; exact h5
    have hh6 : 64 * C ^ 2 * (8 * (j : ℝ)) ^ 3 *
        (X : ℝ) ^ (3 * (η - (5 / 8 + δ)) + ((1 / 2 + δ / 2) + 1)) ≤
        c / 4 * (X : ℝ) ^ ((5 / 8 + δ) - 1) := by
      have : c / 4 = Real.exp (-4) / 18 / 4 := by rw [hc]
      rw [this]; exact h6
    have hh7 : 64 * j / π * (X : ℝ) ^ (η - (5 / 8 + δ)) ≤ c / 4 * (X : ℝ) ^ ((5 / 8 + δ) - 1) := by
      have : c / 4 = Real.exp (-4) / 18 / 4 := by rw [hc]
      rw [this]; exact h7
    linarith only [h5', hh6, hh7, t2, t3]
  nlinarith only [hfin, hcpos, hXq]

/-- Long gaps in Rosen's sequence contradict `Erdos954.erdos_954`. -/
theorem not_erdos_954_of_gaps (δ : ℝ) (hδ : 0 < δ)
    (h : ∃ᶠ k : ℕ in Filter.atTop, ((rosen k : ℝ)) ^ (5 / 8 + δ) ≤ (rosen (k + 1) : ℝ) - rosen k) :
    ¬ (type_of% @Erdos954.erdos_954) := by
  intro H
  set δ' : ℝ := min δ (1 / 16) with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'1 : δ' ≤ 1 / 16 := min_le_right _ _
  have hδ'δ : δ' ≤ δ := min_le_left _ _
  obtain ⟨C, hC, hE⟩ := exists_C (δ := δ' / 2) (by positivity) (H (δ' / 2 / 2) (by positivity))
  have hE' : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ ((1 / 2 + δ' / 2) / 2) := hE
  have hev := gap_contra hδ'0 hδ'1 hC hE' (⌈20 / δ'⌉₊) (Nat.le_ceil _)
  have hev' := (tendsto_natCast_atTop_atTop.comp rosen_strictMono.tendsto_atTop).eventually hev
  obtain ⟨k, hk, hk1, hkev⟩ := (h.and_eventually ((Filter.eventually_ge_atTop 1).and hev')).exists
  have hy1 : 1 ≤ rosen k := rosen_pos_iff.mpr hk1
  have hy : (1 : ℝ) ≤ rosen k := by exact_mod_cast hy1
  have hk' : ((rosen k : ℝ)) ^ (5 / 8 + δ') ≤ (rosen (k + 1) : ℝ) - rosen k :=
    (Real.rpow_le_rpow_of_exponent_le hy (by linarith)).trans hk
  refine hkev (rosen k) ⌊((rosen k : ℕ) : ℝ) ^ (5 / 8 + δ')⌋₊ rfl rfl ?_
  rintro m hm1 hm2 ⟨i, rfl⟩
  have hik : k < i := rosen_strictMono.lt_iff_lt.mp hm1
  have h2 : rosen (k + 1) ≤ rosen i := rosen_strictMono.monotone hik
  have h3 : ((⌊((rosen k : ℕ) : ℝ) ^ (5 / 8 + δ')⌋₊ : ℕ) : ℝ) ≤ ((rosen k : ℕ) : ℝ) ^ (5 / 8 + δ') :=
    Nat.floor_le (Real.rpow_nonneg (by positivity) _)
  have h4 : (rosen (k + 1) : ℝ) ≤ rosen i := by exact_mod_cast h2
  have h5 : (rosen i : ℝ) < rosen k + ⌊((rosen k : ℕ) : ℝ) ^ (5 / 8 + δ')⌋₊ := by exact_mod_cast hm2
  linarith

end Rosen954

#print axioms Rosen954.not_erdos_954_of_gaps
