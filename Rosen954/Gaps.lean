import Rosen954.Cluster

open Finset Filter Topology MeasureTheory Set
open Erdos954
open OMA.R_Erdos954_erdos_954_variants_upper_R1
open scoped Classical

namespace Rosen954
open Cluster

/-- `F(r) = ∑_{a ∈ A} r^a`. -/
noncomputable def Fz (r : ℝ) : ℝ := ∑' n : ℕ, fA n * r ^ n
/-- `H(r) = ∑ E(n) r^n`. -/
noncomputable def Hz (r : ℝ) : ℝ := ∑' n : ℕ, E n * r ^ n

lemma summable_fz {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun n : ℕ => fA n * r ^ n := by
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (fA_nonneg n) (pow_nonneg h0 n))
    (fun n => mul_le_of_le_one_left (pow_nonneg h0 n) (fA_le_one n)) (summable_geometric_of_lt_one h0 h1)

lemma summable_hz {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun n : ℕ => E n * r ^ n := by
  have := summable_Hf (z := (r : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg h0])
  refine this.congr fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (E_nonneg n)]

lemma Fz_nonneg {r : ℝ} (h0 : 0 ≤ r) : 0 ≤ Fz r :=
  tsum_nonneg fun n => mul_nonneg (fA_nonneg n) (pow_nonneg h0 n)

lemma Hz_nonneg {r : ℝ} (h0 : 0 ≤ r) : 0 ≤ Hz r :=
  tsum_nonneg fun n => mul_nonneg (E_nonneg n) (pow_nonneg h0 n)

lemma ident_real {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Fz r ^ 2 + Fz (r ^ 2) = 2 * (1 - r) * Hz r + 2 / (1 - r) := by
  have hn : ‖(r : ℂ)‖ < 1 := by rwa [Complex.norm_real, Real.norm_of_nonneg h0]
  have := ident hn
  have hF : ∀ x : ℝ, Ff (x : ℂ) = (Fz x : ℂ) := fun x => by
    unfold Ff Fz; rw [Complex.ofReal_tsum]; push_cast; rfl
  have hH : Hf (r : ℂ) = (Hz r : ℂ) := by
    unfold Hf Hz; rw [Complex.ofReal_tsum]; push_cast; rfl
  rw [show (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) by push_cast; rfl, hF, hF, hH] at this
  exact_mod_cast this

/-- From the upper bound: `0 ≤ E n ≤ ε n + C`. -/
lemma E_le_lin (hU : type_of% @Erdos954.erdos_954.variants.upper) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, E n ≤ ε * n + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hU ε hε)
  refine ⟨∑ n ∈ range N, E n, fun n => ?_⟩
  by_cases h : N ≤ n
  · have := hN n h
    have h2 : E n = (solutionCount n : ℝ) - n := by unfold E; rw [solutionCount_eq]
    rw [h2]
    have : 0 ≤ ∑ n ∈ range N, E n := sum_nonneg fun n _ => E_nonneg n
    nlinarith
  · have : E n ≤ ∑ m ∈ range N, E m :=
      single_le_sum (f := E) (fun m _ => E_nonneg m) (mem_range.mpr (by omega))
    have : 0 ≤ ε * n := by positivity
    linarith


lemma Hz_le {r ε C : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hE : ∀ n : ℕ, E n ≤ ε * n + C) :
    2 * (1 - r) ^ 2 * Hz r ≤ 2 * ε * r + 2 * C * (1 - r) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg h0]
  have s1 : Summable fun n : ℕ => (n : ℝ) * r ^ n := summable_pow_mul_geometric_of_norm_lt_one 1 hn |>.congr
    fun n => by simp
  have s2 : Summable fun n : ℕ => r ^ n := summable_geometric_of_lt_one h0 h1
  have : Hz r ≤ ∑' n : ℕ, (ε * ((n : ℝ) * r ^ n) + C * r ^ n) := by
    refine Summable.tsum_le_tsum (fun n => ?_) (summable_hz h0 h1) ((s1.mul_left ε).add (s2.mul_left C))
    have := mul_le_mul_of_nonneg_right (hE n) (pow_nonneg h0 n)
    linarith
  rw [Summable.tsum_add (s1.mul_left ε) (s2.mul_left C), tsum_mul_left, tsum_mul_left,
    tsum_coe_mul_geometric_of_norm_lt_one hn, tsum_geometric_of_lt_one h0 h1] at this
  have h1r : 0 < 1 - r := by linarith
  have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * (1 - r) ^ 2)
  refine this.trans (le_of_eq ?_)
  field_simp

lemma G_eq {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (1 - r) * Fz r ^ 2 + (1 - r) * Fz (r ^ 2) = 2 + 2 * (1 - r) ^ 2 * Hz r := by
  have h1r : 0 < 1 - r := by linarith
  have := ident_real h0 h1
  calc _ = (1 - r) * (Fz r ^ 2 + Fz (r ^ 2)) := by ring
    _ = _ := by rw [this]; field_simp; ring

lemma Fz_sq_le_K (hU : type_of% @Erdos954.erdos_954.variants.upper) :
    ∃ K : ℝ, ∀ r : ℝ, 0 ≤ r → r < 1 → (1 - r) * Fz r ^ 2 ≤ K := by
  obtain ⟨C, hC⟩ := E_le_lin hU one_pos
  refine ⟨4 + 2 * |C|, fun r h0 h1 => ?_⟩
  have := G_eq h0 h1
  have h2 := Hz_le h0 h1 hC
  have h3 : 0 ≤ (1 - r) * Fz (r ^ 2) := mul_nonneg (by linarith) (Fz_nonneg (by positivity))
  have h4 : C * (1 - r) ≤ |C| := by
    calc C * (1 - r) ≤ |C * (1 - r)| := le_abs_self _
      _ = |C| * (1 - r) := by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - r)]
      _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg _) (by linarith)
  nlinarith

lemma tendsto_small (hU : type_of% @Erdos954.erdos_954.variants.upper) :
    Tendsto (fun r : ℝ => (1 - r) * Fz (r ^ 2)) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨K, hK⟩ := Fz_sq_le_K hU
  have hlim : Tendsto (fun r : ℝ => √(K * (1 - r))) (𝓝[<] 1) (𝓝 0) := by
    have : Continuous fun r : ℝ => √(K * (1 - r)) := by fun_prop
    simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    exact mul_nonneg (by linarith [hr.2]) (Fz_nonneg (by nlinarith [hr.1]))
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    obtain ⟨hr0, hr1⟩ := hr
    have h2 := hK (r ^ 2) (by positivity) (by nlinarith)
    have h3 : (1 - r) * Fz (r ^ 2) ^ 2 ≤ K := by
      refine le_trans ?_ h2
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    apply Real.le_sqrt_of_sq_le
    have : ((1 - r) * Fz (r ^ 2)) ^ 2 = (1 - r) * ((1 - r) * Fz (r ^ 2) ^ 2) := by ring
    rw [this, mul_comm K]
    exact mul_le_mul_of_nonneg_left h3 (by linarith)

/-- `(1 - r) F(r)² → 2` as `r → 1⁻`. -/
lemma tendsto_G (hU : type_of% @Erdos954.erdos_954.variants.upper) :
    Tendsto (fun r : ℝ => (1 - r) * Fz r ^ 2) (𝓝[<] 1) (𝓝 2) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hs := ((tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_small hU)).eventually
      (lt_mem_nhds (show a < 2 - 0 by linarith))
    filter_upwards [hs, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr hr'
    have := G_eq hr'.1.le hr'.2
    have := Hz_nonneg hr'.1.le
    nlinarith [sq_nonneg (1 - r)]
  · intro a ha
    obtain ⟨C, hC⟩ := E_le_lin hU (show 0 < (a - 2) / 4 by linarith)
    have hc : Continuous (fun r : ℝ => 2 + 2 * ((a - 2) / 4) * r + 2 * C * (1 - r)) := by fun_prop
    have : Tendsto _ (𝓝[<] (1 : ℝ)) _ := (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hev := this.eventually (gt_mem_nhds (show 2 + 2 * ((a - 2) / 4) * 1 + 2 * C * (1 - 1) < a by linarith))
    filter_upwards [hev, Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr hr'
    have h1 := G_eq hr'.1.le hr'.2
    have h2 := Hz_le hr'.1.le hr'.2 hC
    have h3 : 0 ≤ (1 - r) * Fz (r ^ 2) := mul_nonneg (by linarith [hr'.2]) (Fz_nonneg (by nlinarith [hr'.1]))
    linarith


lemma tendsto_Fm (hU : type_of% @Erdos954.erdos_954.variants.upper) (m : ℕ) (hm : 1 ≤ m) :
    Tendsto (fun r : ℝ => √(1 - r) * Fz (r ^ m)) (𝓝[<] 1) (𝓝 (√2 / √m)) := by
  have hpow : Tendsto (fun r : ℝ => r ^ m) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Continuous fun r : ℝ => r ^ m := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
      exact pow_lt_one₀ hr.1.le hr.2 (by omega)
  have h1 : Tendsto (fun r : ℝ => (1 - r ^ m) * Fz (r ^ m) ^ 2) (𝓝[<] 1) (𝓝 2) :=
    (tendsto_G hU).comp hpow
  have h2 : Tendsto (fun r : ℝ => (∑ i ∈ range m, r ^ i)⁻¹) (𝓝[<] 1) (𝓝 ((m : ℝ)⁻¹)) := by
    have : Continuous fun r : ℝ => ∑ i ∈ range m, r ^ i := by fun_prop
    have h := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h
    exact h.inv₀ (by positivity)
  have h3 := h2.mul h1
  have h4 : Tendsto (fun r : ℝ => (1 - r) * Fz (r ^ m) ^ 2) (𝓝[<] 1) (𝓝 ((m : ℝ)⁻¹ * 2)) := by
    refine h3.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
    have hs : 0 < ∑ i ∈ range m, r ^ i :=
      sum_pos (fun i _ => pow_pos hr.1 i) (nonempty_range_iff.mpr (by omega))
    have := mul_neg_geom_sum r m
    rw [← this]; field_simp
  have h5 := h4.sqrt
  have e : √((m : ℝ)⁻¹ * 2) = √2 / √m := by
    rw [mul_comm, Real.sqrt_mul (by norm_num), Real.sqrt_inv, div_eq_mul_inv]
  rw [e] at h5
  refine h5.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  rw [Real.sqrt_mul (by linarith [hr.2]), Real.sqrt_sq (Fz_nonneg (by have := hr.1; positivity))]


/-- `T_r(f) = √(1-r) ∑_{a ∈ A} r^a f(r^a)`. -/
noncomputable def Tr (r : ℝ) (f : ℝ → ℝ) : ℝ := √(1 - r) * ∑' n : ℕ, fA n * r ^ n * f (r ^ n)

/-- The limit functional on monomials: `L(X^i) = (i+1)^(-1/2)`. -/
noncomputable def Lp (p : Polynomial ℝ) : ℝ :=
  ∑ i ∈ range (p.natDegree + 1), p.coeff i / √((i : ℝ) + 1)

lemma Tr_poly {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (p : Polynomial ℝ) :
    Tr r (fun x => p.eval x) =
      ∑ i ∈ range (p.natDegree + 1), p.coeff i * (√(1 - r) * Fz (r ^ (i + 1))) := by
  unfold Tr
  have hs : ∀ i ∈ range (p.natDegree + 1),
      Summable fun n : ℕ => p.coeff i * (fA n * (r ^ (i + 1)) ^ n) := fun i _ =>
    (summable_fz (pow_nonneg h0 _) (pow_lt_one₀ h0 h1 (by omega))).mul_left _
  have : ∀ n : ℕ, fA n * r ^ n * p.eval (r ^ n) =
      ∑ i ∈ range (p.natDegree + 1), p.coeff i * (fA n * (r ^ (i + 1)) ^ n) := fun n => by
    rw [Polynomial.eval_eq_sum_range, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, ← pow_mul]
    have : r ^ ((i + 1) * n) = r ^ n * r ^ (n * i) := by rw [← pow_add]; ring_nf
    rw [this]; ring
  simp_rw [this]
  rw [Summable.tsum_finsetSum hs, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [tsum_mul_left]; unfold Fz; ring

lemma tendsto_Tr (hU : type_of% @Erdos954.erdos_954.variants.upper) (p : Polynomial ℝ) :
    Tendsto (fun r => Tr r (fun x => p.eval x)) (𝓝[<] 1) (𝓝 (√2 * Lp p)) := by
  have : Tendsto (fun r : ℝ => ∑ i ∈ range (p.natDegree + 1), p.coeff i * (√(1 - r) * Fz (r ^ (i + 1))))
      (𝓝[<] 1) (𝓝 (∑ i ∈ range (p.natDegree + 1), p.coeff i * (√2 / √((i + 1 : ℕ) : ℝ)))) :=
    tendsto_finsetSum _ fun i _ => (tendsto_Fm hU (i + 1) (by omega)).const_mul _
  have e : (∑ i ∈ range (p.natDegree + 1), p.coeff i * (√2 / √((i + 1 : ℕ) : ℝ))) = √2 * Lp p := by
    unfold Lp; rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring
  rw [e] at this
  refine this.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact (Tr_poly hr.1.le hr.2 p).symm

lemma abs_Tr_le {r η : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ η) :
    |Tr r f| ≤ η * (√(1 - r) * Fz r) := by
  unfold Tr
  have hη : 0 ≤ η := le_trans (abs_nonneg _) (hf 0 (by simp))
  have hg : HasSum (fun n : ℕ => η * (fA n * r ^ n)) (η * Fz r) :=
    (summable_fz h0 h1).hasSum.mul_left η
  have := tsum_of_norm_bounded hg (f := fun n : ℕ => fA n * r ^ n * f (r ^ n)) fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (fA_nonneg n) (pow_nonneg h0 n))]
    have := hf (r ^ n) ⟨pow_nonneg h0 n, pow_le_one₀ h0 h1.le⟩
    nlinarith [mul_nonneg (fA_nonneg n) (pow_nonneg h0 n)]
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [Real.norm_eq_abs] at this
  calc √(1 - r) * |∑' n : ℕ, fA n * r ^ n * f (r ^ n)| ≤ √(1 - r) * (η * Fz r) :=
        mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
    _ = _ := by ring


/-- Weight: `λ(t) = t^(-1/2)`. -/
noncomputable def Lam (f : ℝ → ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ (-(1 / 2 : ℝ)) * (Real.exp (-t) * f (Real.exp (-t)))

lemma term_integrable {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun t : ℝ => t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(m * t))) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (1 / 2 : ℝ) - 1) (p := 1) (b := m)
    (by norm_num) one_pos hm
  refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
  simp only [Real.rpow_one]; ring_nf

lemma term_integral {m : ℝ} (hm : 0 < m) :
    ∫ t in Ioi (0 : ℝ), t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(m * t)) = √Real.pi / √m := by
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hm, Real.Gamma_one_half_eq,
    Real.sqrt_eq_rpow, one_div, Real.inv_rpow hm.le, ← Real.sqrt_eq_rpow]
  field_simp

lemma poly_integrand (p : Polynomial ℝ) (t : ℝ) :
    t ^ (-(1 / 2 : ℝ)) * (Real.exp (-t) * p.eval (Real.exp (-t))) =
      ∑ i ∈ range (p.natDegree + 1),
        p.coeff i * (t ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(((i : ℝ) + 1) * t))) := by
  rw [Polynomial.eval_eq_sum_range, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have : Real.exp (-(((i : ℝ) + 1) * t)) = Real.exp (-t) * Real.exp (-t) ^ i := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [this, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]; ring

lemma poly_integrable (p : Polynomial ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (Real.exp (-t) * p.eval (Real.exp (-t)))) (Ioi 0) := by
  simp_rw [poly_integrand]
  exact integrable_finsetSum _ fun i _ => (term_integrable (by positivity)).const_mul _

lemma Lam_poly (p : Polynomial ℝ) : Lam (fun x => p.eval x) = √Real.pi * Lp p := by
  unfold Lam Lp
  simp_rw [poly_integrand]
  rw [integral_finsetSum _ fun i _ => (term_integrable (by positivity)).const_mul _, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, term_integral (by positivity)]; ring


/-- Tent function supported on `[α, β]`. -/
noncomputable def gb (α β x : ℝ) : ℝ := max 0 (min (x - α) (β - x))

lemma gb_nonneg (α β x : ℝ) : 0 ≤ gb α β x := le_max_left _ _

lemma gb_le_one {α β : ℝ} (hα : 0 ≤ α) (hβ : β ≤ 1) (x : ℝ) : gb α β x ≤ 1 := by
  refine max_le (by norm_num) ?_
  have := min_le_left (x - α) (β - x)
  have := min_le_right (x - α) (β - x)
  linarith

lemma gb_cont (α β : ℝ) : Continuous (gb α β) := by unfold gb; fun_prop

lemma weight_pos {t : ℝ} (ht : 0 < t) : 0 < t ^ (-(1 / 2 : ℝ)) * Real.exp (-t) :=
  mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)

lemma integrable_cont {f : ℝ → ℝ} (hc : Continuous f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * (Real.exp (-t) * f (Real.exp (-t)))) (Ioi 0) := by
  refine (poly_integrable (Polynomial.C 1)).mono' ?_ ?_
  · have h1 : ContinuousOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) (Ioi 0) :=
      continuousOn_id.rpow_const fun t ht => Or.inl (ne_of_gt ht)
    exact (h1.mul ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (hc.comp (Real.continuous_exp.comp continuous_neg)).continuousOn)).aestronglyMeasurable
      measurableSet_Ioi
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have hw := weight_pos ht
    obtain ⟨h0, h1⟩ := hb (Real.exp (-t))
    simp only [Polynomial.eval_C, mul_one, Real.norm_eq_abs]
    rw [← mul_assoc, abs_of_nonneg (mul_nonneg hw.le h0)]
    exact mul_le_of_le_one_right hw.le h1

lemma Lam_le {g : ℝ → ℝ} (hc : Continuous g) (hb : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (p : Polynomial ℝ)
    (hp : ∀ x ∈ Icc (0 : ℝ) 1, g x ≤ p.eval x) : Lam g ≤ Lam (fun x => p.eval x) := by
  unfold Lam
  refine setIntegral_mono_on (integrable_cont hc hb) (poly_integrable p) measurableSet_Ioi
    fun t ht => ?_
  have hw := weight_pos ht
  have ht' : (0 : ℝ) < t := ht
  have := hp (Real.exp (-t)) ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left this hw.le

lemma Lam_gb_pos {δ : ℝ} (hδ : 0 < δ) :
    0 < Lam (gb (Real.exp (-(1 + δ))) (Real.exp (-1))) := by
  have hb : ∀ x, 0 ≤ gb (Real.exp (-(1 + δ))) (Real.exp (-1)) x ∧
      gb (Real.exp (-(1 + δ))) (Real.exp (-1)) x ≤ 1 := fun x =>
    ⟨gb_nonneg _ _ _, gb_le_one (Real.exp_pos _).le (by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)) x⟩
  have hi := integrable_cont (gb_cont (Real.exp (-(1 + δ))) (Real.exp (-1))) hb
  unfold Lam
  rw [integral_pos_iff_support_of_nonneg_ae _ hi]
  · refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo 1 (1 + δ)) ?_)
    · have hsub : Ioo (1 : ℝ) (1 + δ) ∩ Ioi 0 = Ioo 1 (1 + δ) :=
        inter_eq_left.mpr (fun t ht => show (0 : ℝ) < t from lt_trans one_pos ht.1)
      rw [Measure.restrict_apply' measurableSet_Ioi, hsub]
      simpa using hδ
    · intro t ht
      have hw := weight_pos (lt_trans one_pos ht.1)
      simp only [Function.mem_support, ne_eq]
      rw [← mul_assoc]
      refine mul_ne_zero hw.ne' ?_
      unfold gb
      have h1 : Real.exp (-(1 + δ)) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith [ht.2])
      have h2 : Real.exp (-t) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith [ht.1])
      refine (lt_max_of_lt_right (lt_min (by linarith) (by linarith))).ne'
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    have hw := weight_pos ht
    show (0 : ℝ) ≤ t ^ (-(1 / 2 : ℝ)) * (Real.exp (-t) * gb _ _ (Real.exp (-t)))
    rw [← mul_assoc]
    exact mul_nonneg hw.le (gb_nonneg _ _ _)


/-- Terms `a ∈ A` never land in the tent when no term lies in `(y, (1+δ)y)`. -/
lemma gap_zero {δ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hgap : (1 + δ) * (rosen k : ℝ) ≤ rosen (k + 1)) (n : ℕ) :
    fA n * Real.exp (-1 / (rosen k : ℝ)) ^ n *
      gb (Real.exp (-(1 + δ))) (Real.exp (-1)) (Real.exp (-1 / (rosen k : ℝ)) ^ n) = 0 := by
  have hy : (0 : ℝ) < rosen k := by exact_mod_cast rosen_pos_iff.mpr hk
  by_cases hn : n ∈ A
  · obtain ⟨j, rfl⟩ := hn
    have hx : Real.exp (-1 / (rosen k : ℝ)) ^ (rosen j) = Real.exp (-((rosen j : ℝ) / rosen k)) := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp
    rw [hx]
    unfold gb
    have : max 0 (min (Real.exp (-((rosen j : ℝ) / rosen k)) - Real.exp (-(1 + δ)))
        (Real.exp (-1) - Real.exp (-((rosen j : ℝ) / rosen k)))) = 0 := by
      refine max_eq_left (min_le_iff.mpr ?_)
      rcases le_or_gt j k with h | h
      · right
        have : (rosen j : ℝ) ≤ rosen k := by exact_mod_cast rosen_strictMono.monotone h
        have h2 : (rosen j : ℝ) / rosen k ≤ 1 := (div_le_one hy).mpr this
        have := Real.exp_le_exp.mpr (show -1 ≤ -((rosen j : ℝ) / rosen k) by linarith)
        linarith
      · left
        have h1 : rosen (k + 1) ≤ rosen j := rosen_strictMono.monotone h
        have h1' : (1 + δ) * (rosen k : ℝ) ≤ rosen j := hgap.trans (by exact_mod_cast h1)
        have h2 : 1 + δ ≤ (rosen j : ℝ) / rosen k := by rw [le_div_iff₀ hy]; exact h1'
        have := Real.exp_le_exp.mpr (show -((rosen j : ℝ) / rosen k) ≤ -(1 + δ) by linarith)
        linarith
    rw [this, mul_zero]
  · simp [fA, hn]

lemma not_gap (hU : type_of% @Erdos954.erdos_954.variants.upper) {δ : ℝ} (hδ : 0 < δ) :
    ¬ ∃ᶠ k : ℕ in atTop, (1 + δ) * (rosen k : ℝ) ≤ rosen (k + 1) := by
  intro hfreq
  set α := Real.exp (-(1 + δ))
  set β := Real.exp (-1)
  have hb : ∀ x, 0 ≤ gb α β x ∧ gb α β x ≤ 1 := fun x =>
    ⟨gb_nonneg _ _ _, gb_le_one (Real.exp_pos _).le (by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)) x⟩
  set c := Lam (gb α β) with hc
  have hcpos : 0 < c := Lam_gb_pos hδ
  have hπ : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  set η := c / (4 * √Real.pi) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun x => gb α β x + η)
    ((gb_cont α β).add continuous_const).continuousOn η hηpos
  have hp1 : ∀ x ∈ Icc (0 : ℝ) 1, gb α β x ≤ p.eval x := fun x hx => by
    have := abs_lt.mp (hp x hx); linarith [this.1]
  have hp2 : ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x - gb α β x| ≤ 2 * η := fun x hx => by
    have := abs_lt.mp (hp x hx); rw [abs_le]; constructor <;> linarith [this.1, this.2]
  have hLam : c ≤ √Real.pi * Lp p := by
    rw [← Lam_poly]; exact Lam_le (gb_cont α β) hb p hp1
  -- the sequence of scales
  let r : ℕ → ℝ := fun k => Real.exp (-1 / (rosen k : ℝ))
  have hrt : Tendsto r atTop (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h : Tendsto (fun k : ℕ => -1 / (rosen k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp rosen_strictMono.tendsto_atTop)
      have := (Real.continuous_exp.tendsto 0).comp h
      rw [Real.exp_zero] at this
      exact this
    · filter_upwards [eventually_ge_atTop 1] with k hk
      have : (0 : ℝ) < rosen k := by exact_mod_cast rosen_pos_iff.mpr hk
      show Real.exp (-1 / (rosen k : ℝ)) < 1
      rw [Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) this
  have hne : NeBot (atTop ⊓ 𝓟 {k : ℕ | (1 + δ) * (rosen k : ℝ) ≤ rosen (k + 1)}) :=
    Filter.frequently_iff_neBot.mp hfreq
  have hrt' : Tendsto r (atTop ⊓ 𝓟 {k : ℕ | (1 + δ) * (rosen k : ℝ) ≤ rosen (k + 1)}) (𝓝[<] 1) :=
    hrt.mono_left inf_le_left
  have hA := (tendsto_Tr hU p).comp hrt'
  have hB := ((tendsto_Fm hU 1 le_rfl).comp hrt').const_mul (2 * η)
  simp only [pow_one, Nat.cast_one, Real.sqrt_one, div_one] at hB
  have hbound : ∀ᶠ k in atTop ⊓ 𝓟 {k : ℕ | (1 + δ) * (rosen k : ℝ) ≤ rosen (k + 1)},
      |(Tr (r k) (fun x => p.eval x))| ≤ 2 * η * (√(1 - r k) * Fz (r k)) := by
    have h1 : ∀ᶠ k in atTop ⊓ 𝓟 {k : ℕ | (1 + δ) * (rosen k : ℝ) ≤ rosen (k + 1)}, 1 ≤ k :=
      (eventually_ge_atTop 1).filter_mono inf_le_left
    have h2 : ∀ᶠ k in atTop ⊓ 𝓟 {k : ℕ | (1 + δ) * (rosen k : ℝ) ≤ rosen (k + 1)},
        (1 + δ) * (rosen k : ℝ) ≤ rosen (k + 1) :=
      (Filter.eventually_principal.mpr fun k hk => hk).filter_mono inf_le_right
    have h3 : ∀ᶠ k in atTop ⊓ 𝓟 {k : ℕ | (1 + δ) * (rosen k : ℝ) ≤ rosen (k + 1)}, r k < 1 :=
      (hrt'.eventually (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).mono fun k hk => hk.2
    filter_upwards [h1, h2, h3] with k hk1 hk2 hk3
    have hr0 : 0 ≤ r k := (Real.exp_pos _).le
    have heq : Tr (r k) (fun x => p.eval x) = Tr (r k) (fun x => p.eval x - gb α β x) := by
      unfold Tr
      congr 1
      refine tsum_congr fun n => ?_
      have := gap_zero hk1 hk2 n
      have h0 : fA n * r k ^ n * gb α β (r k ^ n) = 0 := this
      rw [mul_sub, h0, sub_zero]
    rw [heq]
    exact abs_Tr_le hr0 hk3 fun x hx => hp2 x hx
  have hlim := le_of_tendsto_of_tendsto hA.abs hB hbound
  have hlp : Lp p ≤ 2 * η := by
    have h2 : (0 : ℝ) < √2 := by positivity
    have := (le_abs_self _).trans hlim
    nlinarith
  have : c ≤ c / 2 := by
    calc c ≤ √Real.pi * Lp p := hLam
      _ ≤ √Real.pi * (2 * η) := mul_le_mul_of_nonneg_left hlp hπ.le
      _ = c / 2 := by rw [hη]; field_simp; ring
  linarith


/-- Ratios of consecutive terms tending to `1` give the upper bound. -/
lemma upper_of_ratios
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, (rosen (k + 1) : ℝ) < (1 + δ) * rosen k) :
    type_of% @Erdos954.erdos_954.variants.upper := by
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (h ε hε)
  filter_upwards [eventually_ge_atTop (rosen (K + 1))] with x hx
  obtain ⟨j, hj, hj1, hj2⟩ := exists_index x K hx
  have h1 : solutionCount x < rosen (j + 2) := solutionCount_lt x j hj2
  have h2 := hK (j + 1) (by omega)
  have h3 : (solutionCount x : ℝ) < rosen (j + 2) := by exact_mod_cast h1
  have h4 : (rosen (j + 1) : ℝ) ≤ x := by exact_mod_cast hj1
  calc (solutionCount x : ℝ) ≤ rosen (j + 2) := h3.le
    _ ≤ (1 + ε) * rosen (j + 1) := h2.le
    _ ≤ (1 + ε) * x := mul_le_mul_of_nonneg_left h4 (by linarith)

/-- `upper` fails exactly when consecutive terms keep a fixed ratio `1 + δ` infinitely often. -/
theorem not_upper_iff : ¬ (type_of% @Erdos954.erdos_954.variants.upper) ↔
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ k : ℕ in Filter.atTop, (1 + δ) * (rosen k : ℝ) ≤ rosen (k + 1) := by
  constructor
  · intro hn
    by_contra hne
    push Not at hne
    exact hn (upper_of_ratios hne)
  · rintro ⟨δ, hδ, hf⟩ hU
    exact not_gap hU hδ hf

#print axioms not_upper_iff

end Rosen954
