import Rosen954.Cluster

open Finset Real
open scoped Classical

namespace Rosen954
open Cluster

lemma one_sub_exp_neg_le {t : ℝ} : 1 - Real.exp (-t) ≤ t := by
  have := Real.add_one_le_exp (-t); linarith

lemma le_one_sub_exp_neg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : t / 2 ≤ 1 - Real.exp (-t) := by
  have h := Real.add_one_le_exp t
  rw [Real.exp_neg]
  have : (Real.exp t)⁻¹ ≤ (1 + t)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  have h2 : (1 + t)⁻¹ ≤ 1 - t / 2 := by
    rw [inv_le_iff_one_le_mul₀' (by linarith)]; nlinarith
  linarith

lemma exp_le_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp x ≤ 2 := by
  have h := Real.add_one_le_exp (-x)
  have hp := Real.exp_pos (-x)
  have e : Real.exp x = (Real.exp (-x))⁻¹ := by rw [Real.exp_neg, inv_inv]
  rw [e, inv_le_comm₀ hp (by norm_num)]; linarith

lemma rpow_le_aux {s x y : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    y ^ s ≤ x ^ s * (1 + y / x) := by
  have hxs : 0 < x ^ s := Real.rpow_pos_of_pos hx s
  rcases le_total y x with h | h
  · have := Real.rpow_le_rpow hy.le h hs0
    have : 0 ≤ x ^ s * (y / x) := by positivity
    nlinarith
  · have h1 : y ^ (s - 1) ≤ x ^ (s - 1) := Real.rpow_le_rpow_of_nonpos hx h (by linarith)
    rw [Real.rpow_sub_one hy.ne', Real.rpow_sub_one hx.ne'] at h1
    have h2 : y ^ s ≤ y * (x ^ s / x) := by
      have := mul_le_mul_of_nonneg_left h1 hy.le
      rwa [mul_div_cancel₀ _ hy.ne'] at this
    have : y * (x ^ s / x) = x ^ s * (y / x) := by ring
    nlinarith

lemma sum_bound {C δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ ((1 / 2 + δ) / 2)) (X : ℕ) (hX : 2 ≤ X)
    {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (hq : 1 / (X : ℝ) ≤ 1 - ρ ^ 2) :
    ∑' u, E u ^ 2 * ρ ^ (2 * u) ≤ 2 * C ^ 2 * (X : ℝ) ^ ((1 / 2 + δ) + 1) := by
  set s : ℝ := 1 / 2 + δ with hs
  set x : ℝ := (X : ℝ) with hxdef
  have hx2 : 2 ≤ x := by rw [hxdef]; exact_mod_cast hX
  have hx : 0 < x := by linarith
  set q : ℝ := ρ ^ 2 with hqdef
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := by rw [hqdef]; nlinarith
  have hqn : ∀ u : ℕ, ρ ^ (2 * u) = q ^ u := fun u => pow_mul ρ 2 u
  set a : ℝ := 1 - q with ha
  have hapos : 0 < a := by linarith
  have hax : 1 / x ≤ a := hq
  have hxa : 1 / a ≤ x := by
    rw [div_le_iff₀ hapos]; rw [div_le_iff₀ hx] at hax; linarith
  have pt : ∀ u : ℕ, E u ^ 2 * ρ ^ (2 * u) ≤
      C ^ 2 * x ^ s * (q ^ u + (1 / x) * ((u : ℝ) * q ^ u + q ^ u)) := by
    intro u
    have hy : 0 < (1 : ℝ) + u := by positivity
    have h1 : E u ^ 2 ≤ C ^ 2 * ((1 : ℝ) + u) ^ s := by
      have h := pow_le_pow_left₀ (E_nonneg u) (hE u) 2
      have e : (C * ((1 : ℝ) + u) ^ (s / 2)) ^ 2 = C ^ 2 * ((1 : ℝ) + u) ^ s := by
        rw [mul_pow, ← Real.rpow_natCast ((1 + (u : ℝ)) ^ (s / 2)) 2, ← Real.rpow_mul hy.le]; norm_num
      linarith
    have h2 := rpow_le_aux (s := s) (by rw [hs]; linarith) (by rw [hs]; linarith) hx hy
    have h3 : E u ^ 2 ≤ C ^ 2 * (x ^ s * (1 + (1 + u) / x)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    rw [hqn]
    have hqu : 0 < q ^ u := by positivity
    calc E u ^ 2 * q ^ u ≤ C ^ 2 * (x ^ s * (1 + (1 + u) / x)) * q ^ u :=
          mul_le_mul_of_nonneg_right h3 hqu.le
      _ = _ := by field_simp; ring
  have hsum : HasSum (fun u : ℕ => C ^ 2 * x ^ s * (q ^ u + (1 / x) * ((u : ℝ) * q ^ u + q ^ u)))
      (C ^ 2 * x ^ s * (a⁻¹ + (1 / x) * (q / a ^ 2 + a⁻¹))) := by
    have g1 := hasSum_geometric_of_lt_one hq0.le hq1
    have g2 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := q)
      (by rw [Real.norm_eq_abs, abs_of_pos hq0]; exact hq1)
    exact (g1.add ((g2.add g1).mul_left (1 / x))).mul_left _
  have hle := hasSum_le pt (summable_Esq h0 h1).hasSum hsum
  have hxs : 0 < x ^ s := Real.rpow_pos_of_pos hx s
  have hval : a⁻¹ + (1 / x) * (q / a ^ 2 + a⁻¹) ≤ 2 * x := by
    have e : a⁻¹ + (1 / x) * (q / a ^ 2 + a⁻¹) = a⁻¹ + (1 / x) * (1 / a ^ 2) := by
      have : q = 1 - a := by rw [ha]; ring
      field_simp; rw [this]; ring
    rw [e]
    have h1 : a⁻¹ ≤ x := by rwa [← one_div]
    have h2 : 1 / a ^ 2 ≤ x ^ 2 := by
      rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) hxa 2
    have h3 : (1 / x) * (1 / a ^ 2) ≤ (1 / x) * x ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have h4 : (1 / x) * x ^ 2 = x := by field_simp
    linarith
  have : C ^ 2 * x ^ s * (a⁻¹ + (1 / x) * (q / a ^ 2 + a⁻¹)) ≤ C ^ 2 * x ^ s * (2 * x) :=
    mul_le_mul_of_nonneg_left hval (by positivity)
  have e2 : x ^ (s + 1) = x ^ s * x := Real.rpow_add_one hx.ne' s
  rw [e2]
  linarith

lemma rho_pow (X n : ℕ) : Real.exp (-1 / (X : ℝ)) ^ n = Real.exp (-((n : ℝ) / X)) := by
  rw [← Real.exp_nat_mul]; congr 1; ring

lemma w_ge {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {k W : ℕ} (hk : k ≤ W) :
    (k : ℝ) * ρ ^ (2 * W) ≤ w ρ k := by
  unfold w
  have := Finset.card_nsmul_le_sum (range k) (fun j => ρ ^ (2 * j)) (ρ ^ (2 * W))
    (fun j hj => pow_le_pow_of_le_one h0.le h1.le (by have := mem_range.mp hj; omega))
  simpa using this

lemma w_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (k : ℕ) : w ρ k ≤ k := by
  unfold w
  have := Finset.sum_le_card_nsmul (range k) (fun j => ρ ^ (2 * j)) 1
    (fun j _ => pow_le_one₀ h0.le h1.le)
  simpa using this

lemma w_nonneg {ρ : ℝ} (h0 : 0 < ρ) (k : ℕ) : 0 ≤ w ρ k :=
  sum_nonneg fun j _ => by positivity

lemma lhs_lower (X W : ℕ) (hX : 1 ≤ X) (hW1 : 2 * √(X : ℝ) ≤ W) (hW2 : (W : ℝ) ≤ X) :
    Real.exp (-4) * √(X : ℝ) *
      (((S X ×ˢ S X).filter fun p => p.1 < p.2 ∧ ((p.2 - p.1 : ℕ) : ℝ) ≤ √(X : ℝ)).card : ℝ) ≤
    ∑ p ∈ (S X ×ˢ S X).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < W),
        Real.exp (-1 / (X : ℝ)) ^ (2 * p.2) * w (Real.exp (-1 / (X : ℝ))) (W - (p.2 - p.1)) := by
  set ρ := Real.exp (-1 / (X : ℝ)) with hρ
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have hr : 0 < √(X : ℝ) := Real.sqrt_pos.mpr hx
  have h0 : 0 < ρ := Real.exp_pos _
  have h1 : ρ < 1 := by
    rw [hρ, Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) hx
  set T := (S X ×ˢ S X).filter fun p => p.1 < p.2 ∧ ((p.2 - p.1 : ℕ) : ℝ) ≤ √(X : ℝ) with hT
  have hsub : T ⊆ (S X ×ˢ S X).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < W) := by
    intro p hp
    simp only [hT, mem_filter] at hp ⊢
    refine ⟨hp.1, hp.2.1, ?_⟩
    have : ((p.2 - p.1 : ℕ) : ℝ) < W := by linarith [hp.2.2]
    exact_mod_cast this
  have hnn : ∀ p ∈ (S X ×ˢ S X).filter (fun p => p.1 < p.2 ∧ p.2 - p.1 < W),
      0 ≤ ρ ^ (2 * p.2) * w ρ (W - (p.2 - p.1)) := fun p _ => by
    have := w_nonneg h0 (W - (p.2 - p.1)); positivity
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => hnn p hp))
  have hc := Finset.card_nsmul_le_sum T
    (fun p => ρ ^ (2 * p.2) * w ρ (W - (p.2 - p.1))) (Real.exp (-2) * (√(X : ℝ) * Real.exp (-2)))
    (by
      intro p hp
      simp only [hT, mem_filter, mem_product, mem_S] at hp
      obtain ⟨⟨⟨hp1, _⟩, hp2, _⟩, hlt, hd⟩ := hp
      have hdW : p.2 - p.1 ≤ W := by
        have : ((p.2 - p.1 : ℕ) : ℝ) ≤ W := by linarith
        exact_mod_cast this
      have hcast : ((W - (p.2 - p.1) : ℕ) : ℝ) = W - ((p.2 - p.1 : ℕ) : ℝ) := Nat.cast_sub hdW
      have hp2x : (p.2 : ℝ) ≤ X := by exact_mod_cast hp2
      have e1 : Real.exp (-2) ≤ ρ ^ (2 * p.2) := by
        rw [hρ, rho_pow, Real.exp_le_exp]
        have : (2 * (p.2 : ℝ)) / X ≤ 2 := by rw [div_le_iff₀ hx]; push_cast; nlinarith
        push_cast at this ⊢; linarith
      have e2 : √(X : ℝ) * Real.exp (-2) ≤ w ρ (W - (p.2 - p.1)) := by
        have hk := w_ge h0 h1 (k := W - (p.2 - p.1)) (W := W) (Nat.sub_le _ _)
        have e3 : Real.exp (-2) ≤ ρ ^ (2 * W) := by
          rw [hρ, rho_pow, Real.exp_le_exp]
          have : (2 * (W : ℝ)) / X ≤ 2 := by rw [div_le_iff₀ hx]; nlinarith
          push_cast at this ⊢; linarith
        have e4 : √(X : ℝ) ≤ ((W - (p.2 - p.1) : ℕ) : ℝ) := by rw [hcast]; linarith
        calc √(X : ℝ) * Real.exp (-2) ≤ ((W - (p.2 - p.1) : ℕ) : ℝ) * ρ ^ (2 * W) :=
              mul_le_mul e4 e3 (by positivity) (by positivity)
          _ ≤ _ := hk
      exact mul_le_mul e1 e2 (by positivity) (by positivity))
  rw [nsmul_eq_mul] at hc
  have : Real.exp (-4) * √(X : ℝ) = Real.exp (-2) * (√(X : ℝ) * Real.exp (-2)) := by
    rw [show (-4 : ℝ) = -2 + -2 by norm_num, Real.exp_add]; ring
  rw [this]; linarith

lemma sqrt_term {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) {x W : ℝ} (hx : 1 ≤ x) (hW0 : 0 ≤ W)
    (hW : W ≤ 4 * √x) :
    √(2 * W) * √(2 * C ^ 2 * x ^ ((1 / 2 + δ) + 1)) ≤ 4 * C * x ^ (1 + δ / 2) := by
  have hx0 : 0 < x := by linarith
  rw [← Real.sqrt_mul (by positivity)]
  have e0 : (x ^ (1 + δ / 2)) ^ 2 = x ^ (2 + δ) := by
    rw [← Real.rpow_natCast (x ^ (1 + δ / 2)) 2, ← Real.rpow_mul hx0.le]
    congr 1; push_cast; ring
  have e1 : (4 * C * x ^ (1 + δ / 2)) ^ 2 = 16 * C ^ 2 * x ^ (2 + δ) := by
    rw [mul_pow, mul_pow, e0]; ring
  have e2 : √x * x ^ ((1 / 2 + δ) + 1) = x ^ (2 + δ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]; ring_nf
  have : 2 * W * (2 * C ^ 2 * x ^ ((1 / 2 + δ) + 1)) ≤ (4 * C * x ^ (1 + δ / 2)) ^ 2 := by
    rw [e1, ← e2]
    have hp : 0 < x ^ ((1 / 2 + δ) + 1) := Real.rpow_pos_of_pos hx0 _
    nlinarith [mul_nonneg (sq_nonneg C) hp.le, mul_le_mul_of_nonneg_left hW (mul_nonneg (sq_nonneg C) hp.le)]
  calc _ ≤ √((4 * C * x ^ (1 + δ / 2)) ^ 2) := Real.sqrt_le_sqrt this
    _ = _ := Real.sqrt_sq (by positivity)

lemma per_X {C δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ ((1 / 2 + δ) / 2)) (X : ℕ) (hX : 16 ≤ X) :
    Real.exp (-4) * √(X : ℝ) *
      (((S X ×ˢ S X).filter fun p => p.1 < p.2 ∧ ((p.2 - p.1 : ℕ) : ℝ) ≤ √(X : ℝ)).card : ℝ) ≤
    16 * X * (Real.log (2 * √(X : ℝ)) + 3 / 2) + 4 * C * (X : ℝ) ^ (1 + δ / 2) := by
  set x : ℝ := (X : ℝ) with hxdef
  have hx16 : 16 ≤ x := by rw [hxdef]; exact_mod_cast hX
  have hx : 0 < x := by linarith
  set r : ℝ := √x with hrdef
  have hrr : r * r = x := Real.mul_self_sqrt hx.le
  have hr4 : 4 ≤ r := by nlinarith [Real.sqrt_nonneg x]
  set W : ℕ := 2 * ⌈r⌉₊ with hWdef
  have hc1 : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have hc2 : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  have hWc : (W : ℝ) = 2 * ⌈r⌉₊ := by rw [hWdef]; push_cast; ring
  have hW1 : 2 * r ≤ W := by rw [hWc]; linarith
  have hW3 : (W : ℝ) ≤ 4 * r := by rw [hWc]; linarith
  have hW2 : (W : ℝ) ≤ x := by nlinarith
  have hWpos : 1 ≤ W := by
    have : (1 : ℝ) ≤ W := by linarith
    exact_mod_cast this
  have hWr : (0 : ℝ) < W := by linarith
  set ρ := Real.exp (-1 / x) with hρ
  have h0 : 0 < ρ := Real.exp_pos _
  have hxe : -1 / x = -(1 / x) := by ring
  have h1 : ρ < 1 := by
    rw [hρ, Real.exp_lt_one_iff]; exact div_neg_of_neg_of_pos (by norm_num) hx
  have hρ1 : 1 - ρ ≤ 1 / x := by rw [hρ, hxe]; exact one_sub_exp_neg_le
  have hρ2 : 1 / (2 * x) ≤ 1 - ρ := by
    have := le_one_sub_exp_neg (t := 1 / x) (by positivity)
      (by rw [div_le_one hx]; linarith)
    rw [hρ, hxe]; convert this using 1; field_simp
  have hq : 1 / x ≤ 1 - ρ ^ 2 := by
    have e : ρ ^ 2 = Real.exp (-(2 / x)) := by
      rw [hρ, hxdef, rho_pow X 2]; push_cast; rfl
    have := le_one_sub_exp_neg (t := 2 / x) (by positivity)
      (by rw [div_le_one hx]; linarith)
    rw [e]; convert this using 1; field_simp
  have cb := cluster_bound h0 h1 hWpos X
  have low := lhs_lower X W (by omega) hW1 hW2
  -- T1
  have hWa : (W : ℝ) * (1 - ρ) ≤ 2 := by
    have : (W : ℝ) * (1 - ρ) ≤ x * (1 / x) :=
      mul_le_mul hW2 hρ1 (by linarith [hρ2, show 0 < 1 / (2 * x) by positivity]) hx.le
    rw [mul_one_div_cancel hx.ne'] at this; linarith
  have t1 := T1_le h0 h1 hWpos hWa
  have hWρ : r / x ≤ (W : ℝ) * (1 - ρ) := by
    have : 2 * r * (1 / (2 * x)) ≤ (W : ℝ) * (1 - ρ) :=
      mul_le_mul hW1 hρ2 (by positivity) hWr.le
    convert this using 1; field_simp
  have hWρ0 : 0 < (W : ℝ) * (1 - ρ) := lt_of_lt_of_le (by positivity) hWρ
  have hlog : Real.log (2 / ((W : ℝ) * (1 - ρ))) ≤ Real.log (2 * r) := by
    refine Real.log_le_log (by positivity) ?_
    rw [div_le_iff₀ hWρ0]
    have : 2 * r * (r / x) = 2 := by rw [← hrr]; field_simp
    nlinarith
  have hlog0 : 0 ≤ Real.log (2 / ((W : ℝ) * (1 - ρ))) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hWρ0]; linarith
  have hrp : ρ ^ (-(1 / 2 : ℝ)) ≤ 2 := by
    rw [hρ, ← Real.exp_mul]
    apply exp_le_two
    · have : 0 ≤ 1 / x := by positivity
      nlinarith [hxe]
    · rw [hxe]; have : 1 / x ≤ 1 := by rw [div_le_one hx]; linarith
      nlinarith
  have hW16 : (W : ℝ) ^ 2 ≤ 16 * x := by
    have := mul_le_mul hW3 hW3 hWr.le (by linarith)
    calc (W : ℝ) ^ 2 = W * W := sq _
      _ ≤ (4 * r) * (4 * r) := this
      _ = 16 * (r * r) := by ring
      _ = 16 * x := by rw [hrr]
  have hrp0 : 0 ≤ ρ ^ (-(1 / 2 : ℝ)) := by positivity
  have hT1 : T1 ρ W ≤ 32 * x * (Real.log (2 * r) + 3 / 2) := by
    refine t1.trans ?_
    have hA : (W : ℝ) ^ 2 * ρ ^ (-(1 / 2 : ℝ)) ≤ 32 * x := by
      have := mul_le_mul hW16 hrp hrp0 (by positivity)
      linarith
    exact mul_le_mul hA (by linarith) (by linarith) (by positivity)
  -- sum bound
  have hS := sum_bound hC hδ0 hδ1 hE X (by omega) h0 h1 hq
  have hSn : 0 ≤ ∑' u, E u ^ 2 * ρ ^ (2 * u) :=
    tsum_nonneg fun n => by have := E_nonneg n; positivity
  have hwW : w ρ W ≤ W := w_le h0 h1 W
  have hsq : √(2 * w ρ W) * √(∑' u, E u ^ 2 * ρ ^ (2 * u)) ≤
      √(2 * (W : ℝ)) * √(2 * C ^ 2 * x ^ ((1 / 2 + δ) + 1)) :=
    mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt hS) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have hst := sqrt_term (C := C) hC hδ0 (by linarith) hWr.le hW3
  linarith

/-- `E u ≤ C (1+u)^(s/2)` for all `u`, from the `O(x^(1/4+ε))` hypothesis. -/
lemma exists_C {δ : ℝ} (hδ : 0 < δ)
    (H : (fun x : ℕ ↦ (Erdos954.solutionCount x : ℝ) - x) =O[Filter.atTop]
      (fun x : ℕ ↦ (x : ℝ) ^ ((1 : ℝ) / 4 + δ / 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ ((1 / 2 + δ) / 2) := by
  obtain ⟨c, hc⟩ := H.bound
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hc
  have ea : (1 / 2 + δ) / 2 = (1 : ℝ) / 4 + δ / 2 := by ring
  have ha : 0 ≤ (1 : ℝ) / 4 + δ / 2 := by positivity
  refine ⟨|c| + (N0 : ℝ) ^ 2 + 1, by positivity, fun u => ?_⟩
  rw [ea]
  have hp : 1 ≤ ((1 : ℝ) + u) ^ ((1 : ℝ) / 4 + δ / 2) :=
    Real.one_le_rpow (by have : (0 : ℝ) ≤ u := Nat.cast_nonneg u; linarith) ha
  have hp0 : 0 ≤ ((1 : ℝ) + u) ^ ((1 : ℝ) / 4 + δ / 2) := by linarith
  rcases le_or_gt N0 u with hu | hu
  · have h := hN0 u hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg u) _)] at h
    have hE : E u = (Erdos954.solutionCount u : ℝ) - u := by
      unfold E; rw [solutionCount_eq]
    have h1 : E u ≤ |c| * (u : ℝ) ^ ((1 : ℝ) / 4 + δ / 2) :=
      calc E u ≤ |E u| := le_abs_self _
        _ ≤ c * (u : ℝ) ^ ((1 : ℝ) / 4 + δ / 2) := by rw [hE]; exact h
        _ ≤ |c| * (u : ℝ) ^ ((1 : ℝ) / 4 + δ / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) (Real.rpow_nonneg (Nat.cast_nonneg u) _)
    have h2 : (u : ℝ) ^ ((1 : ℝ) / 4 + δ / 2) ≤ ((1 : ℝ) + u) ^ ((1 : ℝ) / 4 + δ / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg u) (by linarith) ha
    have := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
    have : 0 ≤ ((N0 : ℝ) ^ 2 + 1) * ((1 : ℝ) + u) ^ ((1 : ℝ) / 4 + δ / 2) := by positivity
    nlinarith
  · have h1 := E_le u
    have hu' : ((u : ℝ) + 1) ≤ N0 := by exact_mod_cast hu
    have : ((u : ℝ) + 1) ^ 2 ≤ (N0 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hu' 2
    have h3 : (N0 : ℝ) ^ 2 ≤ (N0 : ℝ) ^ 2 * ((1 : ℝ) + u) ^ ((1 : ℝ) / 4 + δ / 2) :=
      le_mul_of_one_le_right (by positivity) hp
    have : 0 ≤ (|c| + 1) * ((1 : ℝ) + u) ^ ((1 : ℝ) / 4 + δ / 2) := by positivity
    nlinarith

lemma tendsto_g {C δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun x : ℝ => 16 * ((Real.log 2 + 3 / 2) * (x ^ δ)⁻¹ +
      (1 / 2) * (Real.log x / x ^ δ)) + 4 * C * (x ^ (δ / 2))⁻¹) Filter.atTop (nhds 0) := by
  have ta : Filter.Tendsto (fun x : ℝ => (x ^ δ)⁻¹) Filter.atTop (nhds 0) :=
    (tendsto_rpow_atTop hδ).inv_tendsto_atTop
  have tb : Filter.Tendsto (fun x : ℝ => (x ^ (δ / 2))⁻¹) Filter.atTop (nhds 0) :=
    (tendsto_rpow_atTop (by positivity)).inv_tendsto_atTop
  have tc : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ δ) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero
  have := (((ta.const_mul (Real.log 2 + 3 / 2)).add (tc.const_mul (1 / 2))).const_mul 16).add
    (tb.const_mul (4 * C))
  simpa using this

/-- Bridge: the bound from `per_X` divided by `X^(1+δ)`. -/
lemma per_X_div {C δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hE : ∀ u, E u ≤ C * ((1 : ℝ) + u) ^ ((1 / 2 + δ) / 2)) (X : ℕ) (hX : 16 ≤ X)
    (hN : (X : ℝ) ^ (1 / 2 + δ) ≤
      (((S X ×ˢ S X).filter fun p => p.1 < p.2 ∧ ((p.2 - p.1 : ℕ) : ℝ) ≤ √(X : ℝ)).card : ℝ)) :
    Real.exp (-4) ≤ 16 * ((Real.log 2 + 3 / 2) * ((X : ℝ) ^ δ)⁻¹ +
      (1 / 2) * (Real.log X / (X : ℝ) ^ δ)) + 4 * C * ((X : ℝ) ^ (δ / 2))⁻¹ := by
  have h := per_X hC hδ0 hδ1 hE X hX
  set x : ℝ := (X : ℝ) with hxdef
  have hx : 0 < x := by rw [hxdef]; have : (16 : ℝ) ≤ X := by exact_mod_cast hX
                        linarith
  have hr : 0 < √x := Real.sqrt_pos.mpr hx
  have h1 :=
    (mul_le_mul_of_nonneg_left hN (by positivity : 0 ≤ Real.exp (-4) * √x)).trans h
  have e1 : √x * x ^ (1 / 2 + δ) = x * x ^ δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx, show (1 / 2 : ℝ) + (1 / 2 + δ) = 1 + δ by ring,
      Real.rpow_add hx, Real.rpow_one]
  have e2 : x ^ (1 + δ / 2) = x * x ^ (δ / 2) := by rw [Real.rpow_add hx, Real.rpow_one]
  have e3 : x ^ δ = x ^ (δ / 2) * x ^ (δ / 2) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have e4 : Real.log (2 * √x) = Real.log 2 + Real.log x / 2 := by
    rw [Real.log_mul (by norm_num) hr.ne', Real.log_sqrt hx.le]
  have hp : 0 < x ^ (δ / 2) := Real.rpow_pos_of_pos hx _
  have hq : 0 < x ^ δ := Real.rpow_pos_of_pos hx _
  rw [mul_assoc, e1, e2, e4] at h1
  have key : 16 * x * (Real.log 2 + Real.log x / 2 + 3 / 2) + 4 * C * (x * x ^ (δ / 2)) =
      (16 * ((Real.log 2 + 3 / 2) * (x ^ δ)⁻¹ + (1 / 2) * (Real.log x / x ^ δ)) +
        4 * C * (x ^ (δ / 2))⁻¹) * (x * x ^ δ) := by
    rw [e3]; field_simp; ring
  rw [key] at h1
  exact le_of_mul_le_mul_right h1 (by positivity)

theorem not_erdos_954_aux (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (h : ∃ᶠ X : ℕ in Filter.atTop, (X : ℝ) ^ (1 / 2 + δ) ≤
      (((S X ×ˢ S X).filter fun p => p.1 < p.2 ∧ ((p.2 - p.1 : ℕ) : ℝ) ≤ Real.sqrt X).card : ℝ)) :
    ¬ (type_of% @Erdos954.erdos_954) := by
  intro H
  obtain ⟨C, hC, hE⟩ := exists_C hδ (H (δ / 2) (by positivity))
  have tg := (tendsto_g (C := C) hδ).comp tendsto_natCast_atTop_atTop
  have ev := tg.eventually_lt_const (Real.exp_pos (-4))
  obtain ⟨X, hX, hX16, hXg⟩ :=
    (h.and_eventually ((Filter.eventually_ge_atTop 16).and ev)).exists
  have := per_X_div hC hδ hδ1 hE X hX16 hX
  simp only [Function.comp] at hXg
  linarith

theorem not_erdos_954_of_pairs (δ : ℝ) (hδ : 0 < δ)
    (h : ∃ᶠ X : ℕ in Filter.atTop, (X : ℝ) ^ (1 / 2 + δ) ≤
      (((S X ×ˢ S X).filter fun p => p.1 < p.2 ∧ ((p.2 - p.1 : ℕ) : ℝ) ≤ Real.sqrt X).card : ℝ)) :
    ¬ (type_of% @Erdos954.erdos_954) := by
  refine not_erdos_954_aux (min δ (1 / 2)) (lt_min hδ (by norm_num)) (min_le_right _ _) ?_
  refine (h.and_eventually (Filter.eventually_ge_atTop 1)).mono fun X ⟨hX, hX1⟩ => ?_
  refine le_trans ?_ hX
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX1)
    (by linarith [min_le_left δ (1 / 2)])

end Rosen954

#print axioms Rosen954.not_erdos_954_of_pairs
