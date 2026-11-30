import Rosen954.Upper
import Rosen954.Refute
open Erdos954
open scoped Classical
/-- The proved bound, on the platform's own `solutionCount`. -/
theorem limsup_bound : ∀ᶠ x : ℕ in Filter.atTop, (solutionCount x : ℝ) ≤ 1.95 * x := by
  filter_upwards [Rosen954.upper] with x hx; rw [Rosen954.solutionCount_eq]; exact hx
/-- The refutation criterion, spelled out with the problem's own `rosen`. -/
theorem criterion (δ : ℝ) (hδ : 0 < δ)
    (h : ∃ᶠ X : ℕ in Filter.atTop, (X : ℝ) ^ (1 / 2 + δ) ≤
      (((Finset.range (X + 1) ×ˢ Finset.range (X + 1)).filter fun p : ℕ × ℕ =>
        p.1 ∈ Set.range rosen ∧ p.2 ∈ Set.range rosen ∧ p.1 < p.2 ∧
          ((p.2 - p.1 : ℕ) : ℝ) ≤ Real.sqrt X).card : ℝ)) :
    ¬ (∀ ε > (0 : ℝ), (fun x : ℕ ↦ (solutionCount x : ℝ) - x) =O[Filter.atTop]
      (fun x : ℕ ↦ (x : ℝ) ^ ((1 : ℝ) / 4 + ε))) := by
  refine Rosen954.not_erdos_954_of_pairs δ hδ (h.mono fun X hX => hX.trans ?_)
  apply le_of_eq; congr 2
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Rosen954.mem_S, Rosen954.A, Nat.lt_succ_iff]
  tauto
#print axioms limsup_bound
#print axioms criterion
