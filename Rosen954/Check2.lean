import Rosen954.GapRefute
import Rosen954.Gaps
open Erdos954
/-- Spelled out with the platform's own definitions. -/
theorem gap_criterion (δ : ℝ) (hδ : 0 < δ)
    (h : ∃ᶠ k : ℕ in Filter.atTop, ((rosen k : ℝ)) ^ (5/8 + δ) ≤ (rosen (k+1) : ℝ) - rosen k) :
    ¬ (∀ ε > (0 : ℝ), (fun x : ℕ ↦ (solutionCount x : ℝ) - x) =O[Filter.atTop]
      (fun x : ℕ ↦ (x : ℝ) ^ ((1 : ℝ) / 4 + ε))) :=
  Rosen954.not_erdos_954_of_gaps δ hδ h
#print axioms gap_criterion
#print axioms Rosen954.not_upper_iff
