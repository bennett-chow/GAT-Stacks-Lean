/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinate contraction of Euclidean Lp seminorms
-/

noncomputable section

open Set Filter MeasureTheory EuclideanSpace
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-- Coordinate evaluation contracts the Lp seminorm, also for nonmeasurable inputs. -/
theorem eLpNorm_eval_euclidean_le {X : Type*} [MeasurableSpace X] {q : ℕ}
    (f : X → EuclideanSpace ℝ (Fin q)) (p : ℝ≥0∞) (μ : Measure X) (a : Fin q) :
    eLpNorm (fun x => f x a) p μ ≤ eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLpNorm_mono ((EuclideanSpace.proj a).continuous.comp_aestronglyMeasurable hf)
      (fun x => PiLp.norm_apply_le (f x) a)
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

end MeasureTheory
end
