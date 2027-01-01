/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularSliceStarMass
import RicciFlow.Bamler.MetricFlow.Support

/-! # Regular mass of every strictly backward kernel at a fixed earlier time -/

noncomputable section
open Set MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow
open scoped ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- A null set for the distinguished earlier probability is null for
every strictly backward row to that same time, from each later pole. -/
theorem closedLine_kernel_absolutelyContinuous_distinguished {I : Set ℝ} (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s < t) (y : F.Slice t) :
    F.kernel s t hst.le y ≪ (μ.probability s : Measure (F.Slice s)) := by
  rw [μ.reproduction s t hst.le]
  exact Measure.absolutelyContinuous_comp_of_forall_dominating_rows
    (μ.probability t : Measure (F.Slice t)) _
    (fun z => F.kernel_absolutelyContinuous s t hst y z)

/-- For every later pole, its transition gives full measure to the regular
locus in the specified earlier slice. The small-ball estimate is required
only for the distinguished earlier probability. -/
theorem ae_regular_backward_transition_of_slice_star_mass
    {I : Set ℝ} (F : MetricFlow.{u} I) (μ : F.ConjugateHeatFlow)
    {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (hcodim : F.starMinkowskiDim {w | ¬F.HasLocalDimension w 4} ≤ 2)
    (s : I) {δ C : ℝ≥0} (hδ : 0 < δ) (hC : 0 < C)
    (hball : ∀ p : F.SpaceTime × ℝ≥0, F.IsStarCoverBall δ p →
      (μ.probability s : Measure (F.Slice s)) {x | (⟨s,x⟩ : F.SpaceTime) ∈ F.starBall p.1 p.2} ≤
        (C : ℝ≥0∞) * (p.2 : ℝ≥0∞) ^ (4 : ℝ))
    (t : I) (hst : s < t) (y : F.Slice t) :
    ∀ᵐ x ∂(F.kernel s t hst.le y), F.HasLocalDimension ⟨s,x⟩ 4 :=
  (closedLine_kernel_absolutelyContinuous_distinguished F μ s t hst y).ae_le
    (ae_regular_of_slice_star_mass hF hcodim s _ hδ hC hball)

end RicciFlow.VolumeDichotomy
