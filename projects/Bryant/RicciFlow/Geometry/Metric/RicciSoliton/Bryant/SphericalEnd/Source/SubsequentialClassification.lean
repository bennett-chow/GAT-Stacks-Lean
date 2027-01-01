/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.AncientBlowdownCompactness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.CountableModelRigidity

/-! # From classification of actual concentrated tangents to uniqueness of the blowdown -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
universe u v
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
  (t : Iio (0 : ℝ)) (p : X)

omit [MeasurableSpace X] [BorelSpace X] in
/-- For a concentrated ancient source the classification need only be proved
on genuine concentrated tangent flows at the pole that satisfy the terminal
variance bound. Existence along each scale sequence is unconditional. -/
theorem cofinal_tangent_subsequences_of_classification {H : ℝ≥0} (hh : F.IsHConcentrated H)
    {P : MetricFlowPair.{u} (Iic (0 : ℝ)) → Prop}
    (hc : ∀ Q, F.IsTangentFlowAtInfinity t (e t p) Q → Q.flow.IsHConcentrated H →
      (∀ v, Q.conjugate.variance v ≤ ENNReal.ofReal ((H : ℝ) * -(v : ℝ))) → P Q) :
    HasCofinalTangentSubsequences e t p P := by
  intro s hs
  let l := fun i => reciprocalBlowdownScale (s i)
  have hI : Iic (t : ℝ) ⊆ Iio (0 : ℝ) := fun _ h => mem_Iio.mpr ((mem_Iic.mp h).trans_lt t.2)
  obtain ⟨σ,hσ,Q,hQ,hv,ha⟩ := exists_concentrated_tangent_subsequence F t hI hh (e t p) l
  let : ∀ i, NeZero ((l ∘ σ) i) := fun i => inferInstanceAs (NeZero (reciprocalBlowdownScale _))
  have hl : Tendsto (fun i => (l (σ i) : ℝ)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hs.comp hσ.tendsto_atTop)
  exact ⟨σ,hσ,Q,hc Q (ha.isTangentFlowAtInfinity hl) hQ hv,ha⟩

variable {ι : Type*} (A : ι → MeasuredHalfPlaneModel.{v})

/-- The reduction to the countable list of model measures now uses finite-window
compactness and kernel gluing in the source, with no tangent-existence input. -/
theorem round_representative_of_tangent_classification [Countable ι] [Nonempty ι]
    (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
    (hμ : Continuous (backwardProbabilityIn e t p)) {H : ℝ≥0} (hh : F.IsHConcentrated H)
    (hc : ∀ Q, F.IsTangentFlowAtInfinity t (e t p) Q → Q.flow.IsHConcentrated H →
      (∀ v, Q.conjugate.variance v ≤ ENNReal.ofReal ((H : ℝ) * -(v : ℝ))) →
        HasTriangleSlabModel A Q)
    {Q₀ Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hr : HasRoundThreeCylinderSlices Q₀)
    (h₀ : F.IsTangentFlowAtInfinity t (e t p) Q₀) (h : F.IsTangentFlowAtInfinity t (e t p) Q) :
    ∃ V : MetricFlowPair.{u} (Iic (0 : ℝ)), IsRoundShrinkingCylinder V ∧
      Nonempty (Q.AEIsometry V) :=
  round_representative_of_countable_models A e hd t p hμ
    (cofinal_tangent_subsequences_of_classification e t p hh hc) hr h₀ h

end BryantBlueprint.SphericalEnd
