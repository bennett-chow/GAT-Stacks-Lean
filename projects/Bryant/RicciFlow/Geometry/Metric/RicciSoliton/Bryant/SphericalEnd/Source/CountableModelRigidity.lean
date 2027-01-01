/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MetricSeedRigidity

/-! # Uniqueness with countably many other measured shrinking models

The normalized Euclidean model and either orientation of a two-dimensional
spherical quotient times a line can all be included among the half-plane
references. Countability of the possible observation values suffices.
-/
noncomputable section
open Set Filter Real MeasureTheory Bamler Bamler.MetricFlow
open scoped Topology NNReal ENNReal
namespace BryantBlueprint.SphericalEnd
universe u v
variable {ι : Type*} [Nonempty ι] (A : ι → MeasuredHalfPlaneModel.{v})

/-- Alternatives on one normalized time slab. All proper spherical quotients
are allowed, and the remaining alternatives range over the given references. -/
def HasTriangleSlabModel (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) : Prop :=
  IsRoundShrinkingCylinder Q ∨ HasNormalizedProperSpaceFormSlices Q ∨
    ∃ i, HasNormalizedHalfPlaneSlices Q (A i)

private theorem HasTriangleSlabModel.exists_reference
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (h : HasTriangleSlabModel A Q) :
    ∃ i, HasClassifiedTriangleSlab (A i) (A i) Q := by
  rcases h with h | h | ⟨i,h⟩
  · exact ⟨Classical.arbitrary ι,Or.inl h⟩
  · exact ⟨Classical.arbitrary ι,Or.inr (Or.inl h)⟩
  · exact ⟨i,Or.inr (Or.inr (Or.inl h))⟩

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
  (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
  (t : Iio (0 : ℝ)) (p : X) (hμ : Continuous (backwardProbabilityIn e t p))

include hd hμ in
/-- One metric round seed identifies the measured representative of every
tangent at the pole, allowing any countable family of normalized alternatives. -/
theorem round_representative_of_countable_models [Countable ι]
    (hc : HasCofinalTangentSubsequences e t p (HasTriangleSlabModel A))
    {Q₀ Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hr : HasRoundThreeCylinderSlices Q₀)
    (h₀ : F.IsTangentFlowAtInfinity t (e t p) Q₀) (h : F.IsTangentFlowAtInfinity t (e t p) Q) :
    ∃ V : MetricFlowPair.{u} (Iic (0 : ℝ)), IsRoundShrinkingCylinder V ∧
      Nonempty (Q.AEIsometry V) := by
  have hI : Iic (t : ℝ) ⊆ Iio (0 : ℝ) := fun _ ha => mem_Iio.mpr ((mem_Iic.mp ha).trans_lt t.2)
  obtain ⟨s₀,hs₀,hseed⟩ := exists_reciprocalScale_of_tangentAtInfinity h₀
  obtain ⟨φ,hφ,U,hU,hUlim⟩ := hc s₀ hs₀
  let l₀ := fun n => reciprocalBlowdownScale (s₀ (φ n))
  let : ∀ n, NeZero (l₀ n) := fun n => inferInstanceAs (NeZero (reciprocalBlowdownScale (s₀ (φ n))))
  have hseed' : F.IsTangentFlowAlong t (e t p) Q₀ l₀ := hseed.comp_strictMono hφ
  obtain ⟨η⟩ := hseed'.nonempty_aeIsometry_same_scales hUlim hI
  obtain ⟨i,hi⟩ := hU.exists_reference A
  have hround := hi.isRound_of_metric_seed hr η
  obtain ⟨s,hs,hraw⟩ := exists_reciprocalScale_of_tangentAtInfinity h
  obtain ⟨τ,hτ,V,hV,hVlim⟩ := hc s hs
  obtain ⟨j,hj⟩ := hV.exists_reference A
  have hsame (D : ℝ≥0) (hD : π ≤ D) : windowSlabProbe V D = windowSlabProbe U D := by
    let obs := fun i => tripleDistanceProbe (triangleWindowTest D) 1 (A i).probability
    let values : Set ℝ := insert (windowSlabProbe U D) (insert 0 (range obs))
    have hv : values.Countable := ((countable_range obs).insert 0).insert _
    have hval (Z : MetricFlowPair.{u} (Iic (0 : ℝ))) (hZ : HasTriangleSlabModel A Z) :
        IntegrableOn (sliceTripleDistanceProbe Z (triangleWindowTest D) (roundSlabMultiplier (-1)))
          triangleSlab ∧ windowSlabProbe Z D ∈ values := by
      obtain ⟨k,hk⟩ := hZ.exists_reference A
      obtain ⟨hi,hv⟩ := hk.window_values hround D hD
      refine ⟨hi,?_⟩
      rcases hv with hv | hv | hv | hv
      · exact Or.inl hv
      · exact Or.inr (Or.inl hv)
      · exact Or.inr (Or.inr ⟨k,hv.symm⟩)
      · exact Or.inr (Or.inr ⟨k,hv.symm⟩)
    have hlim := window_tendsto_of_countable_model_values e hd t p hμ hc hround
      (hs₀.comp hφ.tendsto_atTop) hUlim D values hv hval _ (hs.comp hτ.tendsto_atTop)
    exact tendsto_nhds_unique
      (tendsto_windowSlabProbe_of_tangent e hd t p hμ hVlim D (hval V hV).1) hlim
  let l := fun n => reciprocalBlowdownScale (s (τ n))
  let : ∀ n, NeZero (l n) := fun n => inferInstanceAs (NeZero (reciprocalBlowdownScale (s (τ n))))
  have hraw' : F.IsTangentFlowAlong t (e t p) Q l := hraw.comp_strictMono hτ
  exact ⟨V, hj.round_of_equal_windows hround (hsame _ le_rfl)
    (hsame _ (show π ≤ 2*π by linarith [Real.pi_pos])),
    hraw'.nonempty_aeIsometry_same_scales hVlim hI⟩

end BryantBlueprint.SphericalEnd
