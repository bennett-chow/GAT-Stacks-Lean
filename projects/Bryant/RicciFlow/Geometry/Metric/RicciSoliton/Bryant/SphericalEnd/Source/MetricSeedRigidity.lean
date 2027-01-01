/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundMetricWindow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScaleProbeNativeRigidity
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.TangentScaleUniqueness

/-! # A metric round seed suffices for uniqueness among classified tangents

On a subsequence of the prescribed blowdown, classified compactness gives
a measured model. Uniqueness along fixed scales identifies a common negative
slice. Its full support detects a small equilateral triangle, and its compact
link excludes a larger triangle. This forces the classified limit to be
the genuine measured cylinder and gives the required seed for all scales.
-/
noncomputable section
open Set Filter Real MeasureTheory Bamler Bamler.MetricFlow Manifold DifferentialGeometry
open DifferentialGeometry.Geometry
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
universe u v
private abbrev τ₁ : Iio (0 : ℝ) := ⟨-1, by norm_num⟩
private local instance : Fact (Module.finrank ℝ (Euc 4) = 3 + 1) := ⟨by simp⟩

private theorem proper_quotient_small_zero {V : MetricFlowPair.{u} (Iic (0 : ℝ))}
    (h : HasNormalizedProperSpaceFormSlices V) {t : ℝ} (ht : t ∈ triangleSlab) (hV : t ∈ V.times) :
    tripleDistanceProbe (triangleWindowTest smallTriangleWidth) (roundSlabMultiplier (-1) t)
      (V.conjugate.probability ⟨t,hV⟩) = 0 := by
  obtain ⟨A, hA, h⟩ := h
  let : Nontrivial A.Γ := hA
  let : ConnectedSpace RoundLink := Subtype.connectedSpace
    (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp : 1 < Module.finrank ℝ (Euc 4))) 0 (by norm_num : 0 ≤ (1 : ℝ)))
  let : CompactSpace A.Q := A.proj_surjective.compactSpace A.proj_smooth.continuous
  let : ConnectedSpace A.Q := A.proj_surjective.connectedSpace A.proj_smooth.continuous
  obtain ⟨_, e, hd⟩ := h t ht
  apply measured_scaled_cylinder_triangleWindow_zero _ _ _ _ e hd
  intro x y
  rw [edistOf_scale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sqrt_nonneg _),
    show √(4 : ℝ) = 2 by norm_num]
  change _ ≤ π
  linarith [sphericalQuotient_length_le_right A x y]

private theorem half_plane_large_pos {V : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {A : MeasuredHalfPlaneModel.{v}} (h : HasNormalizedHalfPlaneSlices V A) {t : ℝ}
    (ht : t ∈ triangleSlab) (hV : t ∈ V.times) :
    0 < tripleDistanceProbe (triangleWindowTest largeTriangleWidth) (roundSlabMultiplier (-1) t)
      (V.conjugate.probability ⟨t,hV⟩) := by
  obtain ⟨_, k, hk, hμ, hd⟩ := h t ht
  have he : tripleDistanceProbe (triangleWindowTest largeTriangleWidth) (roundSlabMultiplier (-1) t)
      (V.conjugate.probability ⟨t,hV⟩) =
      tripleDistanceProbe (triangleWindowTest largeTriangleWidth) 1 A.probability := by
    rw [tripleProbe_eq_integral_of_marginal _ 1 A.probability (V.conjugate.probability ⟨t,hV⟩)
      hk hμ]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    simp only [tripleDistances, hd, one_mul]
  rw [he]
  exact A.window_pos _ (by change 0 < 2 * π; positivity)

/-- Every classified measured limit almost-everywhere isometric to a
metric round seed has the canonical cylindrical geometric presentation. -/
theorem HasClassifiedTriangleSlab.isRound_of_metric_seed
    {Q V : MetricFlowPair.{u} (Iic (0 : ℝ))} {A B : MeasuredHalfPlaneModel.{v}}
    (hV : HasClassifiedTriangleSlab A B V) (hr : HasRoundThreeCylinderSlices Q)
    (e : Q.AEIsometry V) : IsRoundShrinkingCylinder V := by
  have common : ∀ᵐ t : ℝ, t ∈ Q.times → t ∈ e.times := by
    rw [ae_iff]
    exact measure_mono_null (fun _ h => by simpa using h) e.null_left
  have hvol := isOpen_Ioo.measure_ne_zero volume
    (nonempty_Ioo.mpr (by norm_num : (-2 : ℝ) < -1))
  obtain ⟨t, ht, hcommon⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hvol
    (ae_restrict_of_ae common)
  have ht' : t ∈ triangleSlab := ⟨ht.1, ht.2.le⟩
  have hneg := ht.2.trans (by norm_num : (-1 : ℝ) < 0)
  obtain ⟨hQ,k,hk⟩ := hr ⟨t,hneg⟩
  let j := e.iso.slice ⟨t,hcommon hQ⟩
  have hVt := e.subset_right (hcommon hQ)
  let θ : V.flow.Slice ⟨t,hVt⟩ ≃ RoundCylinder := j.symm.toEquiv.trans k
  obtain ⟨ψ,hψ⟩ := normalized_round_slice_of_length_isometry ht' θ
    (fun x y => (j.symm.isometry x y).symm.trans (hk _ _))
  have hv := round_metric_window_values (V.conjugate.probability ⟨t,hVt⟩) (V.fullSupport _)
    _ ψ hψ
  rcases hV with hs | hs | hs | hs
  · exact hs
  · exact (hv.1.ne' (proper_quotient_small_zero hs ht' hVt)).elim
  · exact ((half_plane_large_pos hs ht' hVt).ne' hv.2).elim
  · exact ((half_plane_large_pos hs ht' hVt).ne' hv.2).elim

/-- The metric-only seed of the original Bryant hypothesis suffices for
the classification argument. Both the compactness and the classification
of the candidate retain their geometric and measured mathematical content. -/
theorem classified_tangentAtInfinity_isRound_of_metric_seed
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
    (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
    (t : Iio (0 : ℝ)) (p : X) (hμ : Continuous (backwardProbabilityIn e t p))
    {A B : MeasuredHalfPlaneModel.{v}} (hc : HasTriangleSlabCompactness e t p A B)
    {Q₀ Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hr : HasRoundThreeCylinderSlices Q₀)
    (h₀ : F.IsTangentFlowAtInfinity t (e t p) Q₀) (h : F.IsTangentFlowAtInfinity t (e t p) Q)
    (hQ : HasClassifiedTriangleSlab A B Q) : IsRoundShrinkingCylinder Q := by
  obtain ⟨s, hs, hseed⟩ := exists_reciprocalScale_of_tangentAtInfinity h₀
  obtain ⟨σ,hσ,V,hV,hVlim⟩ := hc s hs
  let l := fun n => reciprocalBlowdownScale (s (σ n))
  let : ∀ n, NeZero (l n) := fun n => inferInstanceAs (NeZero (reciprocalBlowdownScale (s (σ n))))
  have hs' : F.IsTangentFlowAlong t (e t p) Q₀ l := hseed.comp_strictMono hσ
  have hI : Iic (t : ℝ) ⊆ Iio (0 : ℝ) := fun _ ha =>
    mem_Iio.mpr ((mem_Iic.mp ha).trans_lt t.2)
  obtain ⟨η⟩ := hs'.nonempty_aeIsometry_same_scales hVlim hI
  have hround := hV.isRound_of_metric_seed hr η
  have hl : Tendsto (fun n => (l n : ℝ)) atTop (𝓝 0) :=
    (hs.comp hσ.tendsto_atTop).inv_tendsto_atTop
  exact classified_tangentAtInfinity_isRound e hd t p hμ hc hround
    ⟨l, inferInstance, hl, hVlim⟩ h hQ

/-- Every actual weak tangent along arbitrary scales then admits a measured
round representative. The isometry retains the native null-time convention. -/
theorem tangentAtInfinity_aeIsometric_round_of_metric_seed
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {F : MetricFlow.{u} (Iio (0 : ℝ))} (e : SliceCoordinates X F)
    (hd : ∀ s x y, edist (e s x) (e s y) = edist x y)
    (t : Iio (0 : ℝ)) (p : X) (hμ : Continuous (backwardProbabilityIn e t p))
    {A B : MeasuredHalfPlaneModel.{v}} (hc : HasTriangleSlabCompactness e t p A B)
    {Q₀ Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hr : HasRoundThreeCylinderSlices Q₀)
    (h₀ : F.IsTangentFlowAtInfinity t (e t p) Q₀) (h : F.IsTangentFlowAtInfinity t (e t p) Q) :
    ∃ V : MetricFlowPair.{u} (Iic (0 : ℝ)), IsRoundShrinkingCylinder V ∧
      Nonempty (Q.AEIsometry V) := by
  obtain ⟨s,hs,hraw⟩ := exists_reciprocalScale_of_tangentAtInfinity h
  obtain ⟨σ,hσ,V,hV,hVlim⟩ := hc s hs
  let l := fun n => reciprocalBlowdownScale (s (σ n))
  let : ∀ n, NeZero (l n) := fun n => inferInstanceAs (NeZero (reciprocalBlowdownScale (s (σ n))))
  have hraw' : F.IsTangentFlowAlong t (e t p) Q l := hraw.comp_strictMono hσ
  have hI : Iic (t : ℝ) ⊆ Iio (0 : ℝ) := fun _ ha =>
    mem_Iio.mpr ((mem_Iic.mp ha).trans_lt t.2)
  have hl : Tendsto (fun n => (l n : ℝ)) atTop (𝓝 0) :=
    (hs.comp hσ.tendsto_atTop).inv_tendsto_atTop
  exact ⟨V, classified_tangentAtInfinity_isRound_of_metric_seed e hd t p hμ hc hr h₀
    ⟨l,inferInstance,hl,hVlim⟩ hV, hraw'.nonempty_aeIsometry_same_scales hVlim hI⟩

end BryantBlueprint.SphericalEnd
