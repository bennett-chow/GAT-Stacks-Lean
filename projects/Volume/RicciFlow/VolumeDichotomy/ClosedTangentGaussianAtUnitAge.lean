/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedGaussianRealizationEuclideanSlice
import RicciFlow.VolumeDichotomy.ClosedTangentReferenceCovers
import RicciFlow.VolumeDichotomy.ClosedOriginalTangentScalarBracketIdentification
import RicciFlow.VolumeDichotomy.ClosedZeroAgeEntropyDetection
import RicciFlow.VolumeDichotomy.ClosedPresentedTangentGeometryFromSelfsimilarRows

/-! # Gaussian detection at the original pole from the native unit-age potential mean -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- An isometry to Euclidean space on one metric soliton slice gives an isometry on
every other slice. The Euclidean dilation compensates for the metric soliton scale. -/
theorem metricSoliton_euclidean_isometry_on_all_slices
    {I : Set ℝ} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    (hsol : IsMetricSoliton F μ) (n : ℕ) (s t : I)
    (e : F.Slice s ≃ᵢ EuclideanSpace ℝ (Fin n)) :
    Nonempty (F.Slice t ≃ᵢ EuclideanSpace ℝ (Fin n)) := by
  obtain ⟨hI,X,hX,hM,hB,⟨S⟩⟩ := hsol
  let : MetricSpace X := hX
  let : MeasurableSpace X := hM
  let : BorelSpace X := hB
  let : NeZero (solitonScale s) := ⟨(solitonScale_pos (hI.neg s.2)).ne'⟩
  let : NeZero (solitonScale t) := ⟨(solitonScale_pos (hI.neg t.2)).ne'⟩
  let d := (S.slice t).toDilationEquiv |>.trans
    (ScaledMetric.dilationEquiv (solitonScale t) X).symm |>.trans
    (ScaledMetric.dilationEquiv (solitonScale s) X) |>.trans (S.slice s).symm.toDilationEquiv
  let k : ℝ := Dilation.ratio d
  have hk : 0 < k := NNReal.coe_pos.mpr (Dilation.ratio_pos d)
  let b := (d.toEquiv.trans e.toEquiv).trans (Equiv.smulRight (inv_ne_zero hk.ne'))
  refine ⟨{ b with isometry_toFun := Isometry.of_dist_eq ?_ }⟩
  intro x y
  change dist (k⁻¹ • e (d x)) (k⁻¹ • e (d y)) = dist x y
  rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hk),e.dist_eq,Dilation.dist_eq]
  exact inv_mul_cancel_left₀ hk.ne' _

/-- For a selected tangent whose physical anchors converge to the original zero-age
entropy, the Gaussian-detection obligation reduces to the value of its distinguished
potential integral on the single Euclidean unit-age slice. -/
theorem ClosedNoncollapsedLimitPresentation.original_regular_of_gaussian_tangent_at_unit_age
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
    [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    (dim : Module.finrank ℝ E = 4) (full : Q.times = Iic h) (pole : Q.HasSingletonSlice h)
    (conc : Q.flow.IsHConcentrated (bamlerHn 4)) (h17 : BamlerUnitSplitStaticStatement E N)
    (hthree : ClosedPastThreeSplitUnitRegularity E N) {b Y : ℝ} {hb : b < h}
    {z : (closedLimitInteriorPast Q full hb).Slice ⟨0, by simp⟩}
    (X : ClosedInteriorPresentedTangent (E := E) (N := N) Q full hb z Y)
    (hsol : IsMetricSoliton (tangentNegativeFlow X.tangent) (tangentNegativeConjugate X.tangent))
    (anchors : Tendsto X.presentation.unitNashAnchor atTop
      (𝓝 (⨆ r, ambientPointedNashBefore Q full (closedLimitInteriorPole Q full hb z) r)))
    (unitMean : let τ : X.tangent.times := ⟨-1,X.all_times.ge (by norm_num)⟩
      Nonempty (X.tangent.flow.Slice τ ≃ᵢ EuclideanSpace ℝ (Fin 4)) →
        (∫ y, distinguishedUnitPotential 4 X.all_times y ∂(X.tangent.conjugate.probability τ)) = 2)
    (s : X.tangent.times) (hs : (s : ℝ) < 0)
    (R : ShrinkerSliceRealization (I := 𝓡 4) (X.tangent.flow.Slice s))
    (gaussian : isGaussianGradientRicciSoliton (E := EuclideanSpace ℝ (Fin 4))
      R.model.metric R.potential R.sigma) :
    Q.flow.IsRegularPoint (closedLimitInteriorPole Q full hb z) := by
  let τ : X.tangent.times := ⟨-1,X.all_times.ge (by norm_num)⟩
  obtain ⟨e⟩ := R.euclidean_isometry_of_gaussian gaussian
  have euclidean := metricSoliton_euclidean_isometry_on_all_slices hsol 4
    ⟨s,s.2,hs⟩ ⟨τ,τ.2,by change (-1 : ℝ) < 0; norm_num⟩ e
  have tc : X.tangent.flow.IsHConcentrated (bamlerHn 4) := by
    simpa only [dim] using (X.bounds _ Subset.rfl).concentrated
  have mean := (X.presentation.unitNashAnchor_limit_eq_distinguished_mean dim X.all_times
    X.pole tc h17 hthree anchors).2.1
  simp only [dim,Nat.cast_ofNat,unitMean euclidean] at mean
  obtain ⟨δ,pos,gap⟩ := exists_original_zero_age_entropy_gap_at_singular_poles E N
  by_contra singular
  have bad := gap P dim full pole conc h17 hthree (closedLimitInteriorPole Q full hb z)
    (by simpa only [closedLimitInteriorPole,add_zero] using hb) singular
  linarith

end RicciFlow.VolumeDichotomy
