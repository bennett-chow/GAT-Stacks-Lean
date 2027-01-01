import Continuation.SignatureAbsoluteHeatTrace.Trace

/-! The positive-time signed result after any reindexing of all individual native modes. -/
noncomputable section
open DifferentialGeometry Module.End IndexTheory IndexTheory.Analysis
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4 Smoothability
open scoped Manifold ContDiff

private theorem reindex {I J : Type*} (e : J ≃ I) (D : I → ℝ) (v : ℝ)
    (h : Summable (fun i => ‖D i‖) ∧ HasSum D v) :
    Summable (fun j => ‖D (e j)‖) ∧ HasSum (fun j => D (e j)) v :=
  ⟨e.summable_iff.mpr h.1, e.hasSum_iff.mpr h.2⟩

example {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace Model4 M] [IsManifold 𝓘(ℝ, Model4) ∞ M] [SimplyConnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Model4) M) (o : ManifoldOrientation 𝓘(ℝ, Model4) M 4)
    {t : ℝ} (ht : 0 < t) {J : Type*}
    (e : J ≃ Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
      Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))) :
    let b := twoFormCurvatureShiftedResolventEigenbasis g
    let d := fun j : J => inner ℝ (b (e j))
      (metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b (e j))))
    And (Summable (fun j : J => ‖d j‖))
      (HasSum d (intersectionSignature (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o) : ℝ)) := by
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  let d := fun i => inner ℝ (b i) (metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b i)))
  exact reindex e d _ (hasSum_starHeat_native_eigenbasis g o ht)
