/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffMetric
import RicciFlow.VolumeDichotomy.ConjugateCompactPairing
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! # The actual scaled canonical metric is a smooth Ricci flow -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- The true time rescaling cancels the constant metric rescaling in the Ricci
flow equation, for the exact model metric used by the conjugate density. -/
theorem localSignScaledMetric_hasDerivAt_inner
    (hn : normalizedGradientRicciSoliton g f) {Q s : ℝ} (hQ : 0 < Q) (hs : s < Q)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    HasDerivAt (fun t => (localSignScaledMetric hn Q hQ t).inner x v w)
      (-2*ricciTensor (localSignScaledMetric hn Q hQ s) x v w) s := by
  have ht : s/Q ∈ canonicalTimeDomain (1 : ℝ) := by
    change 0 < 1-1*(s/Q)
    linarith [(div_lt_one hQ).mpr hs]
  have hc := canonicalMetricFamily_ricciFlow g f 1 hn.1 hn.2.1 ht x v w
  have hd := ((hc.comp s ((hasDerivAt_id s).div_const Q)).const_mul Q)
  change HasDerivAt (fun t => Q*(scalarCanonicalMetric hn (t/Q)).inner x v w)
    (-2*ricciTensor (scaleMetric Q hQ (scalarCanonicalMetric hn (s/Q))) x v w) s
  rw [ricciTensor_scaleMetric]
  convert hd using 1
  · rfl
  · dsimp only [scalarCanonicalMetric]
    field_simp [hQ.ne']

/-- Smoothness is the actual local-extension producer, and the equation is the
actual pointwise canonical Ricci-flow equation. No kernel premise is used. -/
theorem localSignScaledMetric_isRicciFlowOn
    (hn : normalizedGradientRicciSoliton g f) {Q : ℝ} (hQ : 0 < Q) :
    IsRicciFlowOn (localSignScaledMetric hn Q hQ) (Iio Q) := by
  refine ⟨?_,?_⟩
  · intro a ha b hb hab
    exact localSignScaledMetric_locallySmoothOn (a := a) hn hQ hb
  · intro t ht x v w
    exact (localSignScaledMetric_hasDerivAt_inner hn hQ ht x v w).hasDerivWithinAt

end RicciFlow.VolumeDichotomy
