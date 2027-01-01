/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.PerturbedFilling
import RicciFlow.CheegerNaber2015.ConeExclusion.RoundLimit

/-! A controlled smooth filling upgrades the Einstein surface link to a pointed Euclidean cone. -/

noncomputable section

open Set Metric Function MeasureTheory
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry

variable {E F H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]
    [MetricSpace Z] [CompactSpace Z] [ConnectedSpace Z]
    {L HZ : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [TopologicalSpace HZ] {J : ModelWithCorners ℝ L HZ} [J.Boundaryless]
    [ChartedSpace HZ Z] [IsManifold J ∞ Z]

/-- For a compact connected intrinsic Einstein surface, the regular joint slice
in a controlled filling rules out the projective alternative. The whole modeled
limit is then pointed-isometric to Euclidean space. -/
theorem exists_pointed_euclidean_isometry_of_perturbed_filling
    (g : SmoothRiemannianMetric J Z) (hzdim : Module.finrank ℝ L = 2)
    (hRic : ∀ z : Z, ∀ v w : TangentSpace J z,
      Geometry.Curvature.ricciTensor g z v w = g.inner z v w)
    (he : ∀ a b : Z, edist a b = riemannianEDistOf g a b)
    (hdim : Module.finrank ℝ E = Module.finrank ℝ F + 3) (μ : Measure F) [μ.IsAddHaarMeasure]
    {u : M → F} (hu : ContMDiff I 𝓘(ℝ, F) ∞ u) {b : M → ℝ} (hb : ContMDiff I 𝓘(ℝ) ∞ b)
    (ψ : (F × ℝ) × Z → M) (c : F × ℝ) {r η : ℝ} (hη : 0 ≤ η) (hr : η < r)
    {K : ℝ≥0} (hK : K < 1)
    (hcompact : IsCompact {x : M | dist (u x) c.1 ≤ r ∧ b x ≤ c.2 + r})
    (hψ : ContinuousOn ψ (closedBall c r ×ˢ univ)) (hi : InjOn ψ (closedBall c r ×ˢ univ))
    (hcover : (fun x => (u x, b x)) ⁻¹' ball c (r - η) ⊆ ψ '' (closedBall c r ×ˢ univ))
    (hsmall : ∀ z x, x ∈ closedBall c r → ‖(u (ψ (x, z)), b (ψ (x, z))) - x‖ ≤ η)
    (hd : ∀ z x, x ∈ closedBall c r →
      DifferentiableAt ℝ (fun a => (u (ψ (a, z)), b (ψ (a, z)))) x)
    (hder : ∀ z x, x ∈ closedBall c r →
      ‖fderiv ℝ (fun a => (u (ψ (a, z)), b (ψ (a, z)))) x -
        ContinuousLinearMap.id ℝ (F × ℝ)‖₊ ≤ K) :
    ∃ e : SplitCone (Module.finrank ℝ F) Z ≃ᵢ EuclideanSpace ℝ (Fin (Module.finrank ℝ F + 3)),
      e SplitCone.vertex = 0 :=
  Geometry.exists_pointed_euclidean_isometry_of_surface_link _ g hzdim hRic he
    (not_projectivePlane_of_perturbed_filling hdim μ hu hb ψ c hη hr hK hcompact
      hψ hi hcover hsmall hd hder)

end DifferentialGeometry
