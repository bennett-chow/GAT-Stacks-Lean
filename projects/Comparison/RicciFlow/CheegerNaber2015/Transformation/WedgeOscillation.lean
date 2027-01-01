/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.ExpandingScale
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.RicciLimit.ComponentSplittingWedgeOscillation

/-!
# Original wedge oscillation above the geometric singular scale

Control of Definition 1.30 gives the signed Laplacians used for Claim 3 of
the transformation theorem. The reference wedge mean stays positive, and
the squared oscillation tends to zero relative to any fixed reference ball.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory

namespace DifferentialGeometry
open Geometry.Operator Geometry.Riemannian Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- A tolerance chosen before the geometry controls the full differential wedge on
the original manifolds from the geometric singular scale and full splitting family. -/
theorem exists_pos_wedge_oscillation_of_singularScale
    (hn : 2 ≤ Module.finrank ℝ E) {k : ℕ} (hk : 0 < k) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ η ≤ 1 ∧
    ∀ {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
      [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
      [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      {g : ∀ i, SmoothRiemannianMetric I (M i)} {o : ∀ i, M i} {scale : ℕ → ℝ}
      {v : ∀ i, Fin k → M i → ℝ} {B : ℕ → ℝ → Matrix (Fin k) (Fin k) ℝ}
      (h : IsExpandingSplittingFamily g o scale v B η) {δ : ℕ → ℝ},
      (∀ i, 0 ≤ δ i) → Tendsto δ atTop (𝓝 0) → (∀ i, h.singularScale i (δ i) ≤ 1) →
      let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
      let F := fun i => differentialWedgeNorm (g i) (v i)
      let ν := fun i => (riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) 2]
      (∀ᶠ i in atTop, Integrable (F i) (ν i) ∧
        (∫ y, |F i y - 1| ∂ν i) ≤ 1 / 2 ∧
        0 < (∫ y, F i y ∂ν i) ∧ (∫ y, F i y ∂ν i)⁻¹ ≤ 2) ∧
      ∀ b : ℝ, 0 < b → ∀ R : ℝ, 0 < R →
        Tendsto (fun i => ∫⁻ y, ENNReal.ofReal (normGradSqFun (g i) (F i) y)
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
          atTop (𝓝 0) ∧
        Tendsto (fun i => ∫⁻ y, ‖F i y - ∫ z, F i z
            ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) b]‖ₑ ^ 2
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) R])
          atTop (𝓝 0) := by
  obtain ⟨η, hη, hηε, hη1, hwedge⟩ :=
    exists_pos_componentSplitting_wedge_oscillation_tolerance (I := I) hn hk hε
  refine ⟨η, hη, hηε, hη1, ?_⟩
  intro M _ _ _ _ _ _ _ g o scale v B h δ hδ hδzero hs
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  choose σ hσ hscale using fun i => h.exists_prefix_laplacians_of_scale_le i (hs i)
  exact hwedge M g h.complete o scale h.scale_pos h.scale_zero h.ricci v h.smooth h.harmonic
    B h.reference h.splitting δ hδ hδzero σ (fun i ℓ => (hσ i ℓ).1)
    (fun i ℓ => (hσ i ℓ).2.test) hscale

end DifferentialGeometry
