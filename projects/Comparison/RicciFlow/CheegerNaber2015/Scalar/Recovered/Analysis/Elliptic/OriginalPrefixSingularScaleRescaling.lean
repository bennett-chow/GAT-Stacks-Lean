/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.MetricLaplacianSingularScale
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Metric.ExteriorDifferentialRescaling

/-! Actual original prefix singular scales under simultaneous geometric rescaling. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual original prefix singular scale is divided by the length scale
when the metric is multiplied by its inverse square and the actual coordinate
functions by its inverse. Both local measure families retain their test identities. -/
theorem variationSingularScale_original_prefixes_rescale
    (g : SmoothRiemannianMetric I M) (o : M) {a R : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (δ : ℝ) {k : ℕ} (u : Fin k → M → ℝ)
    {U : Set M} (hU : IsOpen U)
    (hu : ∀ j, MDifferentiableOn I 𝓘(ℝ, ℝ) (u j) U)
    (hB : ∀ r : ℝ, 0 ≤ r → r < R → riemannianBallOf g o r ⊆ U) :
    let w (h : SmoothRiemannianMetric I M) (v : Fin k → M → ℝ)
        (ℓ : Fin (k + 1)) (x : M) :=
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ.val
        (show Fin ℓ.val → TangentSpace I x →L[ℝ] ℝ from fun b =>
          mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) x)‖;
    let g' := scaleMetric ((a⁻¹) ^ 2) (sq_pos_of_pos (inv_pos.mpr ha)) g;
    let v := fun j => a⁻¹ • u j;
    ∀ (σ τ : Fin (k + 1) → SignedMeasure M),
    (∀ ℓ, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, w g u ℓ x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        ∫ᵛ x, φ x ∂<•σ ℓ) →
    (∀ ℓ, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, w g' v ℓ x * ΔG g' φ x ∂riemannianVolumeMeasure I M g') =
        ∫ᵛ x, φ x ∂<•τ ℓ) →
    variationSingularScale (riemannianBallOf g' o) (fun ℓ => (τ ℓ).variation)
      (fun ℓ => (riemannianVolumeMeasure I M g').withDensity
        (fun x => ENNReal.ofReal (w g' v ℓ x))) δ (R / a) =
      variationSingularScale (riemannianBallOf g o) (fun ℓ => (σ ℓ).variation)
        (fun ℓ => (riemannianVolumeMeasure I M g).withDensity
          (fun x => ENNReal.ofReal (w g u ℓ x))) δ R / a := by
  let w (h : SmoothRiemannianMetric I M) (v : Fin k → M → ℝ)
      (ℓ : Fin (k + 1)) (x : M) :=
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨h.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ ℓ.val
      (show Fin ℓ.val → TangentSpace I x →L[ℝ] ℝ from fun b =>
        mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) x)‖
  let g' := scaleMetric ((a⁻¹) ^ 2) (sq_pos_of_pos (inv_pos.mpr ha)) g
  let v := fun j => a⁻¹ • u j
  have hw (ℓ : Fin (k + 1)) : EqOn (w g' v ℓ) (w g u ℓ) U := by
    intro x hx
    have hd (b : Fin ℓ.val) : MDifferentiableAt I 𝓘(ℝ, ℝ)
        (u (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) x :=
      (hu _ x hx).mdifferentiableAt (hU.mem_nhds hx)
    have hh := norm_exterior_mfderiv_simultaneous_scaling g
      (sq_pos_of_pos (inv_pos.mpr ha))
      (fun b : Fin ℓ.val => u (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) b)) x hd
    dsimp only at hh
    rw [Real.sqrt_sq (inv_nonneg.mpr ha.le)] at hh
    exact hh
  dsimp only
  intro σ τ hσ hτ
  exact variationSingularScale_eq_div_of_metric_laplacian_scaling
    g o ha hR δ (w g u) (w g' v) hU hw hB σ τ hσ hτ
end DifferentialGeometry
