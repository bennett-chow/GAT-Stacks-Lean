/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Manifold.MFDerivTranslation
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalLaplacianSingularScale
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ExteriorPower

/-! Actual differential-prefix singular scales are unchanged by coordinate centering. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Centering the actual original coordinates preserves every prefix singular
scale. Independent local Laplacian representatives are compared by their test
identities; no equality of the measures or differentiability assumption is needed. -/
theorem variationSingularScale_original_prefixes_sub_const
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (c : Fin k → ℝ) {U : Set M} (hU : IsOpen U) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let w : (Fin k → M → ℝ) → Fin (k + 1) → M → ℝ := fun v ℓ x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ.val
        (show Fin ℓ.val → TangentSpace I x →L[ℝ] ℝ from fun a =>
          mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a)) x)‖;
    let v := fun a x => u a x - c a;
    ∀ (σ τ : Fin (k + 1) → SignedMeasure M),
    (∀ ℓ, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, w u ℓ x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        ∫ᵛ x, φ x ∂<•σ ℓ) →
    (∀ ℓ, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, w v ℓ x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        ∫ᵛ x, φ x ∂<•τ ℓ) →
    ∀ (B : ℝ → Set M) (δ R : ℝ),
    (∀ r, 0 ≤ r → r < R → MeasurableSet (B r) ∧ B r ⊆ U) →
    variationSingularScale B (fun ℓ => (τ ℓ).variation)
      (fun ℓ => (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (w v ℓ x))) δ R =
    variationSingularScale B (fun ℓ => (σ ℓ).variation)
      (fun ℓ => (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (w u ℓ x))) δ R := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let w : (Fin k → M → ℝ) → Fin (k + 1) → M → ℝ := fun v ℓ x =>
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ ℓ.val
      (show Fin ℓ.val → TangentSpace I x →L[ℝ] ℝ from fun a =>
        mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a)) x)‖
  let v := fun a x => u a x - c a
  have hw (ℓ : Fin (k + 1)) : EqOn (w v ℓ) (fun x => (1 : ℝ) * w u ℓ x) U := by
    intro x _
    simp only [w, v, mfderiv_sub_const, one_mul]
  dsimp only
  intro σ τ hσ hτ B δ R hB
  exact variationSingularScale_eq_of_local_laplacian_scaling
    g (w u) (w v) (fun _ => 1) (fun _ => by norm_num) hU hw σ τ hσ hτ B δ R hB
end DifferentialGeometry
