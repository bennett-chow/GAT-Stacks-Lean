/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Analysis.Elliptic.LocalLaplacianSingularScale
import CheegerColdingNaber.MeasureTheory.VariationSingularScaleReindex
import CheegerColdingNaber.Geometry.Metric.TriangularExteriorDifferential

/-! Native singular scales decrease when original coordinates are truncated. -/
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
/-- Dropping final original coordinates lowers the actual weighted singular
scale. The two native measure families may be chosen independently: compact
smooth Laplacian tests identify them on the observation sets. -/
theorem variationSingularScale_original_prefix_le
    (g : SmoothRiemannianMetric I M) {l k : ℕ} (h : l ≤ k)
    (u : Fin k → M → ℝ) {U : Set M} (hU : IsOpen U) :
    let w := fun (p : ℕ) (v : Fin p → M → ℝ) (ℓ : Fin (p + 1)) (x : M) =>
      letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ.val
        (show Fin ℓ.val → TangentSpace I x →L[ℝ] ℝ from fun a =>
          mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a)) x)‖;
    ∀ (σ : Fin (k + 1) → SignedMeasure M) (τ : Fin (l + 1) → SignedMeasure M),
    (∀ ℓ, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, w k u ℓ x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        ∫ᵛ x, φ x ∂<•σ ℓ) →
    (∀ ℓ, ∀ φ : C^∞⟮I, M; ℝ⟯, HasCompactSupport (φ : M → ℝ) →
      tsupport (φ : M → ℝ) ⊆ U →
      (∫ x, w l (u ∘ Fin.castLE h) ℓ x * ΔG g φ x ∂riemannianVolumeMeasure I M g) =
        ∫ᵛ x, φ x ∂<•τ ℓ) →
    ∀ (B : ℝ → Set M) (δ R : ℝ),
    (∀ r, 0 ≤ r → r < R → MeasurableSet (B r) ∧ B r ⊆ U) →
    variationSingularScale B (fun ℓ => (τ ℓ).variation)
      (fun ℓ => (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (w l (u ∘ Fin.castLE h) ℓ x))) δ R ≤
    variationSingularScale B (fun ℓ => (σ ℓ).variation)
      (fun ℓ => (riemannianVolumeMeasure I M g).withDensity
        (fun x => ENNReal.ofReal (w k u ℓ x))) δ R := by
  let w := fun (p : ℕ) (v : Fin p → M → ℝ) (ℓ : Fin (p + 1)) (x : M) =>
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ ℓ.val
      (show Fin ℓ.val → TangentSpace I x →L[ℝ] ℝ from fun a =>
        mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a)) x)‖
  dsimp only
  intro σ τ hσ hτ B δ R hB
  let e := Fin.castLE (Nat.succ_le_succ h)
  have hw (ℓ : Fin (l + 1)) : w l (u ∘ Fin.castLE h) ℓ = w k u (e ℓ) := rfl
  have he := variationSingularScale_eq_of_local_laplacian_scaling g
    (fun ℓ => w k u (e ℓ)) (w l (u ∘ Fin.castLE h)) (fun _ => 1)
    (fun _ => by norm_num) hU (fun ℓ x _ => by
      change w l (u ∘ Fin.castLE h) ℓ x = 1 * w k u (e ℓ) x
      rw [hw, one_mul])
    (σ ∘ e) τ (fun ℓ => hσ (e ℓ)) hτ B δ R hB
  exact he.le.trans (variationSingularScale_comp_le B
    (fun ℓ => (σ ℓ).variation)
    (fun ℓ => (riemannianVolumeMeasure I M g).withDensity
      (fun x => ENNReal.ofReal (w k u ℓ x))) e δ R)
end DifferentialGeometry
