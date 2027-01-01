/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.LocalLaplacianSingularScale
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Geometry.Metric.TriangularExteriorDifferential

/-! The singular scale of actual original differential prefixes is triangularly invariant. -/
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

set_option backward.isDefEq.respectTransparency false in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Positive lower triangular changes of the actual original coordinates leave
the singular scale unchanged. Both variation families are tied to their actual
prefix norms by local Laplacian tests; no proportionality is an assumption. -/
theorem variationSingularScale_original_prefixes_eq_of_positive_lowerTriangular
    (g : SmoothRiemannianMetric I M) {k : ℕ} (u : Fin k → M → ℝ)
    (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsLowerTriangular)
    (hpos : ∀ a, 0 < A a a) {U : Set M} (hU : IsOpen U)
    (hu : ∀ a, MDifferentiableOn I 𝓘(ℝ, ℝ) (u a) U) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let w : (Fin k → M → ℝ) → Fin (k + 1) → M → ℝ := fun v ℓ x =>
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ ℓ.val
        (show Fin ℓ.val → TangentSpace I x →L[ℝ] ℝ from fun a =>
          mfderiv I 𝓘(ℝ, ℝ) (v (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a)) x)‖;
    let v := fun a x => ∑ b, A a b * u b x;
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
  let v := fun a x => ∑ b, A a b * u b x
  let c : Fin (k + 1) → ℝ := fun ℓ => ∏ a : Fin ℓ.val,
    A (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a)
      (Fin.castLE (Nat.le_of_lt_succ ℓ.isLt) a)
  have hc (ℓ : Fin (k + 1)) : 0 < c ℓ := Finset.prod_pos fun _ _ => hpos _
  have hw (ℓ : Fin (k + 1)) : EqOn (w v ℓ) (fun x => c ℓ * w u ℓ x) U := by
    intro x hx
    have hℓ : ℓ.val ≤ k := Nat.le_of_lt_succ ℓ.isLt
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hℓ
    have hd (a : Fin k) : MDifferentiableAt I 𝓘(ℝ, ℝ) (u a) x :=
      (hu a x hx).mdifferentiableAt (hU.mem_nhds hx)
    rcases ℓ with ⟨l, hl⟩
    dsimp only [w, v, c]
    dsimp only at hm
    subst k
    simpa only using! norm_exterior_mfderiv_positive_lowerTriangular_prefix
      (l := l) (m := m) g A hA hpos u x hd
  dsimp only
  intro σ τ hσ hτ B δ R hB
  exact variationSingularScale_eq_of_local_laplacian_scaling
    g (w u) (w v) c hc hU hw σ τ hσ hτ B δ R hB
end DifferentialGeometry
