/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.Elliptic.SublinearLaplacianVariationReferenceMean
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Geometry.Metric.LocalExteriorNormLipschitz
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientExterior

/-! Original differential-wedge oscillation from actual local Laplacian variation. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal BigOperators
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.VolumeComparison Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual differential wedge of the original smooth coordinate functions
has vanishing source gradient energy and square error about one reference mean.
Its local Lipschitz constants are constructed even at rank loss. Sublinear wedge
growth and actual local Laplacian variation remain explicit inputs; no last
coordinate Hessian decay is assumed. -/
theorem tendsto_original_wedge_gradient_and_reference_mean_error_zero
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, BoundarylessManifold I (M i)]
    [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E)
    (q : ℕ → ℝ) (hq : ∀ i, 0 ≤ q i) (hqzero : Tendsto q atTop (𝓝 0))
    (k : ℕ) (G : ℝ → ℝ) (hG : ∀ R, 0 < R → 0 ≤ G R)
    (hsub : Tendsto (fun R => G R ^ k / R) atTop (𝓝 0))
    (u : ∀ i, Fin k → M i → ℝ)
    (hgeom : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      (∃ y : M i, 8 * R ≤ (riemannianEDistOf (g i) (o i) y).toReal) ∧
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (36 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q i ^ 2))) ∧
      (∀ a, ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (u i a)
        (riemannianBallOf (g i) (o i) (32 * R))) ∧
      ∀ x ∈ riemannianBallOf (g i) (o i) (8 * R), ∀ a,
        Real.sqrt ((g i).inner x (gradFun (g i) (u i a) x)
          (gradFun (g i) (u i a) x)) ≤ G R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    let w := fun i (x : M i) =>
      letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
      letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
      letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
      ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
        fun a => mfderiv I 𝓘(ℝ, ℝ) (u i a) x)‖;
    ∀ (σ : ℝ → ∀ i, SignedMeasure (M i)),
    (∀ R i, IsFiniteMeasure (σ R i).variation) →
    (∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      ∀ φ : C^∞⟮I, M i; ℝ⟯, HasCompactSupport (φ : M i → ℝ) →
        tsupport (φ : M i → ℝ) ⊆ riemannianBallOf (g i) (o i) (4 * R) →
        (∫ x, w i x * ΔG (g i) φ x ∂riemannianVolumeMeasure I (M i) (g i)) =
          ∫ᵛ x, φ x ∂<•σ R i) →
    (∀ R : ℝ, 0 < R → Tendsto (fun i =>
      (σ R i).variation.real (riemannianBallOf (g i) (o i) (4 * R)) /
        (riemannianVolumeMeasure I (M i) (g i)).real
          (riemannianBallOf (g i) (o i) (4 * R))) atTop (𝓝 0)) →
    ∀ b : ℝ, 0 < b → ∀ r : ℝ, 0 < r →
      Tendsto (fun i => ∫⁻ x, ENNReal.ofReal (normGradSqFun (g i) (w i) x)
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
        atTop (𝓝 0) ∧
      Tendsto (fun i => ∫⁻ x, ‖w i x - ∫ y, w i y
          ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) b]‖ₑ ^ 2
        ∂(riemannianVolumeMeasure I (M i) (g i))[|riemannianBallOf (g i) (o i) r])
        atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let w := fun i (x : M i) =>
    letI : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
    letI : NormedSpace ℝ (TangentSpace I x) := inferInstance
    letI : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    ‖exteriorPower.ιMulti ℝ k (show Fin k → TangentSpace I x →L[ℝ] ℝ from
      fun a => mfderiv I 𝓘(ℝ, ℝ) (u i a) x)‖
  dsimp only
  intro σ hσfin hσ hvar
  apply tendsto_gradient_and_reference_mean_error_zero_of_sublinear_laplacian_variation
    M g hg o hn q hq hqzero (fun R => G R ^ k)
    (fun R hR => pow_nonneg (hG R hR) k) hsub w ?_ σ hσfin hσ hvar
  intro R hR
  filter_upwards [hgeom R hR] with i hi
  let : RiemannianBundle (TangentSpace I : M i → Type _) := ⟨(g i).toRiemannianMetric⟩
  refine ⟨hi.1, hi.2.1, ?_, ?_⟩
  · obtain ⟨L, hL⟩ := exists_local_intrinsic_lipschitz_exterior_norm
      (g i) (hg i) (o i) (r := 8 * R) (ρ := 32 * R) (by positivity)
      (by linarith) (u i) hi.2.2.1
    refine ⟨L, fun x hx y hy => hL x ?_ y ?_⟩
    · exact (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal (8 * R) from hx).le
    · exact (show riemannianEDistOf (g i) (o i) y < ENNReal.ofReal (8 * R) from hy).le
  · intro x hx
    let : NormedSpace ℝ (TangentSpace I x) := inferInstance
    let : InnerProductSpace ℝ (TangentSpace I x →L[ℝ] ℝ) := inferInstance
    have hw : 0 ≤ w i x := norm_nonneg _
    rw [abs_of_nonneg hw]
    calc
      w i x ≤ ∏ a, Real.sqrt ((g i).inner x (gradFun (g i) (u i a) x)
          (gradFun (g i) (u i a) x)) :=
        norm_exterior_mfderiv_le_prod_sqrt_inner_gradFun (g i) (u i) x
      _ ≤ ∏ _a : Fin k, G R := Finset.prod_le_prod₀
        (fun a _ => Real.sqrt_nonneg _) (fun a _ => hi.2.2.2 x hx a)
      _ = G R ^ k := by simp
end DifferentialGeometry
