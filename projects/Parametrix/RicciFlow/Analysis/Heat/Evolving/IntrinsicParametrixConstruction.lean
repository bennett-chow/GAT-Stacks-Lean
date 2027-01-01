/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicResidualFlatJets
import RicciFlow.Analysis.Heat.Evolving.IntrinsicOperatorClosedBound
import RicciFlow.Analysis.Heat.Evolving.IntrinsicOperatorUniformLimit
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixDelta
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixGenerator

/-! # The original full finite-parametrix contract in an arbitrary normed model -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
open RicciFlow.Geometry.Operator
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- One order of the retained actual parametrix supplies any prescribed finite
causal residual regularity, all zero residual jets at equal times, both uniform
delta laws and absolute masses, every intrinsic Cm operator bound and strong
limit, and the genuine later-time generator identity. All functions, metrics,
volumes, coefficients and cutoff data are the original ones. -/
theorem exists_order_for_intrinsic_parametrix
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ}
    (hO₀ : IsOpen O₀) (hO : IsOpen O) (hOO₀ : O ⊆ O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (O₀ ×ˢ univ))
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    {a z : ℝ} (haz : a < z) (hKO : Icc a z ⊆ O) (q : ℕ) :
    ∃ N : ℕ, (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) q
        (Function.uncurry (intrinsicNormalResidual g Q d.coefficients d.domain d.radius N))
        ((O ×ˢ univ) ×ˢ (O ×ˢ univ)) ∧
      (∀ c : (ℝ × M) × (ℝ × M), ∀ v : (ℝ × E) × (ℝ × E),
        v ∈ (extChartAt ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) c).target →
        v.1.1 ∈ O → v.2.1 ∈ O → v.1.1 ≤ v.2.1 → ∀ k ≤ q,
        iteratedFDeriv ℝ k
          (Function.uncurry (intrinsicNormalResidual g Q d.coefficients d.domain d.radius N) ∘
            (extChartAt ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) c).symm) v = 0) ∧
      (∃ A ≥ 1, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z →
        (∀ x : M, (∫ y, |intrinsicNormalParametrix g d.coefficients d.domain d.radius N s (t, y, x)|
          ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) ≤ A) ∧
        (∀ y : M, (∫ x, |intrinsicNormalParametrix g d.coefficients d.domain d.radius N s (t, y, x)|
          ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) ≤ A)) ∧
      (∀ φ : M → ℝ, Continuous φ → ∀ ε > 0, ∃ δ > 0, ∀ s t : ℝ,
        a ≤ s → s < t → t ≤ z → t - s < δ →
        (∀ x : M, |(∫ y,
          intrinsicNormalParametrix g d.coefficients d.domain d.radius N s (t, y, x) * φ y
          ∂riemannianVolumeMeasure (I := I) (M := M) (g s)) - φ x| < ε) ∧
        (∀ y : M, |(∫ x,
          intrinsicNormalParametrix g d.coefficients d.domain d.radius N s (t, y, x) * φ x
          ∂riemannianVolumeMeasure (I := I) (M := M) (g t)) - φ y| < ε)) ∧
      (∀ m : ℕ, ∃ C ≥ 1, ∀ f : IntrinsicScalarSpace q₀ m,
        ∀ s ∈ Icc a z, ∀ t ∈ Icc a z, s ≤ t →
        ‖intrinsicExtendedOperator q₀ e b g Q hO d N m f (s, t)‖ ≤ C * ‖f‖) ∧
      (∀ m : ℕ, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) m f,
        ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a z, ∀ t : ℝ, s < t → t - s < δ →
        ∃ hU : ContMDiff I 𝓘(ℝ, ℝ) m
          (intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f),
          finiteCovariantNorm q₀ m
            (intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f - f)
            (hU.sub hf) < ε) ∧
      ∀ m : ℕ, ∀ s t : ℝ, a ≤ s → s < t → t ≤ z → ∀ f : M → ℝ, ∀ hf : Continuous f,
        ∃ hR : ContMDiff I 𝓘(ℝ, ℝ) m
          (laplacianSubPotential (g t) (Q t)
            (intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f) +
            intrinsicResidualOperator g Q d.coefficients d.domain d.radius N s t f),
          HasDerivAt (intrinsicNormalCurve q₀ e b g Q hO d N m s f hf)
            (show IntrinsicScalarSpace q₀ m from (⟨_, hR⟩ : C^m⟮I, M; ℝ⟯)) t := by
  let N := Module.finrank ℝ E + q + 1
  have hN : (q : ℝ) < (N : ℝ) - (Module.finrank ℝ E : ℝ) / 2 := by
    dsimp only [N]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E)]
  have hd := intrinsicNormalParametrix_two_sided_delta_and_absolute_mass e b g hO₀ hO hg d N
    haz hKO hOO₀
  refine ⟨N, hN, intrinsicNormalResidual_contMDiffOn_of_modelAtlas e b g hO₀ hO hg Q hQ d hN,
    ?_, hd.1, hd.2, ?_, ?_, ?_⟩
  · intro c v hv hv₁ hv₂ hvt k hk
    exact intrinsicNormalResidual_iteratedFDeriv_eq_zero e b g hO₀ hO hg Q hQ d hN
      c hv hv₁ hv₂ hvt hk
  · intro m
    exact intrinsicExtendedOperator_uniform_bound q₀ e b g hO₀ hO hOO₀ hg Q hQ d N m
      isCompact_Icc hKO
  · intro m f hf
    exact intrinsicNormalOperator_uniform_initial_limit q₀ e b g hO hOO₀ hg Q d N m
      isCompact_Icc hKO f hf
  · intro m s t has hst htz f hf
    exact intrinsicNormalCurve_hasDerivAt q₀ e b g Q hO d N m s f hf
      (hKO ⟨has.trans hst.le, htz⟩) hst

end HeatParametrix
