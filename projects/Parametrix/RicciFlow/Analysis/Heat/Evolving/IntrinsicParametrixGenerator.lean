/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixCurve
import RicciFlow.Analysis.Heat.Evolving.IntrinsicResidualOperator

/-!
# The genuine intrinsic time generator of the parametrix

The derivative is taken in the normed space of original Cm functions.
It equals the original canonical generator plus the original residual
integral, with a uniform two-derivative-loss bound.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Manifold FiniteCovariantComponents
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance (e : E ≃L[ℝ] F) : (I.transContinuousLinearEquiv e).Boundaryless :=
  boundaryless_modelChange e

/-- The actual intrinsic Cm time derivative is precisely the original
canonical generator plus the original earlier-volume residual integral. -/
theorem intrinsicNormalCurve_hasDerivAt
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (s : ℝ) (f : M → ℝ) (hf : Continuous f)
    {t : ℝ} (ht : t ∈ O) (hst : s < t) :
    ∃ hR : ContMDiff I 𝓘(ℝ, ℝ) m
      (laplacianSubPotential (g t) (Q t)
        (intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f) +
        intrinsicResidualOperator g Q d.coefficients d.domain d.radius N s t f),
      HasDerivAt (intrinsicNormalCurve q₀ e b g Q hO d N m s f hf)
        (show IntrinsicScalarSpace q₀ m from (⟨_, hR⟩ : C^m⟮I, M; ℝ⟯)) t := by
  let J := I.transContinuousLinearEquiv e
  let G := fun r => modelChangeMetric e (g r)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  obtain ⟨hRJ, hd⟩ := d.hasDerivAt_operator_chartJet b G Q hO N m s f hf ht hst
  have heR := normalGenerator_modelChange e b g Q hO d N ht hst f hf
  have hRI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr hRJ
  have hR : ContMDiff I 𝓘(ℝ, ℝ) m
      (laplacianSubPotential (g t) (Q t)
        (intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f) +
        intrinsicResidualOperator g Q d.coefficients d.domain d.radius N s t f) := by
    apply hRI.congr
    intro x
    exact (congrFun heR x).symm
  let R : IntrinsicScalarSpace q₀ m := (⟨_, hR⟩ : C^m⟮I, M; ℝ⟯)
  refine ⟨hR, ?_⟩
  apply (hasDerivAt_modelObservation_iff q₀ e m d.cores d.cover _ R t).mpr
  have hecurve : (fun r => modelObservationCLM q₀ e m d.cores d.cover
      (intrinsicNormalCurve q₀ e b g Q hO d N m s f hf r)) =
      d.operatorChartJetCurve b G Q hO N m s f hf :=
    funext (modelObservation_intrinsicNormalCurve q₀ e b g Q hO d N m s f hf)
  have heobs : modelObservationCLM q₀ e m d.cores d.cover R =
      finiteChartJetObservation d.cores m _ hRJ := by
    rw [modelObservationCLM_apply]
    exact finiteChartJetObservation_congr d.cores m _ hRJ heR.symm
  rw [hecurve, heobs]
  exact hd

/-- The genuine time derivative has a uniform intrinsic Cm bound with
exactly two input derivatives. The constant precedes the input and times. -/
theorem intrinsicNormalCurve_generator_bound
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
    {K : Set ℝ} (hK : IsCompact K) (hcK : Convex ℝ K) (hKO : K ⊆ O) (N m : ℕ) :
    ∃ C > 0, ∀ f : M → ℝ, ∀ hf : ContMDiff I 𝓘(ℝ, ℝ) (m + 2 : ℕ) f,
      ∀ s ∈ K, ∀ t ∈ K, s < t →
      ∃ hR : ContMDiff I 𝓘(ℝ, ℝ) m
        (laplacianSubPotential (g t) (Q t)
          (intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f) +
          intrinsicResidualOperator g Q d.coefficients d.domain d.radius N s t f),
        HasDerivAt (intrinsicNormalCurve q₀ e b g Q hO d N m s f hf.continuous)
          (show IntrinsicScalarSpace q₀ m from (⟨_, hR⟩ : C^m⟮I, M; ℝ⟯)) t ∧
        finiteCovariantNorm q₀ m _ hR ≤ C * finiteCovariantNorm q₀ (m + 2) f hf := by
  let J := I.transContinuousLinearEquiv e
  let G := fun r => modelChangeMetric e (g r)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hΦ (x : M) : Φ x = x := rfl
  have hQJ := (contMDiffOn_iff_of_identity_diffeomorph (timeModelDiffeomorph Φ)
    (identity_diffeomorph_time_product Φ hΦ) le_rfl).mp hQ
  obtain ⟨C, hC, hb⟩ := d.generator_bounds b G hO₀
    (modelChangeMetric_contMDiffOn e g O₀ hg) Q hQJ hO hOO₀ hK hcK hKO N m
  obtain ⟨A, hA, ha⟩ := exists_intrinsicNorm_modelObservation_equivalence q₀ e d.cores d.cover m
  obtain ⟨B, hB, hbb⟩ := exists_intrinsicNorm_modelObservation_equivalence q₀ e d.cores d.cover
    (m + 2)
  refine ⟨A * C * B, mul_pos (mul_pos hA (zero_lt_one.trans_le hC)) hB, ?_⟩
  intro f hf s hs t ht hst
  have hfJ := scalarContMDiff_modelChange e (m + 2) hf
  obtain ⟨_, hRJ, _, _, hn, _⟩ := hb f hfJ s hs t ht hst
  obtain ⟨hR, hd⟩ := intrinsicNormalCurve_hasDerivAt q₀ e b g Q hO d N m s f hf.continuous
    (hKO ht) hst
  have hRI := (contMDiff_iff_of_identity_diffeomorph Φ hΦ (by simp)).mpr hRJ
  have heR := normalGenerator_modelChange e b g Q hO d N (hKO ht) hst f hf.continuous
  refine ⟨hR, hd, ?_⟩
  calc
    _ = finiteCovariantNorm q₀ m _ hRI := (finiteCovariantNorm_congr q₀ m hRI hR heR).symm
    _ ≤ A * ‖finiteChartJetObservation d.cores m _ hRJ‖ := (ha _ hRI hRJ).1
    _ ≤ A * (C * ‖finiteChartJetObservation d.cores (m + 2) f hfJ‖) :=
      mul_le_mul_of_nonneg_left hn hA.le
    _ ≤ A * (C * (B * finiteCovariantNorm q₀ (m + 2) f hf)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hbb f hf hfJ).2 (zero_le_one.trans hC)) hA.le
    _ = _ := by ring

end HeatParametrix
