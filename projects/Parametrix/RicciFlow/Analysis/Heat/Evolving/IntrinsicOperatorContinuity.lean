/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixCurve
import RicciFlow.Analysis.Heat.Evolving.NormalOperatorContinuity

/-!
# Joint continuity of the actual intrinsic parametrix action

Both original time variables and the original Cm input vary jointly,
including the diagonal identity and the closed slab endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory ChartedSpace
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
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

/-- The actual action of the original parametrix, with identity at equal times. -/
def intrinsicExtendedOperator (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (f : IntrinsicScalarSpace q₀ m) (p : ℝ × ℝ) : IntrinsicScalarSpace q₀ m := by
  classical
  exact if p.1 = p.2 then f else
    intrinsicNormalCurve q₀ e b g Q hO d N m p.1 f
      (IntrinsicScalarSpace.contMDiff q₀ m f).continuous p.2

/-- The genuine intrinsic action is exactly the retained finite observation action. -/
theorem modelObservation_intrinsicExtendedOperator
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (f : IntrinsicScalarSpace q₀ m) (p : ℝ × ℝ) :
    modelObservationCLM q₀ e m d.cores d.cover (intrinsicExtendedOperator q₀ e b g Q hO d N m f p) =
      d.extendedOperatorChartJet b (fun r => modelChangeMetric e (g r)) Q hO N m f
        (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff q₀ m f)) p := by
  classical
  by_cases hp : p.1 = p.2
  · simp only [intrinsicExtendedOperator, NormalParametrixAtlas.extendedOperatorChartJet,
      ite_eq_left hp, modelObservationCLM_apply]
  · simp only [intrinsicExtendedOperator, NormalParametrixAtlas.extendedOperatorChartJet,
      ite_eq_right hp, modelObservation_intrinsicNormalCurve]

omit [FiniteDimensional ℝ E] in
/-- The diagonal value is the original input function. -/
theorem intrinsicExtendedOperator_diag
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (f : IntrinsicScalarSpace q₀ m) (s : ℝ) :
    intrinsicExtendedOperator q₀ e b g Q hO d N m f (s, s) = f := by
  simp only [intrinsicExtendedOperator, ite_true]

/-- Every positive-gap value is the actual original earlier-volume integral. -/
theorem intrinsicExtendedOperator_pos
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (f : IntrinsicScalarSpace q₀ m) {s t : ℝ} (ht : t ∈ O) (hst : s < t) (x : M) :
    intrinsicExtendedOperator q₀ e b g Q hO d N m f (s, t) x =
      intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f x := by
  simp only [intrinsicExtendedOperator, ite_eq_right hst.ne]
  exact intrinsicNormalCurve_apply q₀ e b g Q hO d N m s f _ ht hst x

/-- The actual original intrinsic Cm action is jointly continuous in both
time variables and in every continuously varying original Cm input family,
through the diagonal and both endpoints of the compact slab. -/
theorem continuousOn_intrinsicExtendedOperator_family
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) {O₀ O : Set ℝ}
    (hO₀ : IsOpen O₀) (hO : IsOpen O) (hOO₀ : O ⊆ O₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) {K : Set ℝ} (hK : IsCompact K) (hKO : K ⊆ O)
    {P : Type*} [TopologicalSpace P] (S : Set P)
    (f : P → IntrinsicScalarSpace q₀ m) (hf : ContinuousOn f S) :
    ContinuousOn (fun z : (ℝ × ℝ) × P =>
      intrinsicExtendedOperator q₀ e b g Q hO d N m (f z.2) z.1)
      ({p : ℝ × ℝ | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≤ p.2} ×ˢ S) := by
  let G := fun r => modelChangeMetric e (g r)
  let L := modelObservationCLM q₀ e m d.cores d.cover
  have hinput := L.continuous.comp_continuousOn hf
  have hc := d.continuousOn_extendedOperatorChartJet_family b G hO₀
    (modelChangeMetric_contMDiffOn e g O₀ hg) Q hO hOO₀ N m hK hKO S
    (fun p => (f p : M → ℝ))
    (fun p => scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff q₀ m (f p))) hinput
  have he := (modelObservationCLM_isUniformEmbedding q₀ e m d.cores d.cover).isEmbedding.isInducing
  apply he.continuousOn_iff.mpr
  apply hc.congr
  intro z _
  exact modelObservation_intrinsicExtendedOperator q₀ e b g Q hO d N m (f z.2) z.1

end HeatParametrix
