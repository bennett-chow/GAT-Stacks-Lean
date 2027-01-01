/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.IntrinsicParametrixOperators
import RicciFlow.Geometry.Manifold.FiniteScalarModelCurve
import RicciFlow.Analysis.Heat.Evolving.NormalInitialGenerator

/-!
# Actual parametrix curves in the intrinsic Cm function space

The positive-gap curve and its identity extension at zero consist of
actual original Cm functions. Their observations are exactly the retained
curves already used to prove the parametrix time-generator formulas.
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

/-- The actual parametrix curve of original finite scalar functions. -/
def intrinsicNormalCurve (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (s : ℝ) (f : M → ℝ) (hf : Continuous f) :
    ℝ → IntrinsicScalarSpace q₀ m :=
  originalScalarModelCurve q₀ e m (O ∩ Ioi s)
    (fun t => normalParametrixOperator (fun r => modelChangeMetric e (g r))
      d.coefficients d.domain d.radius N s t f)
    ((d.contMDiffOn_operator_fixed_earlier b _ Q hO N s f hf).of_le (by simp))

/-- Observing the actual intrinsic curve gives precisely the retained
chart curve, at every time including the common off-domain zero values. -/
theorem modelObservation_intrinsicNormalCurve
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (s : ℝ) (f : M → ℝ) (hf : Continuous f) (t : ℝ) :
    modelObservationCLM q₀ e m d.cores d.cover
      (intrinsicNormalCurve q₀ e b g Q hO d N m s f hf t) =
      d.operatorChartJetCurve b (fun r => modelChangeMetric e (g r)) Q hO N m s f hf t :=
  modelObservation_originalScalarModelCurve q₀ e m d.cores d.cover _ _ _ t

/-- Positive-gap values retain the original integral, original metric and
original earlier-time volume at every spatial point. -/
theorem intrinsicNormalCurve_apply (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (s : ℝ) (f : M → ℝ) (hf : Continuous f)
    {t : ℝ} (ht : t ∈ O) (hst : s < t) (x : M) :
    intrinsicNormalCurve q₀ e b g Q hO d N m s f hf t x =
      intrinsicNormalOperator g d.coefficients d.domain d.radius N s t f x := by
  unfold intrinsicNormalCurve
  exact (originalScalarModelCurve_apply q₀ e m (O ∩ Ioi s) _ _
    (show t ∈ O ∩ Ioi s from ⟨ht, hst⟩) x).trans
    (congrFun (normalParametrixOperator_modelChange e g d.coefficients d.domain
      d.radius N s t f) x)

/-- The actual intrinsic identity extension at zero time gap. -/
def intrinsicInitialCurve (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (s : ℝ) (f : IntrinsicScalarSpace q₀ m) :
    ℝ → IntrinsicScalarSpace q₀ m :=
  Function.update (fun h => intrinsicNormalCurve q₀ e b g Q hO d N m s f
    (IntrinsicScalarSpace.contMDiff q₀ m f).continuous (s + h)) 0 f

omit [FiniteDimensional ℝ E] in
/-- The extended curve equals the actual input at zero gap. -/
theorem intrinsicInitialCurve_zero (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (s : ℝ) (f : IntrinsicScalarSpace q₀ m) :
    intrinsicInitialCurve q₀ e b g Q hO d N m s f 0 = f := Function.update_self _ _ _

/-- Observation commutes with the actual identity extension, preserving
the original initial function and the same retained parametrix curve. -/
theorem modelObservation_intrinsicInitialCurve
    (q₀ : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ F)) ℝ F)
    (g : ℝ → SmoothRiemannianMetric I M) (Q : ℝ → M → ℝ)
    {O₀ O : Set ℝ} (hO : IsOpen O)
    (d : NormalParametrixAtlas b (fun t => modelChangeMetric e (g t)) Q O₀ O)
    (N m : ℕ) (s : ℝ) (f : IntrinsicScalarSpace q₀ m) (h : ℝ) :
    modelObservationCLM q₀ e m d.cores d.cover
      (intrinsicInitialCurve q₀ e b g Q hO d N m s f h) =
      d.initialChartJetCurve b (fun r => modelChangeMetric e (g r)) Q hO N m s f
        (scalarContMDiff_modelChange e m (IntrinsicScalarSpace.contMDiff q₀ m f)) h := by
  classical
  by_cases hh : h = 0
  · subst h
    rw [intrinsicInitialCurve_zero, NormalParametrixAtlas.initialChartJetCurve_zero]
    rfl
  · rw [intrinsicInitialCurve, Function.update_of_ne hh,
      NormalParametrixAtlas.initialChartJetCurve, Function.update_of_ne hh]
    exact modelObservation_intrinsicNormalCurve q₀ e b g Q hO d N m s f _ (s + h)

end HeatParametrix
