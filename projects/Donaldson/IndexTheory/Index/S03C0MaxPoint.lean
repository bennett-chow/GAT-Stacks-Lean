import IndexTheory.Index.S03SupNorm
import IndexTheory.Index.SmoothSWSpinorCoercivity4
import IndexTheory.Geometry.EulerDensity4
import Mathlib.Tactic.Linter

/-!
# S03 C⁰: the maximum-point input (N1, A2a) and the smooth sup inequality

* `MaxPointInput C g q` (named, NOT proved here; it belongs to Ayush, request A2a): for every
  Codex spin-c connection `A` with smooth frame data (`SpinCFrameRegularity4 A g q`), every
  smooth positive spinor `s` and every maximum point `x₀` of `x ↦ ‖s x‖`,
  `0 ≤ Re ⟪∇_A*∇_A s (x₀), s x₀⟫`, where `∇*∇ = positiveConnectionLaplacian A g` is Codex's
  negative metric trace of the covariant Hessian. `AllMaxPointInput` quantifies it over every
  closed simply connected smooth 4-manifold, every metric, spin-c cocycle and coframe, in the
  shape of `FiveInputsHeadline.AllS03ZeroInput`.
* `smooth_sup_inequality` (proved from `MaxPointInput`): for every smooth real one-form `α` and
  every smooth positive spinor `s`, with `D±` the perturbed smooth Dirac operators of
  `perturbedGeometricForms α`, `r = q(s) - F⁺_α` Codex's smooth residual and `S` a scalar
  lower bound (`-S ≤ scal/4`),
  `(sup|s|)² ≤ 2 sup|D⁻D⁺s| · sup|s| + (2S+1)² + 2 (sup|r|)²`.
  The proof evaluates Codex's `pointwise_residual_bound` and the Weitzenböck identity
  `perturbed_square_eq_laplacian_add_potential` at a maximum point of `|s|`.
-/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.S03C0
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open Spin4 Spin4.VariationWeitzenbock4 Spin4.BundleConnectionLaplacian4
open MetricComplexTwoForm4 SmoothSWSpinorCoercivity4 PerturbedSpinorEnergy4
open Spin4.QuadraticSmoothSection4 DeterminantCurvatureVariation4 SmoothDPlus4
open HermitianSectionL2
open scoped Manifold ContDiff Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
private local instance : NormedAddCommGroup C6 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℂ (Fin 6)))
private local instance : InnerProductSpace ℂ C6 :=
  inferInstanceAs (InnerProductSpace ℂ (EuclideanSpace ℂ (Fin 6)))

section Input
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*}

/-- **(N1, A2a) The maximum-point inequality**, for Codex's spin-c connections and smooth
positive spinors (named input; not proved here). At a maximum point of `‖s ·‖`, the real part of
the pairing of Codex's connection Laplacian (`positiveConnectionLaplacian`, the negative metric
trace of the covariant Hessian, so `∇*∇ ≥ 0`) with `s` is nonnegative. -/
def MaxPointInput (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, MetricTangentCoframe g x) : Prop :=
  ∀ (A : SpinCConnectionForms4 C), SpinCFrameRegularity4 A g q →
    ∀ (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x₀ : M),
      IsMaxOn (fun x => ‖s x‖) Set.univ x₀ →
        0 ≤ (inner ℂ (positiveConnectionLaplacian A g s x₀) (s x₀)).re

end Input

local notation "I₄" => 𝓘(ℝ, Euclidean4)

/-- `MaxPointInput` on every closed simply connected smooth 4-manifold, for every metric, spin-c
cocycle and coframe (the quantifier shape of `FiveInputsHeadline.AllS03ZeroInput`). -/
def AllMaxPointInput : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace Euclidean4 X]
    [IsManifold I₄ ∞ X] [SimplyConnectedSpace X]
    (g : SmoothRiemannianMetric I₄ X) (ι : Type) (C : SpinCCocycle4 I₄ X ι)
    (q : ι → ∀ x : X, MetricTangentCoframe g x), MaxPointInput C g q

section Smooth
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M) (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
private local instance exteriorFiberNormed : ∀ x, NormedAddCommGroup ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberNormedAddCommGroup C x
private local instance exteriorFiberInner : ∀ x, InnerProductSpace ℂ ((complexCore C).Fiber x) :=
  fun x => MetricComplexTwoForm4.fiberInnerProductSpace C x
private local instance positiveFiberScalarTower : ∀ x, IsScalarTower ℝ ℂ (C.positiveCore.Fiber x) :=
  fun _ => inferInstanceAs (IsScalarTower ℝ ℂ positiveSpinors)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The perturbed smooth positive Dirac operator of `perturbedGeometricForms α`. -/
abbrev diracPlus (α : SmoothRealOneForm (I := I) (M := M)) :=
  WeakDirac4.positiveTestOperator (perturbedGeometricForms g q hm hq α) g q hm
    (perturbedGeometricForms_regularity g q hm hq α)

/-- The perturbed smooth negative Dirac operator of `perturbedGeometricForms α`. -/
abbrev diracMinus (α : SmoothRealOneForm (I := I) (M := M)) :=
  WeakDirac4.negativeTestOperator (perturbedGeometricForms g q hm hq α) g q hm
    (perturbedGeometricForms_regularity g q hm hq α)

/-- Scalar algebra at the maximum point. -/
private theorem max_point_algebra (m p lap d c r R D : ℝ) (hlap : 0 ≤ lap)
    (hres : m ^ 2 ≤ 2 * p + c + 2 * r ^ 2) (hsplit : d = lap + p) (hd : d ≤ D * m)
    (hr0 : 0 ≤ r) (hr : r ≤ R) :
    m ^ 2 ≤ 2 * D * m + c + 2 * R ^ 2 := by
  have hrR : r ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hr0 hr 2
  nlinarith

/-- **The smooth sup inequality** from the maximum-point input: for every smooth real one-form
`α` and smooth positive spinor `s`,
`(sup|s|)² ≤ 2 sup|D⁻_α D⁺_α s| · sup|s| + (2S+1)² + 2 (sup|q(s) - F⁺_α|)²`. -/
theorem smooth_sup_inequality (hmax : MaxPointInput C g q) (S : ℝ)
    (hS : ∀ x, -S ≤ metricScalarAt g x / 4) (α : SmoothRealOneForm (I := I) (M := M))
    (s : PositiveSmoothL2 C g) :
    (⨆ x, ‖toSection I (riemannianVolumeMeasure I M g) s x‖) ^ 2 ≤
      2 * (⨆ x, ‖toSection I (riemannianVolumeMeasure I M g)
          (diracMinus g q hm hq α (diracPlus g q hm hq α s)) x‖) *
        (⨆ x, ‖toSection I (riemannianVolumeMeasure I M g) s x‖) + (2 * S + 1) ^ 2 +
      2 * (⨆ x, ‖toSection I (riemannianVolumeMeasure I M g)
          (curvatureResidual g q hm hq α s) x‖) ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let s₀ := toSection I μ s
  let A := perturbedGeometricForms g q hm hq α
  have hD0 := S03Sup.iSup_norm_nonneg I g (diracMinus g q hm hq α (diracPlus g q hm hq α s))
  have hR0 := S03Sup.iSup_norm_nonneg I g (curvatureResidual g q hm hq α s)
  have hs0 := S03Sup.iSup_norm_nonneg I g s
  rcases isEmpty_or_nonempty M with hM | hM
  · have hz : (⨆ x, ‖toSection I μ s x‖) = 0 := Real.iSup_of_isEmpty _
    change (⨆ x, ‖toSection I μ s x‖) ^ 2 ≤ _
    rw [hz]
    nlinarith
  · obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (S03Sup.continuous_norm_sec I g s).continuousOn
    have hsup : (⨆ x, ‖toSection I μ s x‖) = ‖s₀ x₀‖ :=
      le_antisymm (Real.iSup_le (fun x => hx₀ (mem_univ x)) (norm_nonneg _))
        (S03Sup.norm_le_iSup_norm I g s x₀)
    change (⨆ x, ‖toSection I μ s x‖) ^ 2 ≤
      2 * (⨆ x, ‖toSection I μ (diracMinus g q hm hq α (diracPlus g q hm hq α s)) x‖) *
        (⨆ x, ‖toSection I μ s x‖) + (2 * S + 1) ^ 2 +
      2 * (⨆ x, ‖toSection I μ (curvatureResidual g q hm hq α s) x‖) ^ 2
    rw [hsup]
    -- the residual bound at the maximum point
    have hres := pointwise_residual_bound g q hm hq α s₀ S hS x₀
    -- the Weitzenböck identity at the maximum point
    have hw := perturbed_square_eq_laplacian_add_potential g q hm hq α s₀ x₀
    have hD : toSection I μ (diracMinus g q hm hq α (diracPlus g q hm hq α s)) x₀ =
        bundleDiracMinus A g q (bundleDiracPlus A g q s₀) x₀ := rfl
    have hlap : 0 ≤ (inner ℂ (positiveConnectionLaplacian A g s₀ x₀) (s₀ x₀)).re :=
      hmax A (perturbedGeometricForms_regularity g q hm hq α) s₀ x₀ hx₀
    have hsplit : (inner ℂ (toSection I μ (diracMinus g q hm hq α
          (diracPlus g q hm hq α s)) x₀) (s₀ x₀)).re =
        (inner ℂ (positiveConnectionLaplacian A g s₀ x₀) (s₀ x₀)).re +
          (inner ℂ (potential g q hm hq α x₀ (s₀ x₀)) (s₀ x₀)).re := by
      rw [hD, hw, inner_add_left, Complex.add_re]
    have hcs : (inner ℂ (toSection I μ (diracMinus g q hm hq α
          (diracPlus g q hm hq α s)) x₀) (s₀ x₀)).re ≤
        (⨆ x, ‖toSection I μ (diracMinus g q hm hq α (diracPlus g q hm hq α s)) x‖) *
          ‖s₀ x₀‖ :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (S03Sup.norm_le_iSup_norm I g _ x₀) (norm_nonneg _)))
    have hr : ‖(show C6 from quadratic C g q hm hq s₀ x₀) -
        (show C6 from positiveCurvature g q hm hq α x₀)‖ ≤
        ⨆ x, ‖toSection I μ (curvatureResidual g q hm hq α s) x‖ :=
      S03Sup.norm_le_iSup_norm I g (curvatureResidual g q hm hq α s) x₀
    exact max_point_algebra _ _ _ _ _ _ _ _ hlap hres hsplit hcs (norm_nonneg _) hr

end Smooth

end IndexTheory.Index.S03C0
#lint- only unusedArguments simpNF checkType synTaut
