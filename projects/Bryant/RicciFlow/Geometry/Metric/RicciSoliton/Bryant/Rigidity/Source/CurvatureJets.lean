/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.CovariantJetBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.InverseJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.TensorNaturality
import DifferentialGeometry.Geometry.Connection.MetricTrace.Iterated
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace

/-! # Cartesian jets of scalar and Ricci curvature from intrinsic curvature control

The external geometric estimate concerns iterated covariant derivatives of the
Riemann tensor in its own metric. Contraction gives the Ricci and scalar estimates.
Their Cartesian realizations use local isometries to the actual normal-flow chart.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Tensor.RSTensor

namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T2Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private def scalarTensor (h : SmoothRiemannianMetric I₄ M) : Tensor0SField (I := I₄) (M := M) ∞ 0 :=
  metricTraceFirstTwoField h (metricRicci h)

private theorem scalarTensor_apply (h : SmoothRiemannianMetric I₄ M) (x : M)
    (v : Fin 0 → TangentSpace I₄ x) : scalarTensor h x v = metricScalarAt h x := by
  rw [Subsingleton.elim v Fin.elim0]
  simp only [scalarTensor, metricTraceFirstTwoField_apply, metricTraceFirstTwo0STensor_apply,
    traceFirstTwo_elim0, metricScalarAt_def]
  rfl

private theorem ricci_eval (h : SmoothRiemannianMetric I₄ M) (x : M)
    (v : Fin 2 → TangentSpace I₄ x) : metricRicci h x v = ricciTensor h x (v 0) (v 1) := by
  have he : vec2 (I := I₄) (v 0) (v 1) = v := by funext j; fin_cases j <;> rfl
  exact (congrArg (metricRicciAt h x) he.symm).trans (metricRicciAt_apply_eq_ricciTensor h x _ _)

theorem ricci_hasTensorGerms : C.HasTensorGerms (metricRicci g) := by
  intro x hx
  obtain ⟨h, U, hxU, hU, hm⟩ := exists_model_metric_eq_pullback_on_nhds g C.chart hx
  refine ⟨h, metricRicci h, U, hxU, hU, hm, ?_⟩
  intro y hy v
  change metricRicci h y v = metricRicci g (C.chart y) (fun i => mfderiv I₄ I₄ C.chart y (v i))
  have hloc (z : Cart) (hz : z ∈ U) : IsLocalDiffeomorphAt I₄ I₄ ∞ C.chart z :=
    ⟨C.chart, hU hz, fun _ _ => rfl⟩
  have hRic := BryantOrbifold.ricci_of_local_isometry h g C.chart U hloc hm y hy (v 0) (v 1)
  let v' (i : Fin 2) := mfderiv I₄ I₄ C.chart y (v i)
  exact (ricci_eval h y v).trans (hRic.trans (ricci_eval g (C.chart y) v').symm)

private theorem scalar_hasTensorGerms : C.HasTensorGerms (scalarTensor g) := by
  intro x hx
  obtain ⟨h, U, hxU, hU, hm⟩ := exists_model_metric_eq_pullback_on_nhds g C.chart hx
  refine ⟨h, scalarTensor h, U, hxU, hU, hm, ?_⟩
  intro y hy v
  change scalarTensor h y v = scalarTensor g (C.chart y) _
  exact (scalarTensor_apply h y v).trans
    ((metricScalarAt_eq_of_partialDiffeomorph_inner h g C.chart U hU hm hy).trans
      (scalarTensor_apply g (C.chart y) _).symm)

/-- Invariant control of the Riemann tensor and all its genuine covariant derivatives.
This is the intrinsic estimate used in converting the published spherical-end and
curvature estimates to the normal-flow Cartesian chart. -/
abbrev IntrinsicCurvatureBounds : Prop := C.IntrinsicCovBounds (metricRm04 g)

private theorem sqrt_size_of_bound {a b : Cart → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x, a x ≤ K * b x) (hb : PolynomialSize (fun x => √(b x))) :
    PolynomialSize (fun x => √(a x)) := by
  apply (PolynomialSize.const (√K)).of_product hb
  apply Filter.Eventually.of_forall
  intro x
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (Real.sqrt_le_sqrt (h x)).trans_eq (Real.sqrt_mul hK _)

private theorem intrinsicRicci (h : C.IntrinsicCurvatureBounds) :
    C.IntrinsicCovBounds (metricRicci g) := by
  intro k
  have he : metricRicci g = metricTraceCovariantFourField g (metricRm04 g) :=
    levi_civita_ricci_section_eq_riemann_trace g
  apply sqrt_size_of_bound (K := (Module.finrank ℝ Cart : ℝ) ^ ((2 + k) + 2))
    (by positivity) _ (h k)
  intro x
  rw [he]
  exact iterRic_normSq_le g (metricRm04 g) k (C.chart x)

private theorem intrinsicScalar (h : C.IntrinsicCovBounds (metricRicci g)) :
    C.IntrinsicCovBounds (scalarTensor g) := by
  intro k
  apply sqrt_size_of_bound (K := (Module.finrank ℝ Cart : ℝ) ^ ((0 + k) + 2))
    (by positivity) _ (h k)
  intro x
  exact iterCov_metricTrace_normSq_le g (metricRicci g) k (C.chart x)

private theorem ricci_covar_zero (v w : Cart) :
    C.covComponent (metricRicci g) 0 (vec2 (I := I₄) (x := (0 : Cart)) v w) = C.chartRicci v w := by
  funext x
  exact ricci_eval g (C.chart x) _

private theorem scalar_covar_zero :
    C.covComponent (scalarTensor g) 0 Fin.elim0 = fun x => metricScalarAt g (C.chart x) := by
  funext x
  exact scalarTensor_apply g (C.chart x) _

theorem chartRicci_smoothAt (v w : Cart) {x : Cart} (hx : x ∈ C.chart.source) :
    ContDiffAt ℝ ∞ (C.chartRicci v w) x := by
  rw [← C.ricci_covar_zero]
  exact C.covComponent_smooth C.ricci_hasTensorGerms 0 _ hx

theorem chartRicci_smoothOn (v w : Cart) : ContDiffOn ℝ ∞ (C.chartRicci v w) C.chart.source :=
  fun _ hx => (C.chartRicci_smoothAt v w hx).contDiffWithinAt

/-- The `n`th coordinate Ricci jets and the `(n+1)`st coordinate scalar jets follow from
Gram jets only through `n`, together with polynomial zeroth-order inverse ellipticity.
The first scalar derivative introduces no Christoffel coefficient. -/
theorem curvature_jetBounds (hcurv : C.IntrinsicCurvatureBounds) (n : ℕ)
    (hG : JetBoundAlong id n C.gram) (hp : PolynomialSize (fun x => (C.gram x).inverse)) :
    (∀ v w, JetBoundAlong id n (C.chartRicci v w)) ∧
      JetBoundAlong id (n + 1) (fun x => metricScalarAt g (C.chart x)) := by
  have hs := (tendsto_comap.eventually_gt_atTop C.start).mono fun x hx =>
    And.intro (C.gram_smooth.contDiffAt (C.chart.open_source.mem_nhds ((C.source_iff x).mpr hx)))
      (C.gram_invertible ((C.source_iff x).mpr hx))
  have hi := hG.inverseGram hs hp
  have hRic := C.intrinsicRicci hcurv
  constructor
  · intro v w
    rw [← C.ricci_covar_zero]
    exact C.jetBound_covComponent C.ricci_hasTensorGerms hRic n hG hi 0 _
  · rw [← C.scalar_covar_zero]
    exact C.jetBound_scalarComponent C.scalar_hasTensorGerms (C.intrinsicScalar hRic) n hG hi

end BryantBlueprint.NormalEndChart
