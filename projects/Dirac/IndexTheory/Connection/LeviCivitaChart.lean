import DifferentialGeometry.Geometry.Connection.LeviCivita.AlongCurve
import DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Koszul
import DifferentialGeometry.Geometry.Curvature.Coordinates.ChristoffelContraction
import DifferentialGeometry.Geometry.Connection.ConnectionForm.Curvature
import Batteries.Tactic.OpenPrivate

/-!
# Levi–Civita curvature in chart coefficients

The coefficients below are formed from the actual Levi–Civita connection.
Their curvature is the canonical Riemann operator, with the convention
`R(X,Y) = ∇X∇Y - ∇Y∇X - ∇[X,Y]`.
-/

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic

open private chartConnectionBilin chartConnectionBilin_apply
  from DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Koszul

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local instance : NormedAddCommGroup (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

local instance : NormedSpace ℝ (E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E)

local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedAddCommGroup (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) :=
  ContinuousLinearMap.toNormedSpace (𝕜 := ℝ) (𝕜₂ := ℝ) (σ₁₂ := RingHom.id ℝ)
    (E := E) (F := E →L[ℝ] E)

private theorem chartConnectionBilin_differentiableAt
    (g : SmoothRiemannianMetric I M) (a : M) {z : E}
    (hz : z ∈ interior (extChartAt I a).target) :
    DifferentiableAt ℝ (chartConnectionBilin g a) z := by
  unfold chartConnectionBilin
  refine DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ => ?_
  have hsum : DifferentiableAt ℝ (fun y => ∑ k : Fin (Module.finrank ℝ E),
      chartChristoffel g a i j k y • chartModelBasis E k) z := by
    refine DifferentiableAt.fun_sum fun k _ => ?_
    exact (((chartChristoffel_contDiffOn_interior g a i j k).contDiffAt
      (isOpen_interior.mem_nhds hz)).differentiableAt (by simp)).smul_const _
  exact (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] E) (chartCoordCLM E i)).differentiableAt.comp z
    ((ContinuousLinearMap.smulRightL ℝ E E (chartCoordCLM E j)).differentiableAt.comp z hsum)

private theorem chartConnectionBilin_fderiv_apply
    (g : SmoothRiemannianMetric I M) (a : M) {z : E}
    (hz : z ∈ interior (extChartAt I a).target) (X Y Z : E) :
    fderiv ℝ (chartConnectionBilin g a) z X Y Z =
      fderiv ℝ (chartChristoffelContraction g a Y Z) z X := by
  have hA := chartConnectionBilin_differentiableAt g a hz
  have hd := ((hA.hasFDerivAt.clm_apply (hasFDerivAt_const Y z)).clm_apply
    (hasFDerivAt_const Z z)).fderiv
  have hf : (fun y => chartConnectionBilin g a y Y Z) =
      chartChristoffelContraction g a Y Z := funext fun y => chartConnectionBilin_apply g a y Y Z
  rw [hf] at hd
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, zero_add, add_zero] using (congrArg (fun L => L X) hd).symm

private theorem connectionFormCurvature_chartConnectionBilin [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (a : M) (X Y Z : E) :
    connectionFormCurvature (chartConnectionBilin g a) (extChartAt I a a) X Y Z =
      centeredChartTangentEquiv (I := I) a
        (chartRiemannCLM g a ((centeredChartTangentEquiv (I := I) a).symm X)
          ((centeredChartTangentEquiv (I := I) a).symm Y)
          ((centeredChartTangentEquiv (I := I) a).symm Z)) := by
  have ha : extChartAt I a a ∈ interior (extChartAt I a).target := by
    rw [(isOpen_extChartAt_target a).interior_eq]
    exact mem_extChartAt_target a
  rw [chartRiemannCLM_model_eq_contractions, connectionFormCurvature,
    chartConnectionBilin_fderiv_apply g a ha X Y Z,
    chartConnectionBilin_fderiv_apply g a ha Y X Z]
  simp only [chartConnectionBilin_apply]
  rw [show chartChristoffelContraction g a Y Z = chartChristoffelContraction g a Z Y from
      funext fun z => chartChristoffelContraction_symm g a Y Z z,
    show chartChristoffelContraction g a X Z = chartChristoffelContraction g a Z X from
      funext fun z => chartChristoffelContraction_symm g a X Z z]


/-- The actual Levi–Civita connection form, expressed in a tangent chart. -/
def leviCivitaConnectionFormInChart (g : SmoothRiemannianMetric I M) (a : M)
    (z : E) : E →L[ℝ] E →L[ℝ] E :=
  ((LeviCivita g).connectionForm (trivializationAt E (TangentSpace I) a)
    ((extChartAt I a).symm z)).comp (trivFromE (I := I) a ((extChartAt I a).symm z))

variable [I.Boundaryless] [T2Space M]

/-- The chart connection coefficients equal the metric Christoffel contraction. -/
theorem leviCivitaConnectionFormInChart_apply
    (g : SmoothRiemannianMetric I M) (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) (X u : E) :
    leviCivitaConnectionFormInChart g a z X u =
      DifferentialGeometry.Geometry.Riemannian.Geodesic.chartChristoffelContraction
        g a X u z := by
  have hgood : (extChartAt I a).symm z ∈ chartLeviCivitaGoodSet (I := I) a := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt I a).map_target hz
  have he := chartLeviCivitaGoodSet_mem_baseSet hgood
  simp only [leviCivitaConnectionFormInChart, ContinuousLinearMap.comp_apply,
    connectionForm_leviCivita_apply g a hgood,
    trivToE_trivFromE (I := I) a he, (extChartAt I a).right_inv hz]

private theorem leviCivitaConnectionFormInChart_eventuallyEq
    (g : SmoothRiemannianMetric I M) (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) :
    leviCivitaConnectionFormInChart g a =ᶠ[𝓝 z] chartConnectionBilin g a := by
  filter_upwards [(isOpen_extChartAt_target a).mem_nhds hz] with y hy
  ext X u
  exact (leviCivitaConnectionFormInChart_apply g a hy X u).trans
    (chartConnectionBilin_apply g a y X u).symm

/-- Differentiability of the actual chart connection is produced from the metric. -/
theorem leviCivitaConnectionFormInChart_differentiableAt
    (g : SmoothRiemannianMetric I M) (a : M) {z : E}
    (hz : z ∈ (extChartAt I a).target) :
    DifferentiableAt ℝ (leviCivitaConnectionFormInChart g a) z :=
  (chartConnectionBilin_differentiableAt g a
    (by rwa [(isOpen_extChartAt_target a).interior_eq])).congr_of_eventuallyEq
      (leviCivitaConnectionFormInChart_eventuallyEq g a hz)

/-- The Cartan curvature formula for the actual Levi–Civita chart connection. -/
theorem leviCivitaConnectionFormInChart_curvature
    (g : SmoothRiemannianMetric I M) (a : M) (X Y u : E) :
    connectionFormCurvature (leviCivitaConnectionFormInChart g a)
        (extChartAt I a a) X Y u =
      centeredChartTangentEquiv (I := I) a
        (riemannOp (cov := LeviCivita g) a
          ((centeredChartTangentEquiv (I := I) a).symm X)
          ((centeredChartTangentEquiv (I := I) a).symm Y)
          ((centeredChartTangentEquiv (I := I) a).symm u)) := by
  have he := leviCivitaConnectionFormInChart_eventuallyEq g a (mem_extChartAt_target a)
  have hc : connectionFormCurvature (leviCivitaConnectionFormInChart g a)
      (extChartAt I a a) X Y u =
      connectionFormCurvature (chartConnectionBilin g a) (extChartAt I a a) X Y u := by
    simp only [connectionFormCurvature, he.fderiv_eq, he.self_of_nhds]
  rw [hc, connectionFormCurvature_chartConnectionBilin,
    riemannOp_eq_chartRiemannCLM_apply]

end DifferentialGeometry.Geometry.Connection
