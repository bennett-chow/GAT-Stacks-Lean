/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.UnmarkedSplitting
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Algebra
import DifferentialGeometry.Geometry.Metric.Convergence.Coordinates.JetOperators
import DifferentialGeometry.Geometry.Metric.RicciSoliton.ChartEquation
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenSubtype

/-! # Spatial metric jets give the coefficients of the splitting equation

We use the fixed model basis of a Euclidean coordinate chart. The metric
and Ricci forms are the actual continuous bilinear forms. The Christoffel
action on a covector is assembled from the coordinate Christoffel symbols.
Qin's metric jet operators therefore yield all coefficient convergence from
the ordinary spatial metric convergence alone.
-/

open Set Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
noncomputable section
namespace BryantBlueprint.SphericalEnd

section Read
variable {ι E Y : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem smooth_sum_read {U : Set E} (a : ι → E → ℝ) (b : ι → Y)
    (h : ∀ i, ContDiffOn ℝ ∞ (a i) U) :
    ContDiffOn ℝ ∞ (fun x => ∑ i, a i x • b i) U :=
  ContDiffOn.sum fun i _ => (h i).smul contDiffOn_const

private theorem converges_sum_read {U : Set E} (hU : IsOpen U)
    (a : ℕ → ι → E → ℝ) (a₀ : ι → E → ℝ) (b : ι → Y)
    (ha : ∀ n i, ContDiffOn ℝ ∞ (a n i) U) (hb : ∀ i, ContDiffOn ℝ ∞ (a₀ i) U)
    (h : ∀ i, MapCInfConvergenceOnCompacts U (fun n => a n i) (a₀ i)) :
    MapCInfConvergenceOnCompacts U (fun n x => ∑ i, a n i x • b i)
      (fun x => ∑ i, a₀ i x • b i) := by
  let read := fun z : ι → ℝ => ∑ i, z i • b i
  have hs : ContDiff ℝ ∞ read := ContDiff.sum fun i _ =>
    (contDiff_apply ℝ ℝ i).smul contDiff_const
  let v := fun (n : ℕ) (x : E) (i : ι) => a n i x
  let v₀ := fun (x : E) (i : ι) => a₀ i x
  have hcoef : MapCInfConvergenceOnCompacts U v v₀ := mapCInfConvergence_pi
    (v := fun i n => a n i) (vinf := a₀) hU h (fun i n => ha n i) hb
  change MapCInfConvergenceOnCompacts U (fun n x => read (v n x)) (fun x => read (v₀ x))
  exact MapCInfConvergenceOnCompacts.comp_of_finiteDimensional
    (B := v) (Binf := v₀) (A := fun _ => read) (Ainf := read) (V := Set.univ)
    hU isOpen_univ hcoef (mapCInfConvergence_const read)
    (fun n => contDiffOn_pi.mpr (ha n)) (contDiffOn_pi.mpr hb)
    (fun _ => hs.contDiffOn) hs.contDiffOn (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
end Read

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "IE" => 𝓘(ℝ, E)
local notation "Idx" => Fin (Module.finrank ℝ E)
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance

private def elementaryForm (s : Idx × Idx) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((chartModelBasis E).coord s.1).toContinuousLinearMap.smulRight
    ((chartModelBasis E).coord s.2).toContinuousLinearMap

private def elementaryConnection (s : Idx × Idx × Idx) :
    (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ ((chartModelBasis E) s.2.2)).smulRight
    (elementaryForm (s.1, s.2.1))

/-- Christoffel action `ω ↦ ((X,Y) ↦ ω(Γ(X,Y)))` in the vector-space coordinates. -/
def coordinateConnection (G : SmoothRiemannianMetric IE E) (x : E) :
    (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ s : Idx × Idx × Idx, chartChristoffel G 0 s.1 s.2.1 s.2.2 x • elementaryConnection s

private theorem form_expansion (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ∑ s : Idx × Idx, B ((chartModelBasis E) s.1) ((chartModelBasis E) s.2) •
      elementaryForm s = B := by
  classical
  apply ContinuousLinearMap.coe_injective
  apply (chartModelBasis E).ext
  intro i
  apply ContinuousLinearMap.coe_injective
  apply (chartModelBasis E).ext
  intro j
  change (∑ s : Idx × Idx, _ • elementaryForm s) ((chartModelBasis E) i) ((chartModelBasis E) j) = _
  simp [-chartModelBasis_apply, Fintype.sum_prod_type, elementaryForm, sum_apply,
    smul_apply, smul_eq_mul,
    Module.Basis.coord_apply, Finsupp.single_apply, mul_ite]

private theorem connection_basis (G : SmoothRiemannianMetric IE E) (x : E)
    (v : E →L[ℝ] ℝ) (i j : Idx) :
    coordinateConnection G x v ((chartModelBasis E) i) ((chartModelBasis E) j) =
      ∑ k, chartChristoffel G 0 i j k x * v ((chartModelBasis E) k) := by
  classical
  simp [-chartModelBasis_apply, -chartChristoffel_def, coordinateConnection, elementaryConnection,
    elementaryForm, Fintype.sum_prod_type, sum_apply,
    smul_apply, smul_eq_mul, Module.Basis.coord_apply, Finsupp.single_apply, mul_ite]

private theorem gram_basis (G : SmoothRiemannianMetric IE E) (x : E) (i j : Idx) :
    chartGramOnE G 0 i j x = G.inner x ((chartModelBasis E) i) ((chartModelBasis E) j) := by
  rw [chartGramOnE_def, chartGramMatrix_apply]
  simp only [chartBasisVecFiber, TangentBundle.symmL_model_space]
  rfl

private theorem ricci_basis (G : SmoothRiemannianMetric IE E) (x : E) (i j : Idx) :
    chartRicciTensor G 0 i j x =
      ricciTensor G x ((chartModelBasis E) i) ((chartModelBasis E) j) := by
  have hx : x ∈ chartLeviCivitaGoodSet (I := IE) (0 : E) := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    simp
  have h := ricciTensor_chartBasisVec_alpha_eq G 0 i j hx
  simp only [chartBasisVecFiber, TangentBundle.symmL_model_space] at h
  exact h.symm

/-- Ordinary second derivative equals metric Hessian plus the Christoffel term
on the true coordinate model, for an arbitrary smooth metric. -/
theorem second_derivative_eq_hessian_plus_connection (G : SmoothRiemannianMetric IE E) (u : E → ℝ)
    {x : E} (hu : ContDiffAt ℝ ∞ u x) (i j : Idx) :
    fderiv ℝ (fderiv ℝ u) x ((chartModelBasis E) i) ((chartModelBasis E) j) =
      hessFun G u x ((chartModelBasis E) i) ((chartModelBasis E) j) +
      coordinateConnection G x (fderiv ℝ u x) ((chartModelBasis E) i) ((chartModelBasis E) j) := by
  have hess := hessFun_basis_apply G u x i j
  rw [centeredChartTangentBasis_apply, centeredChartTangentBasis_apply,
    centeredChartTangentEquiv_symm_apply, centeredChartTangentEquiv_symm_apply] at hess
  rw [chartHessianTensor_def] at hess
  have hdu := (hu.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have hsecond : chartIteratedPartialDeriv (I := IE) x u i j (extChartAt IE x x) =
      fderiv ℝ (fderiv ℝ u) x ((chartModelBasis E) i) ((chartModelBasis E) j) := by
    change fderiv ℝ (fun y => fderiv ℝ u y ((chartModelBasis E) j)) x ((chartModelBasis E) i) = _
    rw [fderiv_clm_apply hdu (differentiableAt_const _)]
    simp [ContinuousLinearMap.flip_apply]
  rw [hsecond] at hess
  rw [connection_basis]
  rw [hess]
  apply Eq.symm
  convert sub_add_cancel _ _ using 2
  apply Finset.sum_congr rfl
  intro k _
  congr 1


/-- The Ricci form in self-model coordinates, in a fixed Banach space. -/
def coordinateRicci (G : SmoothRiemannianMetric IE E) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ricciTensor G x

/-- The metric form in self-model coordinates, in a fixed Banach space. -/
def coordinateInner (G : SmoothRiemannianMetric IE E) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  G.inner x

private theorem ricci_form_expansion (G : SmoothRiemannianMetric IE E) (x : E) :
    ∑ s : Idx × Idx, chartRicciTensor G 0 s.1 s.2 x • elementaryForm s = coordinateRicci G x := by
  simp_rw [ricci_basis]
  exact form_expansion _

private theorem gram_form_expansion (G : SmoothRiemannianMetric IE E) (x : E) :
    ∑ s : Idx × Idx, chartGramOnE G 0 s.1 s.2 x • elementaryForm s = coordinateInner G x := by
  simp_rw [gram_basis]
  exact form_expansion _

private theorem component_smooth_ricci (G : SmoothRiemannianMetric IE E) (i j : Idx) :
    ContDiff ℝ ∞ (chartRicciTensor G 0 i j) := by
  apply contDiffOn_univ.mp
  exact (chartRicciTensor_contDiffOn_interior G 0 i j).mono (by simp)

private theorem component_smooth_christoffel (G : SmoothRiemannianMetric IE E) (i j k : Idx) :
    ContDiff ℝ ∞ (chartChristoffel G 0 i j k) := by
  apply contDiffOn_univ.mp
  exact (chartChristoffel_contDiffOn_interior G 0 i j k).mono (by simp)

private theorem component_smooth_gram (G : SmoothRiemannianMetric IE E) (i j : Idx) :
    ContDiff ℝ ∞ (chartGramOnE G 0 i j) := by
  apply contDiffOn_univ.mp
  exact (chartGramOnE_contDiffOn G 0 i j).mono (by simp)

private theorem component_smooth_inv (G : SmoothRiemannianMetric IE E) (i j : Idx) :
    ContDiff ℝ ∞ (chartInvGramOnE G 0 i j) := by
  apply contDiffOn_univ.mp
  exact (Operator.chartInvGramOnE_contDiffOn G 0 i j).mono (by simp)

/-- Smooth coefficient fields in the fixed vector-space coordinates. -/
theorem coordinate_metric_fields_smooth (G : SmoothRiemannianMetric IE E) :
    ContDiff ℝ ∞ (coordinateInner G) ∧
      ContDiff ℝ ∞ (coordinateRicci G) ∧
      ContDiff ℝ ∞ (coordinateConnection G) := by
  constructor
  · apply contDiffOn_univ.mp
    simp_rw [show ∀ H : SmoothRiemannianMetric IE E, coordinateInner H = _ from
      fun H => funext fun x => (gram_form_expansion H x).symm]
    exact smooth_sum_read _ _ (fun s => (component_smooth_gram G s.1 s.2).contDiffOn)
  constructor
  · apply contDiffOn_univ.mp
    simp_rw [show ∀ H : SmoothRiemannianMetric IE E, coordinateRicci H = _ from
      fun H => funext fun x => (ricci_form_expansion H x).symm]
    exact smooth_sum_read _ _ (fun s => (component_smooth_ricci G s.1 s.2).contDiffOn)
  · apply contDiffOn_univ.mp
    exact smooth_sum_read _ _ (fun s =>
      (component_smooth_christoffel G s.1 s.2.1 s.2.2).contDiffOn)

private theorem scalar_coordinate_trace (G : SmoothRiemannianMetric IE E) (x : E) :
    metricScalarAt G x =
      ∑ i : Idx, ∑ j : Idx, chartInvGramOnE G 0 i j x * chartRicciTensor G 0 i j x := by
  have hx : x ∈ chartLeviCivitaGoodSet (I := IE) (0 : E) := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    simp
  rw [DifferentialGeometry.PDE.RicciFlow.metricScalar_chartTrace_eq G 0 hx]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ricciTensor_chartBasisVec_alpha_eq G 0 i j hx]
  rfl

/-- All four coefficient limits used in the soliton splitting equation follow
from smooth convergence of the metric Gram matrix in the same spatial chart. -/
theorem coordinate_metric_fields_converge (G : ℕ → SmoothRiemannianMetric IE E)
    (G₀ : SmoothRiemannianMetric IE E) {U : Set E} (hU : IsOpen U)
    (hg : ∀ i j : Idx, MapCInfConvergenceOnCompacts U
      (fun n => chartGramOnE (G n) 0 i j) (chartGramOnE G₀ 0 i j)) :
    MapCInfConvergenceOnCompacts U (fun n => coordinateInner (G n)) (coordinateInner G₀) ∧
    MapCInfConvergenceOnCompacts U (fun n => coordinateRicci (G n)) (coordinateRicci G₀) ∧
    MapCInfConvergenceOnCompacts U (fun n => metricScalarAt (G n)) (metricScalarAt G₀) ∧
    MapCInfConvergenceOnCompacts U (fun n => coordinateConnection (G n))
      (coordinateConnection G₀) := by
  have htarget : U ⊆ (extChartAt IE (0 : E)).target := by simp
  have hr := mapCInfConvergence_chartRicci_of_gram G G₀ 0 hU htarget hg
  have hc := mapCInfConvergence_chartChristoffel_of_gram G G₀ 0 hU htarget hg
  have hi := mapCInfConvergence_chartInvGram_of_gram G G₀ 0 hU htarget hg
  constructor
  · simp_rw [show ∀ H : SmoothRiemannianMetric IE E, coordinateInner H = _ from
      fun H => funext fun x => (gram_form_expansion H x).symm]
    exact converges_sum_read hU _ _ _ (fun n s => (component_smooth_gram (G n) s.1 s.2).contDiffOn)
      (fun s => (component_smooth_gram G₀ s.1 s.2).contDiffOn) (fun s => hg s.1 s.2)
  constructor
  · simp_rw [show ∀ H : SmoothRiemannianMetric IE E, coordinateRicci H = _ from
      fun H => funext fun x => (ricci_form_expansion H x).symm]
    exact converges_sum_read hU _ _ _ (fun n s => (component_smooth_ricci (G n) s.1 s.2).contDiffOn)
      (fun s => (component_smooth_ricci G₀ s.1 s.2).contDiffOn) (fun s => hr s.1 s.2)
  constructor
  · have mulconv (i j : Idx) := mapCInfConvergence_mul hU (hi i j) (hr i j)
      (fun n => (component_smooth_inv (G n) i j).contDiffOn)
      (component_smooth_inv G₀ i j).contDiffOn
      (fun n => (component_smooth_ricci (G n) i j).contDiffOn)
      (component_smooth_ricci G₀ i j).contDiffOn
    have cd (H : SmoothRiemannianMetric IE E) (i j : Idx) :=
      (component_smooth_inv H i j).mul (component_smooth_ricci H i j)
    simp_rw [funext (scalar_coordinate_trace _)]
    exact MapCInfConvergenceOnCompacts.sum Finset.univ (fun i =>
      MapCInfConvergenceOnCompacts.sum Finset.univ (fun j => mulconv i j)
        (fun j n => cd (G n) i j) (fun j => cd G₀ i j))
      (fun i n => ContDiff.sum fun j _ => cd (G n) i j)
      (fun i => ContDiff.sum fun j _ => cd G₀ i j)
  · exact converges_sum_read hU _ _ _ (fun n s =>
      (component_smooth_christoffel (G n) s.1 s.2.1 s.2.2).contDiffOn)
      (fun s => (component_smooth_christoffel G₀ s.1 s.2.1 s.2.2).contDiffOn)
      (fun s => hc s.1 s.2.1 s.2.2)

end BryantBlueprint.SphericalEnd
