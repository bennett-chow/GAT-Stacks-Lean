/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Canonical Laplacian trace for actual local C2 inputs

The proof uses actual C1 gradient regularity, metric compatibility, and the
actual coordinate-frame connection formula. No smooth replacement is used.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `laplacian_eq_chart_hessian_trace_of_contMDiffOn_two`
from `laplacian_eq_chart_hessian_trace` in `Geometry/Connection/ChartBridge/Scalar/Laplacian.lean`.
Changes: smoothness of class `C²` on an open set in place of `C^∞`.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor0SBundle
namespace DifferentialGeometry.Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem first_chart_derivative
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U) (α : M)
    (j : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) (hxU : x ∈ U) :
    mvfderiv I f x (chartBasisVecFiber (I := I) α j x) =
      partialDeriv j (scalarOnE (I := I) α f) (extChartAt I α x) := by
  exact mfderiv_chartBasisVecFiber_of_mdifferentiableAt α
    ((hf.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by decide))
    (chartLeviCivitaGoodSet_mem_chartAt_source hx)
    (chartLeviCivitaGoodSet_extChartAt_mem_interior hx) j

private theorem second_chart_derivative
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) (hxU : x ∈ U) :
    mvfderiv I (fun b => mvfderiv I f b (chartBasisVecFiber (I := I) α j b)) x
      (chartBasisVecFiber (I := I) α i x) =
        chartIteratedPartialDeriv (I := I) α f i j (extChartAt I α x) := by
  classical
  have hev : (fun b => mvfderiv I f b (chartBasisVecFiber (I := I) α j b)) =ᶠ[𝓝 x]
      (fun b => partialDeriv j (scalarOnE (I := I) α f) (extChartAt I α b)) := by
    filter_upwards [(chartLeviCivitaGoodSet_isOpen (I := I) α).mem_nhds hx,
      hU.mem_nhds hxU] with b hb hbU
    exact first_chart_derivative hU hf α j hb hbU
  have hxchart := chartLeviCivitaGoodSet_mem_chartAt_source hx
  have hxint := chartLeviCivitaGoodSet_extChartAt_mem_interior hx
  have hxsrc : x ∈ (extChartAt I α).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have htarget : (extChartAt I α).target ∈ 𝓝 (extChartAt I α x) :=
    Filter.mem_of_superset (isOpen_interior.mem_nhds hxint) interior_subset
  have hsymm : ContMDiffAt 𝓘(ℝ, E) I 2 (extChartAt I α).symm
      (extChartAt I α x) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := 2) α).contMDiffAt htarget
  have hscalar : ContDiffAt ℝ 2 (scalarOnE (I := I) α f) (extChartAt I α x) := by
    have hat := hf.contMDiffAt (hU.mem_nhds hxU)
    have hat' : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f ((extChartAt I α).symm (extChartAt I α x)) := by
      rwa [(extChartAt I α).left_inv hxsrc]
    exact (hat'.comp _ hsymm).contDiffAt
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ (scalarOnE (I := I) α f))
      (extChartAt I α x) := hscalar.fderiv_right (by decide)
  have hPD : ContDiffAt ℝ 1 (partialDeriv j (scalarOnE (I := I) α f))
      (extChartAt I α x) :=
    (ContinuousLinearMap.apply ℝ ℝ (chartModelBasis E j)).contDiff.contDiffAt.comp _ hfd
  let a : M → ℝ := fun b => partialDeriv j (scalarOnE (I := I) α f) (extChartAt I α b)
  have hPDm : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ)
      (partialDeriv j (scalarOnE (I := I) α f)) (extChartAt I α x) := by
    rw [mdifferentiableAt_iff_differentiableAt]
    exact hPD.differentiableAt (by decide)
  have ha : MDifferentiableAt I 𝓘(ℝ, ℝ) a x :=
    hPDm.comp x (mdifferentiableAt_extChartAt hxchart)
  have hscalar_eq : scalarOnE (I := I) α a =ᶠ[𝓝 (extChartAt I α x)]
      partialDeriv j (scalarOnE (I := I) α f) := by
    filter_upwards [htarget] with y hy
    change partialDeriv j (scalarOnE (I := I) α f)
      (extChartAt I α ((extChartAt I α).symm y)) = _
    rw [(extChartAt I α).right_inv hy]
  change (mfderiv I 𝓘(ℝ, ℝ) _ x) _ = _
  rw [hev.mfderiv_eq]
  change (mfderiv I 𝓘(ℝ, ℝ) a x) (chartBasisVecFiber (I := I) α i x) = _
  rw [mfderiv_chartBasisVecFiber_of_mdifferentiableAt α ha hxchart hxint i]
  change fderiv ℝ (scalarOnE (I := I) α a) _ (chartModelBasis E i) = _
  rw [hscalar_eq.fderiv_eq]
  rfl

private theorem inner_cov_gradient_chart [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U) (α : M)
    (i j : Fin (Module.finrank ℝ E)) {x : M}
    (hx : x ∈ chartLeviCivitaGoodSet (I := I) α) (hxU : x ∈ U) :
    g.inner x ((LeviCivita g).toFun (gradientFun g f) x (chartBasisVecFiber (I := I) α i x))
      (chartBasisVecFiber (I := I) α j x) = chartHessianTensor g α f i j x := by
  have hgrad := (gradientFun_contMDiffAt_one g
    (hf.contMDiffAt (hU.mem_nhds hxU))).mdifferentiableAt (by decide)
  have hframe := chartBasisVec_alpha_mdifferentiableAt α j hx
  have hmc := (LeviCivita_isMetricCompatible g).apply hgrad hframe
    (chartBasisVecFiber (I := I) α i x)
  have hpair : (fun b => g.inner b (gradientFun g f b) (chartBasisVecFiber (I := I) α j b)) =
      (fun b => mvfderiv I f b (chartBasisVecFiber (I := I) α j b)) := by
    funext b
    exact inner_gradientFun g f b _
  rw [hpair] at hmc
  change mvfderiv I (fun b => mvfderiv I f b (chartBasisVecFiber (I := I) α j b)) x _ = _ at hmc
  rw [second_chart_derivative hU hf α i j hx hxU] at hmc
  rw [inner_gradientFun, LeviCivita_chartBasisVec_alpha_basis_apply g α i j hx,
    map_sum] at hmc
  have hs : (mvfderiv I f x) (∑ k : Fin (Module.finrank ℝ E),
      chartChristoffel g α i j k (extChartAt I α x) • chartBasisVecFiber (I := I) α k x) =
      ∑ k : Fin (Module.finrank ℝ E), chartChristoffel g α i j k (extChartAt I α x) *
        partialDeriv k (scalarOnE (I := I) α f) (extChartAt I α x) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [map_smul, first_chart_derivative hU hf α k hx hxU]
    rfl
  have hs' : (∑ k : Fin (Module.finrank ℝ E), (mvfderiv I f x)
      (chartChristoffel g α i j k (extChartAt I α x) • chartBasisVecFiber (I := I) α k x)) =
      ∑ k : Fin (Module.finrank ℝ E), chartChristoffel g α i j k (extChartAt I α x) *
        partialDeriv k (scalarOnE (I := I) α f) (extChartAt I α x) := by
    simpa only [map_sum] using hs
  rw [hs'] at hmc
  rw [chartHessianTensor_def]
  linarith

/-- Actual canonical Levi-Civita Laplacian for a function only C2 on its original open set. -/
theorem laplacian_eq_chart_hessian_trace_of_contMDiffOn_two [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) 2 f U)
    {x : M} (hxU : x ∈ U) (hx : x ∈ (chartAt H α).source) :
    laplacian (LeviCivita g) g f x =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix g α x i j * chartHessianTensor g α f i j x := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    chartBasisFamily (I := I) α hbase
  let gInv := fun i j => chartInvGramMatrix g α x i j
  have hinv : MetricInverseInBasis g x basis gInv := by
    intro i j
    constructor
    · have hmatrix := congrArg (fun A => A i j)
        (chartInvGramMatrix_mul_chartGramMatrix g α hbase)
      simpa [Matrix.mul_apply, Matrix.one_apply, basis, gInv,
        chartBasisFamily_apply] using hmatrix
    · have hmatrix := congrArg (fun A => A i j)
        (chartGramMatrix_mul_chartInvGramMatrix g α hbase)
      simpa [Matrix.mul_apply, Matrix.one_apply, basis, gInv,
        chartBasisFamily_apply] using hmatrix
  have hxsource : x ∈ (extChartAt I α).source := by
    rwa [extChartAt_source_eq_chartAt_source]
  have hxgood : x ∈ chartLeviCivitaGoodSet (I := I) α :=
    mem_chartLeviCivitaGoodSet_iff.mpr ⟨hxsource, hbase,
      extChartAt_target_subset_interior_of_boundaryless α ((extChartAt I α).map_source hxsource)⟩
  unfold laplacian divergence
  rw [linearMap_trace_eq_sum_inv_inner_apply g x basis gInv hinv
    ((LeviCivita g).toFun (gradientFun g f) x).toLinearMap]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [gInv, basis]
  rw [chartBasisFamily_apply, chartBasisFamily_apply]
  exact congrArg (fun z : ℝ => chartInvGramMatrix g α x i j * z)
    (inner_cov_gradient_chart g hU hf α i j hxgood hxU)

end DifferentialGeometry.Geometry.Operator
