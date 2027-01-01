/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.ChartGramRegularity
import RicciFlow.Analysis.Calculus.PartialDerivative.FiniteRegularity

/-! # Canonical Laplacian trace for actual local C2 inputs

The proof uses actual C1 gradient regularity, metric compatibility, and the
actual coordinate-frame connection formula. No smooth replacement is used.
-/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Calculus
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

/-- The canonical Laplacian loses exactly two finite input derivatives on an open set. -/
theorem contMDiffOn_laplacian_leviCivita_of_contMDiffOn_add_two [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (m : ℕ) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) (m + 2) f U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) m (laplacian (LeviCivita g) g f) U := by
  classical
  let : IsManifold I ((m : ℕ∞ω) + 2) M := IsManifold.of_le (n := ∞) (by simp)
  intro x hx
  let κ := extChartAt I x
  let V := κ.target ∩ κ.symm ⁻¹' U
  have hV : IsOpen V := (continuousOn_extChartAt_symm x).isOpen_inter_preimage
    (isOpen_extChartAt_target x) hU
  have hxV : κ x ∈ V := ⟨mem_extChartAt_target x, by
    change κ.symm (κ x) ∈ U
    rwa [κ.left_inv (mem_extChartAt_source x)]⟩
  have hφ : ContDiffOn ℝ (m + 2) (scalarOnE (I := I) x f) V := by
    exact (hf.comp ((contMDiffOn_extChartAt_symm (I := I) (n := m + 2) x).mono
      (show V ⊆ κ.target from inter_subset_left)) (fun _ hz => hz.2)).contDiffOn
  have hfirst (j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ (m + 1) (partialDeriv j (scalarOnE (I := I) x f)) V := by
    apply contDiffOn_partialDeriv_of_isOpen hV (m + 1)
    convert hφ using 1
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hsecond (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ m (partialDeriv i (partialDeriv j (scalarOnE (I := I) x f))) V :=
    contDiffOn_partialDeriv_of_isOpen hV m (hfirst j) i
  have hΓ (i j k : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ m (chartChristoffel g x i j k) V := by
    have h := chartChristoffel_contDiffOn_interior g x i j k
    rw [(isOpen_extChartAt_target x).interior_eq] at h
    exact (h.mono inter_subset_left).of_le (by simp)
  let F : E → ℝ := fun z => ∑ i, ∑ j, chartInvGramOnE g x i j z *
    (partialDeriv i (partialDeriv j (scalarOnE (I := I) x f)) z -
      ∑ k, chartChristoffel g x i j k z * partialDeriv k (scalarOnE (I := I) x f) z)
  have hF : ContDiffOn ℝ m F V := by
    apply ContDiffOn.sum
    intro i _
    apply ContDiffOn.sum
    intro j _
    exact (((chartInvGramOnE_contDiffOn g x i j).mono inter_subset_left).of_le (by simp)).mul
      ((hsecond i j).sub (ContDiffOn.sum fun k _ =>
        (hΓ i j k).mul ((hfirst k).of_le (by simp))))
  have hreg : ContMDiffAt I 𝓘(ℝ, ℝ) m (F ∘ κ) x :=
    ((hF.contDiffAt (hV.mem_nhds hxV)).contMDiffAt).comp x
      (contMDiffAt_extChartAt (I := I) (x := x))
  apply (hreg.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hU.mem_nhds hx, extChartAt_source_mem_nhds (I := I) x] with y hy hyκ
  dsimp only [Function.comp_apply]
  rw [laplacian_eq_chart_hessian_trace_of_contMDiffOn_two g x hU
    (hf.of_le (by simp)) hy (by simpa only [extChartAt_source] using hyκ)]
  dsimp only [F]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [chartHessianTensor_def, chartIteratedPartialDeriv_def]
  rw [chartInvGramOnE]
  rw [κ.left_inv hyκ]


/-- The canonical Laplacian of an actual C^(m+2) scalar is C^m. -/
theorem contMDiff_laplacian_leviCivita_of_contMDiff_add_two [I.Boundaryless] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (m : ℕ)
    (hf : ContMDiff I 𝓘(ℝ, ℝ) (m + 2) f) :
    ContMDiff I 𝓘(ℝ, ℝ) m (laplacian (LeviCivita g) g f) := by
  rw [← contMDiffOn_univ]
  exact contMDiffOn_laplacian_leviCivita_of_contMDiffOn_add_two g isOpen_univ m hf.contMDiffOn

end DifferentialGeometry.Geometry.Operator
