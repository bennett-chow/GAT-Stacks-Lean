/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Coordinates.Fields.LocalScalarRegularity

/-! # Additivity of the scalar Hessian for functions that are `C²` near a point

The chart Hessian `hessFun g f x` is computed in the chart centred at `x` from the first and
second partial derivatives of `f` at `extChartAt I x x`. It is therefore additive as soon as
both functions are `C²` near that point; no global smoothness is needed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.HessianLocal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- A first partial derivative of a `C²` function is differentiable. -/
theorem differentiableAt_partialDeriv [FiniteDimensional ℝ E] {s : E → ℝ} {y : E}
    (hs : ContDiffAt ℝ 2 s y) (j : Fin (Module.finrank ℝ E)) :
    DifferentiableAt ℝ (partialDeriv j s) y := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ s) y := hs.fderiv_right (by norm_num)
  exact (h1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)

/-- Partial derivatives of a sum of `C²` functions, near the point. -/
theorem partialDeriv_add_eventuallyEq {s t : E → ℝ} {y : E}
    (hs : ContDiffAt ℝ 2 s y) (ht : ContDiffAt ℝ 2 t y) (j : Fin (Module.finrank ℝ E)) :
    partialDeriv j (fun z => s z + t z) =ᶠ[𝓝 y]
      fun z => partialDeriv j s z + partialDeriv j t z := by
  filter_upwards [hs.eventually (by simp), ht.eventually (by simp)] with z hsz htz
  unfold partialDeriv
  rw [fderiv_fun_add (hsz.differentiableAt (by norm_num)) (htz.differentiableAt (by norm_num))]
  rfl

/-- Second partial derivatives of a sum of `C²` functions. -/
theorem partialDeriv_partialDeriv_add {s t : E → ℝ} {y : E}
    (hs : ContDiffAt ℝ 2 s y) (ht : ContDiffAt ℝ 2 t y) (i j : Fin (Module.finrank ℝ E)) :
    partialDeriv i (partialDeriv j (fun z => s z + t z)) y =
      partialDeriv i (partialDeriv j s) y + partialDeriv i (partialDeriv j t) y := by
  have h := (partialDeriv_add_eventuallyEq hs ht j).fderiv_eq (𝕜 := ℝ)
  calc partialDeriv i (partialDeriv j (fun z => s z + t z)) y
      = fderiv ℝ (partialDeriv j (fun z => s z + t z)) y (chartModelBasis E i) := rfl
    _ = fderiv ℝ (fun z => partialDeriv j s z + partialDeriv j t z) y (chartModelBasis E i) := by
        rw [h]
    _ = _ := by
        rw [fderiv_fun_add (differentiableAt_partialDeriv hs j)
          (differentiableAt_partialDeriv ht j)]
        rfl

/-- The chart Hessian components in the chart at `α`, at a point `x`, are additive for
functions whose chart representatives are `C²` at `extChartAt I α x`. -/
theorem chartHessianTensor_add_of_contDiffAt (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    {α x : M} (hf : ContDiffAt ℝ 2 (scalarOnE (I := I) α f) (extChartAt I α x))
    (hh : ContDiffAt ℝ 2 (scalarOnE (I := I) α h) (extChartAt I α x))
    (i j : Fin (Module.finrank ℝ E)) :
    chartHessianTensor g α (fun y => f y + h y) i j x =
      chartHessianTensor g α f i j x + chartHessianTensor g α h i j x := by
  have hsum : scalarOnE (I := I) α (fun y => f y + h y) =
      fun z => scalarOnE (I := I) α f z + scalarOnE (I := I) α h z := rfl
  have hfirst (k : Fin (Module.finrank ℝ E)) :
      partialDeriv k (scalarOnE (I := I) α (fun y => f y + h y)) (extChartAt I α x) =
        partialDeriv k (scalarOnE (I := I) α f) (extChartAt I α x) +
          partialDeriv k (scalarOnE (I := I) α h) (extChartAt I α x) := by
    rw [hsum]
    exact (partialDeriv_add_eventuallyEq hf hh k).eq_of_nhds
  have hsecond : chartIteratedPartialDeriv (I := I) α (fun y => f y + h y) i j
        (extChartAt I α x) =
      chartIteratedPartialDeriv (I := I) α f i j (extChartAt I α x) +
        chartIteratedPartialDeriv (I := I) α h i j (extChartAt I α x) := by
    simp only [chartIteratedPartialDeriv_def]
    rw [hsum]
    exact partialDeriv_partialDeriv_add hf hh i j
  simp only [chartHessianTensor_def]
  rw [hsecond]
  simp only [hfirst, mul_add, Finset.sum_add_distrib]
  ring

/-- The scalar Hessian bilinear form at `x` is additive for functions `C²` near `x`. -/
theorem hessFun_add_of_contDiffAt (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    {x : M} (hf : ContDiffAt ℝ 2 (scalarOnE (I := I) x f) (extChartAt I x x))
    (hh : ContDiffAt ℝ 2 (scalarOnE (I := I) x h) (extChartAt I x x)) :
    hessFun g (fun y => f y + h y) x = hessFun g f x + hessFun g h x := by
  ext v w
  simp only [LinearMap.add_apply, hessFun_apply, chartHessianTensor_add_of_contDiffAt g hf hh,
    mul_add, Finset.sum_add_distrib]

omit [FiniteDimensional ℝ E] in
/-- The chart representative of a function that is `C²` on an open set containing `x`. -/
theorem contDiffAt_scalarOnE_self [I.Boundaryless] {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) {x : M} (hx : x ∈ U) :
    ContDiffAt ℝ 2 (scalarOnE (I := I) x f) (extChartAt I x x) :=
  scalarOnE_contDiffAt_of_contMDiffOn x hf hU (mem_extChartAt_target x)
    (by rwa [(extChartAt I x).left_inv (mem_extChartAt_source x)])

/-- The Hessian tensor is additive at points of an open set on which both functions are `C²`. -/
theorem hessTensorAt_add_of_contMDiffOn [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ) 2 f U) (hh : ContMDiffOn I 𝓘(ℝ) 2 h U) {x : M} (hx : x ∈ U) :
    hessTensorAt g (fun y => f y + h y) x = hessTensorAt g f x + hessTensorAt g h x := by
  unfold hessTensorAt
  rw [hessFun_add_of_contDiffAt g (contDiffAt_scalarOnE_self hU hf hx)
    (contDiffAt_scalarOnE_self hU hh hx)]
  ext V
  rfl

end RicciFlow.Geometry.HessianLocal
