/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartC1ApproximationOscillation
import RicciFlow.Bamler.Structure.SliceChartOscillationDerivative
import RicciFlow.Bamler.Structure.SliceChartOscillationChart

/-! # Uniform almost isometric charts with small derivative oscillation: assembly

`SliceChartOscillationStatement` from two open children:

* `SliceChartInteriorDerivativeStatement`: scale-invariant interior gradient
  and covariant Hessian bounds `|∇ŷᵢ| ≤ C(A)`, `|∇²ŷᵢ| ≤ C(A)/s` for the
  transformed coordinates on the time-`t` ball of radius `s/4` about the pole;
* `SliceChartUniformChartStatement`: uniform `(1 ± θ)` charts of radius `ρ₀ s`
  at points of the `s/5`-ball, in which every smooth function with these
  bounds has chart derivative oscillation at most `θ`.

The assembly applies the chart child with `K = C(A)` and tolerance `θ/2` to
each of the two coordinates and combines the components in `ℝ²`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- Componentwise derivative oscillation control of a map into `ℝ²` controls
the derivative oscillation of the map, with a factor `2`. -/
theorem norm_fderiv_sub_le_of_euclidean_two_components
    {F : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 2)}
    {v w : EuclideanSpace ℝ (Fin 4)} {θ : ℝ} (hθ : 0 ≤ θ)
    (hv : DifferentiableAt ℝ F v) (hw : DifferentiableAt ℝ F w)
    (h : ∀ i, ‖fderiv ℝ (fun x => F x i) v - fderiv ℝ (fun x => F x i) w‖ ≤ θ) :
    ‖fderiv ℝ F v - fderiv ℝ F w‖ ≤ 2 * θ := by
  have hcomp : ∀ x, DifferentiableAt ℝ F x → ∀ i,
      fderiv ℝ (fun y => F y i) x = (EuclideanSpace.proj i).comp (fderiv ℝ F x) :=
    fun x hx i => ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hx.hasFDerivAt).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
  have hc : ∀ i, |(fderiv ℝ F v - fderiv ℝ F w) u i| ≤ θ * ‖u‖ := by
    intro i
    have e : (fderiv ℝ F v - fderiv ℝ F w) u i =
        (fderiv ℝ (fun y => F y i) v - fderiv ℝ (fun y => F y i) w) u := by
      rw [hcomp v hv i, hcomp w hw i]
      rfl
    rw [e, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (h i) (norm_nonneg u))
  have hsq : ‖(fderiv ℝ F v - fderiv ℝ F w) u‖ ^ 2 ≤ (2 * θ * ‖u‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
    have h0 := pow_le_pow_left₀ (abs_nonneg _) (hc 0) 2
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hc 1) 2
    nlinarith [sq_nonneg (θ * ‖u‖)]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- `SliceChartOscillationStatement` from the interior derivative bounds and
the uniform second-order chart child. -/
theorem sliceChartOscillation_of_children
    (hD : SliceChartInteriorDerivativeStatement.{u, uE})
    (hC : SliceChartUniformChartStatement.{u, uE}) :
    SliceChartOscillationStatement.{u, uE} := by
  intro A θ hθ
  obtain ⟨C, η₁, _hC0, hη₁, HD⟩ := hD A
  obtain ⟨η₂, ρ₀, hη₂, hρ₀, HC⟩ := hC A C (θ / 2) (by positivity)
  refine ⟨min η₁ η₂, ρ₀, lt_min hη₁ hη₂, hρ₀, ?_⟩
  intro E _ _ _ hE X e δ y h0 hreg hy q t η s B ht hη hs h1 h2 h3 hcr hent hBs g4 yt x hx
  have hηD : η ∈ Ioc (0 : ℝ) η₁ := ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  have hηC : η ∈ Ioc (0 : ℝ) η₂ := ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  obtain ⟨ψ, hψ0, hsrc, hiso, hosc⟩ := HC E hE X e h0 hreg q t η s ht hηC hs h1 hcr hent x hx
  have hbd := HD E hE X δ y h0 hreg hy q t η s B ht hηD hs h1 h2 h3 hcr hent hBs
  -- the transformed coordinates are smooth at time `t`
  have hband : t ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    refine ⟨h2.trans ?_, by nlinarith [sq_nonneg s]⟩
    unfold splittingStart
    exact sub_le_self _ (mul_nonneg (inv_nonneg.mpr hη.1.le) (sq_nonneg s))
  have hyj : ∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j t) := fun j =>
    splitting_component_contMDiff (hy.smooth j) hband
  have hyt : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (yt i) := by
    intro i
    have e1 : yt i = (fun p : ℝ × ℝ => B i 0 * (p.1 - y 0 t q) + B i 1 * (p.2 - y 1 t q)) ∘
        (fun z => (y 0 t z, y 1 t z)) := by
      funext z
      simp [yt, splittingLinearAction, poleShiftedCoordinates, Fin.sum_univ_two]
    rw [e1]
    have hc : ContDiff ℝ ∞
        (fun p : ℝ × ℝ => B i 0 * (p.1 - y 0 t q) + B i 1 * (p.2 - y 1 t q)) := by
      fun_prop
    exact hc.comp_contMDiff ((hyj 0).prodMk_space (hyj 1))
  have hcomp : ∀ i, ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * s),
      DifferentiableAt ℝ (fun v => yt i (ψ v)) v ∧
      ‖fderiv ℝ (fun v => yt i (ψ v)) v - fderiv ℝ (fun v => yt i (ψ v)) 0‖ ≤ θ / 2 :=
    fun i => hosc (yt i) (hyt i) (fun z hz => hbd i z hz)
  refine ⟨ψ, hψ0, hsrc, fun v hv ev => ?_, fun v hv => ?_⟩
  · have hn := sq_nonneg ‖ev‖
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith) hn) (hiso v hv ev).1,
      (hiso v hv ev).2.trans (mul_le_mul_of_nonneg_right (by linarith) hn)⟩
  have h0mem : (0 : EuclideanSpace ℝ (Fin 4)) ∈ Metric.ball 0 (ρ₀ * s) :=
    Metric.mem_ball_self (mul_pos hρ₀.1 hs.1)
  have hdiff : ∀ w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (ρ₀ * s),
      DifferentiableAt ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 => yt i (ψ v))) w :=
    fun w hw => (differentiableAt_euclidean (𝕜 := ℝ)).mpr fun i => (hcomp i w hw).1
  refine ⟨hdiff v hv, ?_⟩
  have h := norm_fderiv_sub_le_of_euclidean_two_components (by positivity : 0 ≤ θ / 2)
    (hdiff v hv) (hdiff 0 h0mem) fun i => (hcomp i v hv).2
  linarith

end RicciFlow.Bamler.Structure
