/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition
import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth convergence of centered potentials from the covector equation

The coordinate Hessian equation is a first-order system for the covector
`du`. Its coefficients are the Christoffel symbols and the rescaled Ricci
tensor. Once the covectors converge uniformly, the equation upgrades their
convergence one derivative at a time. The mean-value inequality then
recovers the potential from its covector and its prescribed central value.
-/

open Set Filter Metric
open scoped ContDiff Topology
open DifferentialGeometry.CheegerGromovCompactness
noncomputable section
namespace BryantBlueprint.SphericalEnd

variable {E Y P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ Y] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ Y] in
private theorem order_zero_of_uniform {K : Set E} {a : ℕ → E → Y} {b : E → Y}
    (h : TendstoUniformlyOn a b atTop K) : MapCPConvergenceOn K 0 a b := by
  intro ε hε
  obtain ⟨N, hn⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp h ε hε)
  refine ⟨N, fun n hN j hj x hx => ?_⟩
  have : j = 0 := by omega
  subst j
  simpa only [mapDerivNorm, norm_iteratedFDeriv_zero, dist_eq_norm, norm_sub_rev]
    using (hn n hN x hx).le

/-- Bootstrap a smooth coordinate system of the form `DY = A(x,Y)`. The
space of coefficients `P` is finite-dimensional. Its dependence on the stage
is allowed and only the parameter maps need prior higher-order convergence. -/
theorem smooth_convergence_of_first_order_system {U : Set E} (hU : IsOpen U)
    {a : ℕ → E → P} {b : E → P} {u : ℕ → E → Y} {v : E → Y}
    (A : P × Y → (E →L[ℝ] Y)) (hA : ContDiff ℝ ∞ A)
    (hcoef : MapCInfConvergenceOnCompacts U a b)
    (has : ∀ n, ContDiffOn ℝ ∞ (a n) U) (hbs : ContDiffOn ℝ ∞ b U)
    (hus : ∀ n, ContDiffOn ℝ ∞ (u n) U) (hvs : ContDiffOn ℝ ∞ v U)
    (h₀ : ∀ K, IsCompact K → K ⊆ U → TendstoUniformlyOn u v atTop K)
    (heq : ∀ n, EqOn (fderiv ℝ (u n)) (fun x => A (a n x, u n x)) U)
    (hlim : EqOn (fderiv ℝ v) (fun x => A (b x, v x)) U) :
    MapCInfConvergenceOnCompacts U u v := by
  intro K hK hKU j
  have hz := order_zero_of_uniform (h₀ K hK hKU)
  induction j with
  | zero => exact hz
  | succ j ih =>
    have hp := MapCPConvergenceOn.prodMk hU hKU (hcoef K hK hKU j) ih has hbs hus hvs
    have HD := MapCPConvergenceOn.comp_cInf hU isOpen_univ hK hKU hp
      (mapCInfConvergence_const A) (fun n => (has n).prodMk (hus n)) (hbs.prodMk hvs)
      (fun _ => hA.contDiffOn) hA.contDiffOn (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
    exact MapCPConvergenceOn.succ_of_fderiv hU hKU hz (HD.congr hU hKU heq hlim)
      (fun n => (hus n).differentiableOn (by simp)) (hvs.differentiableOn (by simp))

/-- Uniform convergence of the differential to a fixed covector on a convex
bounded patch, together with a pinned zero, gives uniform potential convergence
to its linear function. -/
theorem uniform_linear_limit_of_pinned_covectors {K : Set E} (hK : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (ho : (0 : E) ∈ K) {u : ℕ → E → ℝ} (L : E →L[ℝ] ℝ)
    (hsm : ∀ n x, x ∈ K → DifferentiableAt ℝ (u n) x) (hc : ∀ n, u n 0 = 0)
    (h : TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fun _ => L) atTop K) :
    TendstoUniformlyOn u L atTop K := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hK
  have hBp : 0 < B + 1 := by linarith [hB 0 ho, norm_nonneg (0 : E)]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hp : 0 < ε / (B + 1) := div_pos hε hBp
  filter_upwards [(Metric.tendstoUniformlyOn_iff (F := fun n => fderiv ℝ (u n))).mp h _ hp]
    with n hn
  intro x hx
  have hb (y : E) (hy : y ∈ K) : ‖fderiv ℝ (u n) y - L‖ ≤ ε / (B + 1) := by
    have := (hn y hy).le
    rwa [dist_comm, dist_eq_norm] at this
  have hbound := hconv.norm_image_sub_le_of_norm_fderiv_le' (hsm n) hb ho hx
  rw [hc n, sub_zero, sub_zero] at hbound
  rw [dist_eq_norm, norm_sub_rev]
  apply hbound.trans_lt
  rw [div_mul_eq_mul_div, div_lt_iff₀ hBp, mul_add]
  nlinarith [mul_le_mul_of_nonneg_left (hB x hx) hε.le]

/-- Smooth convergence of covectors upgrades the preceding uniform convergence
to smooth convergence of centered potentials on the interior of the patch. -/
theorem smooth_linear_limit_of_pinned_covectors {K : Set E} (hK : Bornology.IsBounded K)
    (hconv : Convex ℝ K) (ho : (0 : E) ∈ K) {u : ℕ → E → ℝ} (L : E →L[ℝ] ℝ)
    (hsm : ∀ n x, x ∈ K → DifferentiableAt ℝ (u n) x) (hc : ∀ n, u n 0 = 0)
    (h₀ : TendstoUniformlyOn (fun n => fderiv ℝ (u n)) (fun _ => L) atTop K)
    (h : MapCInfConvergenceOnCompacts (interior K) (fun n => fderiv ℝ (u n)) (fun _ => L)) :
    MapCInfConvergenceOnCompacts (interior K) u L := by
  have hlow := uniform_linear_limit_of_pinned_covectors hK hconv ho L hsm hc h₀
  intro J hJ hJK p
  have hz := order_zero_of_uniform (hlow.mono (hJK.trans interior_subset))
  cases p with
  | zero => exact hz
  | succ p =>
    apply MapCPConvergenceOn.succ_of_fderiv isOpen_interior hJK hz
    · simpa only [ContinuousLinearMap.fderiv] using h J hJ hJK p
    · exact fun n x hx => (hsm n x (interior_subset hx)).differentiableWithinAt
    · exact L.differentiable.differentiableOn

end BryantBlueprint.SphericalEnd
