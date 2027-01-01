/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Analysis.Elliptic.Regularity.Bochner.Polarised
import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq

/-! The actual polarized Bochner identity on a local harmonic domain. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Integral.DivergenceTheorem Analysis.Laplacian.HessianPairingChart
  Analysis.Laplacian.BochnerPolarised
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem hess_add (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    hessTensorAt g (fun y => f y + h y) x = hessTensorAt g f x + hessTensorAt g h x := by
  have hgrad : (fun y => gradFun g (fun z => f z + h z) y) =
      (fun y => gradFun g f y) + (fun y => gradFun g h y) := by
    funext y
    exact Geometry.Connection.gradFun_add g (hf.mdifferentiable (by simp) y)
      (hh.mdifferentiable (by simp) y)
  have hcov := (LeviCivita g).isCovariantDerivativeOnUniv.add
    ((gradFun_contMDiff_total_section g hf x).mdifferentiableAt (by simp))
    ((gradFun_contMDiff_total_section g hh x).mdifferentiableAt (by simp))
  ext v
  have hv : v = vec2 (I := I) (v 0) (v 1) := by funext a; fin_cases a <;> rfl
  rw [hv, add_apply, hessTensorAt_apply, hessTensorAt_apply,
    hessTensorAt_apply,
    hessFun_eq_cov_grad (f := fun y => f y + h y) g (hf.add hh) x (v 0) (v 1),
    hessFun_eq_cov_grad g hf,
    hessFun_eq_cov_grad g hh, hgrad, hcov]
  simp only [add_apply, map_add]

private theorem hess_sub (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    hessTensorAt g (fun y => f y - h y) x = hessTensorAt g f x - hessTensorAt g h x := by
  have he := hess_add g (hf.sub hh) hh x
  have hc : (fun y => (f y - h y) + h y) = f := funext fun y => sub_add_cancel _ _
  rw [hc] at he
  exact eq_sub_iff_add_eq.mpr he.symm

private theorem hess_norm (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    normSq0S g x 2 (hessTensorAt g f x) = chartHessFrobeniusSq g f x := by
  have heq : hessTensorAt g f x = hessianSec (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) f hf x := by
    ext v
    have hv : v = vec2 (I := I) (v 0) (v 1) := by funext a; fin_cases a <;> rfl
    rw [hv, hessTensorAt_apply, hessSec_inner_cov _ _ g
      (leviCivitaConnectionOfMetric_isLeviCivita g).1, hessFun_eq_cov_grad g hf]
    rfl
  rw [heq]
  exact hessSec_normSq g hf x

private theorem hess_pair (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    hessPairingChart g ⟨f, hf⟩ ⟨h, hh⟩ x =
      inner0S g x 2 (hessTensorAt g f x) (hessTensorAt g h x) := by
  change (chartHessFrobeniusSq g (fun y => f y + h y) x -
    chartHessFrobeniusSq g (fun y => f y - h y) x) / 4 = _
  rw [← hess_norm (f := fun y => f y + h y) g (hf.add hh),
    ← hess_norm (f := fun y => f y - h y) g (hf.sub hh),
    hess_add g hf hh, hess_sub g hf hh, normSq0S_add, normSq0S_sub]
  ring

private theorem mixed_bochner_global [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    {U : Set M} (hU : IsOpen U)
    (hfh : ∀ y ∈ U, laplacian (LeviCivita g) g f y = 0)
    (hhh : ∀ y ∈ U, laplacian (LeviCivita g) g h y = 0) {x : M} (hx : x ∈ U) :
    laplacian (LeviCivita g) g (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x =
      2 * inner0S g x 2 (hessTensorAt g f x) (hessTensorAt g h x) +
        2 * ricciTensor g x (gradFun g f x) (gradFun g h x) := by
  have hp : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun y => g.inner y (gradFun g f y) (gradFun g h y)) :=
    contMDiffOn_univ.mp (contMDiffOn_inner_gradFun g isOpen_univ hf.contMDiffOn hh.contMDiffOn)
  have hfzero : gradFun g (ΔG g ⟨f, hf⟩) x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero g (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [← laplacian_levi_eq g hf]
      exact hfh y hy)
  have hhzero : gradFun g (ΔG g ⟨h, hh⟩) x = 0 :=
    gradFun_eq_zero_of_eventuallyEq_zero g (by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [← laplacian_levi_eq g hh]
      exact hhh y hy)
  have hb := bochner_polarised_pointwise_of_smoothness g ⟨f, hf⟩ ⟨h, hh⟩
    (hf.add hh) (hf.sub hh) hp x
  rw [hfzero, hhzero, map_zero, map_zero, zero_add, zero_add,
    hess_pair g hf hh] at hb
  rw [laplacian_levi_eq g hp x]
  exact hb

omit [I.Boundaryless] [T2Space M] in
private theorem hess_germ (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {x : M}
    (he : f =ᶠ[𝓝 x] h) : hessTensorAt g f x = hessTensorAt g h x := by
  ext v
  have hv : v = vec2 (I := I) (v 0) (v 1) := by funext a; fin_cases a <;> rfl
  rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g he]

/-- The actual Laplacian of a gradient Gram entry is the sum of twice the
invariant Hessian pairing and twice the mixed Ricci entry. Both functions need
be smooth and harmonic only on the specified open set. -/
theorem laplacian_inner_gradFun_eq_of_contMDiffOn_harmonic
    [NeZero (Module.finrank ℝ E)]
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U)
    (hfh : ∀ y ∈ U, laplacian (LeviCivita g) g f y = 0)
    (hhh : ∀ y ∈ U, laplacian (LeviCivita g) g h y = 0) {x : M} (hx : x ∈ U) :
    laplacian (LeviCivita g) g (fun y => g.inner y (gradFun g f y) (gradFun g h y)) x =
      2 * inner0S g x 2 (hessTensorAt g f x) (hessTensorAt g h x) +
        2 * ricciTensor g x (gradFun g f x) (gradFun g h x) := by
  obtain ⟨F, hF, hFeq⟩ := exists_smooth_germ hU hx hf
  obtain ⟨H, hH, hHeq⟩ := exists_smooth_germ hU hx hh
  let V := U ∩ (interior {y | F y = f y} ∩ interior {y | H y = h y})
  have hV : IsOpen V := hU.inter (isOpen_interior.inter isOpen_interior)
  have hxV : x ∈ V := ⟨hx, mem_interior_iff_mem_nhds.mpr hFeq,
    mem_interior_iff_mem_nhds.mpr hHeq⟩
  have hFharm : ∀ y ∈ V, laplacian (LeviCivita g) g F y = 0 := by
    intro y hy
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hF.contMDiffAt
      (hf.contMDiffAt (hU.mem_nhds hy.1)) (mem_interior_iff_mem_nhds.mp hy.2.1)]
    exact hfh y hy.1
  have hHharm : ∀ y ∈ V, laplacian (LeviCivita g) g H y = 0 := by
    intro y hy
    rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g hH.contMDiffAt
      (hh.contMDiffAt (hU.mem_nhds hy.1)) (mem_interior_iff_mem_nhds.mp hy.2.2)]
    exact hhh y hy.1
  have hgerm {a b : M → ℝ} {y : M} (he : a =ᶠ[𝓝 y] b) :
      gradFun g a y = gradFun g b y := by
    rw [gradFun_def, gradFun_def, he.mfderiv_eq]
    rfl
  have hp : (fun y => g.inner y (gradFun g F y) (gradFun g H y)) =ᶠ[𝓝 x]
      (fun y => g.inner y (gradFun g f y) (gradFun g h y)) := by
    filter_upwards [hFeq.eventuallyEq_nhds, hHeq.eventuallyEq_nhds] with y hyF hyH
    rw [hgerm hyF, hgerm hyH]
  have hb := mixed_bochner_global g hF hH hV hFharm hHharm hxV
  rw [laplacian_congr_of_eventuallyEq (LeviCivita g) g
    ((contMDiffOn_inner_gradFun g isOpen_univ hF.contMDiffOn hH.contMDiffOn).contMDiffAt
      (isOpen_univ.mem_nhds (mem_univ x)))
    ((contMDiffOn_inner_gradFun g hU hf hh).contMDiffAt (hU.mem_nhds hx)) hp,
    hess_germ g hFeq, hess_germ g hHeq, hgerm hFeq, hgerm hHeq] at hb
  exact hb
end DifferentialGeometry
