/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Critical
import DifferentialGeometry.Topology.Morse.Riemannian
import DifferentialGeometry.Geometry.Metric.Pullback.Coefficients
import DifferentialGeometry.Geometry.Metric.PointwiseInner.Bounds

/-! # Local estimates at a nondegenerate critical point

The differential of a Morse function is a local coordinate system in a fixed chart.
Composing with its local inverse bounds any smooth scalar vanishing at the critical
point by the norm of the differential. Pulling the metric back to the same chart
converts this bound to the intrinsic gradient norm. -/

set_option autoImplicit false
noncomputable section

open Bundle Manifold BryantBlueprint Filter Set Topology Asymptotics
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.SmoothRiemannianMetric
open scoped Manifold ContDiff Topology

namespace BryantComparison

/-- Near a nondegenerate critical point, the differential controls all smooth functions
vanishing there. The inverse-function argument follows the Hessian identification in
the pinned library's `Topology.Morse.CriticalSet`. -/
theorem scalar_bound_by_morse_differential {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F N : E → ℝ} {a : E} (hF : ContDiffAt ℝ 2 F a) (hN : DifferentiableAt ℝ N a)
    (hnd : (QuadraticMap.associated (R := ℝ) (chartHessianAt F a)).SeparatingLeft)
    (h₀ : fderiv ℝ F a = 0) (hNa : N a = 0) :
    ∃ C > 0, ∀ᶠ y in 𝓝 a, |N y| ≤ C * ‖fderiv ℝ F y‖ ∧ (fderiv ℝ F y = 0 → y = a) := by
  have hsym (v w : E) : chartHessianBilinAt F a v w = chartHessianBilinAt F a w v :=
    (hF.isSymmSndFDerivAt (by norm_num [minSmoothness])).eq v w
  have hB : QuadraticMap.associated (R := ℝ) (chartHessianAt F a) = chartHessianBilinAt F a :=
    QuadraticMap.associated_left_inverse ℝ hsym
  have hinj : Function.Injective (fderiv ℝ (fderiv ℝ F) a) := by
    apply (injective_iff_map_eq_zero _).2
    intro v hv
    apply hnd v
    intro w
    rw [hB]
    change fderiv ℝ (fderiv ℝ F) a v w = 0
    rw [hv]
    rfl
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := E)).symm.trans
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).finrank_eq
  let L := ((fderiv ℝ (fderiv ℝ F) a).toLinearMap.linearEquivOfInjective hinj hdim
    ).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (fderiv ℝ F) (L : E →L[ℝ] (E →L[ℝ] ℝ)) a :=
    (hF.fderiv_right (m := 1) (by norm_num)).hasStrictFDerivAt (by norm_num)
  let G := hd.localInverse _ L a
  have hGa : G (fderiv ℝ F a) = a := hd.localInverse_apply_image
  have hg : DifferentiableAt ℝ (N ∘ G) (fderiv ℝ F a) :=
    (hGa.symm ▸ hN).comp _ hd.to_localInverse.hasFDerivAt.differentiableAt
  obtain ⟨C, hC, hbound⟩ := hg.isBigO_sub.exists_pos
  refine ⟨C, hC, ?_⟩
  filter_upwards [hd.hasFDerivAt.continuousAt.tendsto.eventually hbound.bound,
    hd.eventually_left_inverse] with y hy hinv
  change G (fderiv ℝ F y) = y at hinv
  change ‖N (G (fderiv ℝ F y)) - N (G (fderiv ℝ F a))‖ ≤ C * ‖fderiv ℝ F y - fderiv ℝ F a‖ at hy
  rw [hinv, hGa, hNa, h₀, sub_zero, sub_zero, Real.norm_eq_abs] at hy
  refine ⟨hy, fun hy₀ => ?_⟩
  rw [← hinv, hy₀, ← h₀, hGa]

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M]

/-- The operator norm of the scalar differential in a smooth parametrization is
bounded by the intrinsic gradient length times the metric distortion. -/
theorem norm_chart_differential_le (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) (Φ : Euc 4 → M) (y : Euc 4)
    (hΦ : MDifferentiableAt I₄ I₄ Φ y) :
    ‖fderiv ℝ ((f : M → ℝ) ∘ Φ) y‖ ≤
      Real.sqrt ‖pullbackMetricCoefficients g Φ y‖ *
        Real.sqrt (g.inner (Φ y) (gradFun g f (Φ y)) (gradFun g f (Φ y))) := by
  let A := pullbackMetricCoefficients g Φ y
  let X := gradFun g f (Φ y)
  let D := mfderiv I₄ I₄ Φ y
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  intro v
  have hD : fderiv ℝ ((f : M → ℝ) ∘ Φ) y v = g.inner (Φ y) X (D v) := by
    have hcomp := mfderiv_comp y (f.contMDiff.mdifferentiable (by simp) _) hΦ
    have hval := congrArg (fun L : TangentSpace I₄ y →L[ℝ] TangentSpace 𝓘(ℝ, ℝ) (f (Φ y)) =>
      L v) hcomp
    rw [mfderiv_eq_fderiv] at hval
    change fderiv ℝ ((f : M → ℝ) ∘ Φ) y v = (mfderiv I₄ 𝓘(ℝ, ℝ) f (Φ y) (D v) : ℝ) at hval
    exact hval.trans (inner_gradFun g f (Φ y) (D v)).symm
  have hA : g.inner (Φ y) (D v) (D v) ≤ ‖A‖ * ‖v‖ ^ 2 := by
    change A v v ≤ _
    have hab := (A.le_opNorm₂ v v)
    rw [Real.norm_eq_abs] at hab
    exact (le_abs_self _).trans (by simpa only [pow_two, mul_assoc] using hab)
  rw [hD, Real.norm_eq_abs]
  calc
    |g.inner (Φ y) X (D v)| ≤ _ := abs_metric_inner_le_sqrt_metric_quadratic g _ X (D v)
    _ ≤ Real.sqrt (g.inner (Φ y) X X) * Real.sqrt (‖A‖ * ‖v‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (norm_nonneg A), Real.sqrt_sq (norm_nonneg v)]
      ring

set_option synthInstance.maxHeartbeats 100000 in
-- Resolving the seminormed structure on the space of pullback bilinear forms needs extra search.
/-- Intrinsic local gradient control at a Morse critical point, including isolation of
that point. No global norm or fixed trivialization of the tangent bundle is involved. -/
theorem bound_by_gradient_at_morse (g : SmoothRiemannianMetric I₄ M)
    (f n : C^∞⟮I₄, M; ℝ⟯) (p : M) (hnd : IsNondegenerateCriticalPointAt I₄ f p)
    (hzero : n p = 0) :
    ∃ C > 0, ∀ᶠ y in 𝓝 p,
      |n y| ≤ C * Real.sqrt (g.inner y (gradFun g f y) (gradFun g f y)) ∧
        (gradFun g f y = 0 → y = p) := by
  let e := extChartAt I₄ p
  let a := e p
  let F := (f : M → ℝ) ∘ e.symm
  let N := (n : M → ℝ) ∘ e.symm
  let B (y : Euc 4) := Real.sqrt ‖pullbackMetricCoefficients g e.symm y‖
  have hsrc : p ∈ e.source := mem_extChartAt_source p
  have htgt : a ∈ e.target := e.map_source hsrc
  have hopen : IsOpen e.target := isOpen_extChartAt_target p
  have he : ContMDiffOn I₄ I₄ ∞ e.symm e.target := contMDiffOn_extChartAt_symm p
  have he' {z} (hz : z ∈ e.target) : ContMDiffAt I₄ I₄ ∞ e.symm z :=
    he.contMDiffAt (hopen.mem_nhds hz)
  have hF : ContDiffAt ℝ ∞ F a :=
    contMDiffAt_iff_contDiffAt.mp (f.contMDiff.contMDiffAt.comp a (he' htgt))
  have hN : DifferentiableAt ℝ N a :=
    (contMDiffAt_iff_contDiffAt.mp (n.contMDiff.contMDiffAt.comp a (he' htgt))).differentiableAt
      (by simp)
  have hNa : N a = 0 := by change n (e.symm (e p)) = 0; rw [e.left_inv hsrc, hzero]
  have hFd (z : Euc 4) (hz : z ∈ e.target) :
      ‖fderiv ℝ F z‖ ≤ B z * Real.sqrt
        (g.inner (e.symm z) (gradFun g f (e.symm z)) (gradFun g f (e.symm z))) :=
    norm_chart_differential_le g f e.symm z ((he' hz).mdifferentiableAt (by simp))
  have hXa : gradFun g f p = 0 := gradFun_eq_zero_of_mfderiv_eq_zero g f hnd.1
  have ha : e.symm a = p := e.left_inv hsrc
  have hFa : fderiv ℝ F a = 0 := by
    have h := hFd a htgt
    rw [ha, hXa, map_zero, Real.sqrt_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  obtain ⟨C, hC, hbound⟩ := scalar_bound_by_morse_differential
    (hF.of_le (by decide)) hN hnd.2 hFa hNa
  have hA : ContinuousAt (pullbackMetricCoefficients g e.symm) a :=
    ((contDiffOn_pullback_metric_coefficients g hopen he).contDiffAt
      (hopen.mem_nhds htgt)).continuousAt
  have hB : ContinuousAt B a := hA.norm.sqrt
  have hevent := (continuousAt_extChartAt (I := I₄) p).tendsto.eventually
    (hbound.and (hB.tendsto.eventually_le_const (lt_add_one _)))
  have hpos : 0 < B a + 1 := by
    unfold B
    positivity
  refine ⟨C * (B a + 1), mul_pos hC hpos, ?_⟩
  filter_upwards [hevent, extChartAt_source_mem_nhds (I := I₄) p] with y hy hys
  change ((|N (e y)| ≤ C * ‖fderiv ℝ F (e y)‖ ∧ _) ∧ B (e y) ≤ B a + 1) at hy
  have hdy := hFd (e y) (e.map_source hys)
  rw [e.left_inv hys] at hdy
  have hny : N (e y) = n y := congrArg n (e.left_inv hys)
  refine ⟨?_, ?_⟩
  · rw [← hny, mul_assoc]
    exact hy.1.1.trans (mul_le_mul_of_nonneg_left
      (hdy.trans (mul_le_mul_of_nonneg_right hy.2 (Real.sqrt_nonneg _))) hC.le)
  · intro hz
    rw [hz, map_zero, Real.sqrt_zero, mul_zero] at hdy
    exact e.injOn hys hsrc (hy.1.2 (norm_eq_zero.mp (le_antisymm hdy (norm_nonneg _))))

end BryantComparison
