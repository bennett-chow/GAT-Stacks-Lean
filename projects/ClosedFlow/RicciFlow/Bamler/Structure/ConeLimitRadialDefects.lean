/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitRadialTransfer
import RicciFlow.Bamler.Structure.AlmostRadialHessianContinuity
import RicciFlow.Geometry.Operator.Gradient.InnerFamilyContinuity
import DifferentialGeometry.Geometry.Metric.Family.Stationary

/-! # The two window-defect children of the row-bound transfer

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Thm_limit_from_almost_cone` (lines 5742–5830). This file treats the two children
stated in `ConeLimitRadialTransfer.lean`.

* `radialWindowDefectContinuity` proves `RadialWindowDefectContinuityStatement`. The
  limit defects only see the germs of `f∞(σ)` and `y∞(σ)`. Near each point of the window
  a smooth cutoff turns these into globally smooth families on a closed time interval,
  where the joint continuity of Hessians and gradient pairings is available for the
  static limit metric.
* `radialWindowDefectLimit_of_children` proves `RadialWindowDefectLimitStatement` over the
  single child `RadialWindowChartConvergenceStatement`: uniformly in time, the limit slice
  integrals are eventually at most the row slice integrals pulled back through the charts,
  up to any error. The rest is proved here. The pulled back row integral over `c⁻¹(K')`
  is at most the full row integral, since the chart domain restriction is a measurable
  embedding and the row integrands are nonnegative and integrable
  (`radialRowIntegrandIntegrable`: they are continuous on the closed row at every window
  time). Integrating in time, a translation turns the window into the row window, and
  the error is removed in the `liminf`.
* `radialWindowTransfer_of_chartConvergence` assembles `RadialWindowTransferStatement`
  from the chart-convergence child alone.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bundle
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Local defects of a quadratic radial combination -/

section Local
variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/-- The quadratic radial combination `4(A - σ)(f(σ) - W) - Σ yₐ(σ)²`. -/
def radialCombination {k : ℕ} (A W : ℝ) (f : ℝ → M → ℝ) (y : Fin k → ℝ → M → ℝ) (σ : ℝ)
    (x : M) : ℝ :=
  4 * (A - σ) * (f σ x - W) - ∑ a : Fin k, y a σ x ^ 2

omit [FiniteDimensional ℝ F] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- The radial combination depends only on the germs of its ingredients. -/
theorem radialCombination_eventuallyEq {k : ℕ} (A W : ℝ) {f f' : ℝ → M → ℝ}
    {y y' : Fin k → ℝ → M → ℝ} {σ : ℝ} {x : M} (hf : f σ =ᶠ[𝓝 x] f' σ)
    (hy : ∀ a, y a σ =ᶠ[𝓝 x] y' a σ) :
    radialCombination A W f y σ =ᶠ[𝓝 x] radialCombination A W f' y' σ := by
  filter_upwards [hf, eventually_all.mpr hy] with z hz hyz
  simp only [radialCombination, hz, hyz]

omit [FiniteDimensional ℝ F] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
theorem coneLimit_mvfderiv_congr_of_eventuallyEq {u u' : M → ℝ} {x : M} (h : u =ᶠ[𝓝 x] u') :
    mvfderiv I u x = mvfderiv I u' x := by
  have hmf := Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) h
  have hx : u x = u' x := h.eq_of_nhds
  unfold mvfderiv
  rw [hmf, hx]
  rfl

omit [T2Space M] [I.Boundaryless] in
theorem differential1FormFun_congr_of_eventuallyEq {u u' : M → ℝ} {x : M}
    (h : u =ᶠ[𝓝 x] u') :
    differential1FormFun (I := I) u x = differential1FormFun (I := I) u' x := by
  unfold differential1FormFun
  rw [coneLimit_mvfderiv_congr_of_eventuallyEq h]

omit [T2Space M] [I.Boundaryless] in
theorem gradFun_congr_of_eventuallyEq (g : SmoothRiemannianMetric I M) {u u' : M → ℝ}
    {x : M} (h : u =ᶠ[𝓝 x] u') : gradFun g u x = gradFun g u' x := by
  rw [gradFun_def, gradFun_def, Filter.EventuallyEq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)) h]
  rfl

omit [T2Space M] [I.Boundaryless] in
theorem gradFun_eq_gradientFun (g : SmoothRiemannianMetric I M) (u : M → ℝ) (x : M) :
    gradFun g u x = gradientFun g u x :=
  rfl

omit [T2Space M] [I.Boundaryless] in
theorem hessTensorAt_congr_of_eventuallyEq (g : SmoothRiemannianMetric I M) {u u' : M → ℝ}
    {x : M} (h : u =ᶠ[𝓝 x] u') : hessTensorAt g u x = hessTensorAt g u' x := by
  unfold hessTensorAt
  rw [hessFun_congr g h]

omit [I.Boundaryless] in
/-- A smooth cutoff supported in an open set and equal to one near a point. -/
theorem exists_smooth_cutoff {O : Set M} (hO : IsOpen O)
    {x₀ : M} (hx : x₀ ∈ O) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ tsupport χ ⊆ O ∧ χ =ᶠ[𝓝 x₀] 1 := by
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    (hO.mem_nhds hx)
  exact ⟨χ, χ.contMDiff, hχ, χ.eventuallyEq_one⟩

omit [FiniteDimensional ℝ F] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- Cutting off a family smooth on `J × O` gives a family smooth on `J' × M`. -/
theorem contMDiffOn_cutoff_mul {J J' : Set ℝ} {O : Set M} (hJ : IsOpen J) (hO : IsOpen O)
    (hJ' : J' ⊆ J) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ) (hsupp : tsupport χ ⊆ O)
    {f : ℝ → M → ℝ} (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (J ×ˢ O)) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry fun σ x => χ x * f σ x)
      (J' ×ˢ univ) := by
  intro p hp
  have hχp : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun q : ℝ × M => χ q.2) p :=
    hχ.contMDiffAt.comp p contMDiffAt_snd
  by_cases hx : p.2 ∈ tsupport χ
  · have hfp : ContMDiffAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) p :=
      hf.contMDiffAt ((hJ.prod hO).mem_nhds ⟨hJ' hp.1, hsupp hx⟩)
    exact (hχp.mul hfp).contMDiffWithinAt
  · have h0 : χ =ᶠ[𝓝 p.2] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
    have h0' : (Function.uncurry fun σ x => χ x * f σ x) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [(continuous_snd.tendsto p).eventually h0] with q hq
      change χ q.2 * f q.1 q.2 = 0
      rw [hq, Pi.zero_apply, zero_mul]
    exact (contMDiffAt_const.congr_of_eventuallyEq h0').contMDiffWithinAt

omit [I.Boundaryless] in
/-- Near each point of `J × O`, families smooth on `J × O` agree germwise with families
smooth on `[s, d] × M`, where `[s, d]` is a neighbourhood of the time. -/
theorem exists_local_model {k : ℕ} {J : Set ℝ} {O : Set M}
    (hJ : IsOpen J) (hO : IsOpen O) {f : ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (J ×ˢ O))
    {y : Fin k → ℝ → M → ℝ}
    (hy : ∀ a, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y a)) (J ×ˢ O))
    {p : ℝ × M} (hp : p ∈ J ×ˢ O) :
    ∃ (s d : ℝ) (f' : ℝ → M → ℝ) (y' : Fin k → ℝ → M → ℝ), s < d ∧ Icc s d ∈ 𝓝 p.1 ∧
      ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f') (Icc s d ×ˢ univ) ∧
      (∀ a, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y' a))
        (Icc s d ×ˢ univ)) ∧
      ∀ᶠ q in 𝓝 p, f q.1 =ᶠ[𝓝 q.2] f' q.1 ∧ ∀ a, y a q.1 =ᶠ[𝓝 q.2] y' a q.1 := by
  obtain ⟨χ, hχ, hsupp, h1⟩ := exists_smooth_cutoff (I := I) hO hp.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ p.1 hp.1
  have hsub : Icc (p.1 - ε / 2) (p.1 + ε / 2) ⊆ J := fun s hs => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2])
  refine ⟨p.1 - ε / 2, p.1 + ε / 2, fun σ x => χ x * f σ x, fun a σ x => χ x * y a σ x,
    by linarith, Icc_mem_nhds (by linarith) (by linarith),
    contMDiffOn_cutoff_mul hJ hO hsub hχ hsupp hf,
    fun a => contMDiffOn_cutoff_mul hJ hO hsub hχ hsupp (hy a), ?_⟩
  filter_upwards [(continuous_snd.tendsto p).eventually h1.eventually_nhds] with q hq
  refine ⟨?_, fun a => ?_⟩
  · filter_upwards [hq] with x hx
    simp only [hx, Pi.one_apply, one_mul]
  · filter_upwards [hq] with x hx
    simp only [hx, Pi.one_apply, one_mul]

/-- The algebraic identity for the Hessian defect of globally smooth ingredients. -/
theorem radialCombination_hessian_identity (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A W σ : ℝ) {f : ℝ → M → ℝ} {y : Fin k → ℝ → M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ (f σ))
    (hy : ∀ a, ContMDiff I 𝓘(ℝ) ∞ (y a σ)) (x : M) :
    hessTensorAt g (radialCombination A W f y σ) x - (2 : ℝ) •
        (metricTensor0S g x - ∑ a : Fin k,
          (differential1FormFun (I := I) (y a σ) x).product
            (differential1FormFun (I := I) (y a σ) x)) =
      (4 * (A - σ)) • hessTensorAt g (f σ) x + (-2 : ℝ) • metricTensorField g x +
        (-2 : ℝ) • ∑ a : Fin k, y a σ x • hessTensorAt g (y a σ) x := by
  unfold radialCombination
  rw [hessTensorAt_affine_sub_sum_sq g hf hy, Finset.sum_add_distrib]
  ext V
  simp only [smul_apply, add_apply, sub_apply, smul_eq_mul,
    metricTensorField_apply, metricTensor0S_apply]
  ring

omit [FiniteDimensional ℝ F] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- The radial combination of smooth families is smooth. -/
theorem contMDiffOn_radialCombination {k : ℕ} (A W : ℝ) {S : Set (ℝ × M)} {f : ℝ → M → ℝ}
    {y : Fin k → ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) S)
    (hy : ∀ a, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y a)) S) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (radialCombination A W f y)) S := by
  have h1 : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p : ℝ × M => 4 * (A - p.1)) S :=
    contMDiffOn_const.mul (contMDiffOn_const.sub contMDiffOn_fst)
  have h2 := h1.mul (hf.sub (contMDiffOn_const (c := W)))
  have h3 : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => ∑ a : Fin k, Function.uncurry (y a) p ^ 2) S :=
    _root_.contMDiffOn_finsetSum (fun a _ => (hy a).pow 2)
  exact h2.sub h3

omit [FiniteDimensional ℝ F] [T2Space M] [I.Boundaryless] in
/-- The static metric as a smooth constant family. -/
theorem contMDiffOn_const_metric_family (g : SmoothRiemannianMetric I M)
    (S : Set (ℝ × M)) :
    ContMDiffOn (𝓘(ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, g.inner p.2⟩ : TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) S :=
  (g.contMDiff.comp contMDiff_snd).contMDiffOn

omit [T2Space M] [I.Boundaryless] in
/-- The static metric tensor is a continuous constant family. -/
theorem metricTensor_const_family_cont (g : SmoothRiemannianMetric I M) {s d : ℝ}
    (hsd : s ≤ d) :
    tensor0SFamilyContinuousOnSet 2 (Icc s d) (fun _ x => metricTensorField g x) :=
  (metricFamilySmoothOn_stationary g (RealTimeInterval.closed s d hsd)).metricTensor_cont

/-- Joint continuity of the Hessian defect for globally smooth ingredients on a closed
time interval. -/
theorem radialCombination_hessian_continuousOn (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A W : ℝ) {s d : ℝ} (hsd : s < d) {f : ℝ → M → ℝ} {y : Fin k → ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (Icc s d ×ˢ univ))
    (hy : ∀ a, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y a))
      (Icc s d ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => normSq0S g p.2 2
      (hessTensorAt g (radialCombination A W f y p.1) p.2 - (2 : ℝ) •
        (metricTensor0S g p.2 - ∑ a : Fin k,
          (differential1FormFun (I := I) (y a p.1) p.2).product
            (differential1FormFun (I := I) (y a p.1) p.2)))) (Icc s d ×ˢ univ) := by
  classical
  have hg := contMDiffOn_const_metric_family g (Icc s d ×ˢ univ)
  have hmetric := metricTensor_const_family_cont g hsd.le
  have hslice (u : ℝ → M → ℝ)
      (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
      (r : ℝ) (hr : r ∈ Icc s d) : ContMDiff I 𝓘(ℝ) ∞ (u r) :=
    contMDiffOn_univ.mp (hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨hr, mem_univ _⟩))
  have hHf := hessTensorAt_family_continuousOn (fun _ => g) (uniqueDiffOn_Icc hsd) hg f hf
  have hHy (a : Fin k) := hessTensorAt_family_continuousOn (fun _ => g) (uniqueDiffOn_Icc hsd)
    hg (y a) (hy a)
  have hcoeff (a : Fin k) : Continuous (fun p : {r : ℝ // r ∈ Icc s d} × M =>
      y a p.1.1 p.2) :=
    (hy a).continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨p.1.2, mem_univ _⟩)
  have hsum (S : Finset (Fin k)) : tensor0SFamilyContinuousOnSet 2 (Icc s d)
      (fun r x => ∑ a ∈ S, y a r x • hessTensorAt g (y a r) x) := by
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, zero_smul] using hmetric.const_smul 0
    | @insert a S ha ih =>
      simpa only [Finset.sum_insert ha] using
        (tensor0SFamilyContinuousOnSet.smul (hcoeff a) (hHy a)).add ih
  have htau : Continuous (fun p : {r : ℝ // r ∈ Icc s d} × M => 4 * (A - p.1.1)) :=
    continuous_const.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
  have hT := ((tensor0SFamilyContinuousOnSet.smul
    (f := fun r (_ : M) => 4 * (A - r)) htau hHf).add
    (hmetric.const_smul (-2))).add ((hsum Finset.univ).const_smul (-2))
  have hT' : tensor0SFamilyContinuousOnSet 2 (Icc s d) (fun r x =>
      hessTensorAt g (radialCombination A W f y r) x - (2 : ℝ) •
        (metricTensor0S g x - ∑ a : Fin k,
          (differential1FormFun (I := I) (y a r) x).product
            (differential1FormFun (I := I) (y a r) x))) := by
    apply hT.congr
    intro r hr x
    exact (radialCombination_hessian_identity g A W r (hslice f hf r hr)
      (fun a => hslice (y a) (hy a) r hr) x).symm
  exact continuousOn_normSq0S_family (s := 2) (J := Icc s d) (fun _ => g) (fun r x =>
      hessTensorAt g (radialCombination A W f y r) x - (2 : ℝ) •
        (metricTensor0S g x - ∑ a : Fin k,
          (differential1FormFun (I := I) (y a r) x).product
            (differential1FormFun (I := I) (y a r) x))) hmetric hT'

omit [T2Space M] in
/-- Joint continuity of the energy defect for smooth ingredients. -/
theorem radialCombination_energy_continuousOn (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A W : ℝ) {J : Set ℝ} {f : ℝ → M → ℝ} {y : Fin k → ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (J ×ˢ univ))
    (hy : ∀ a, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y a)) (J ×ˢ univ)) :
    ContinuousOn (fun p : ℝ × M => |normGradSqFun g (radialCombination A W f y p.1) p.2 -
      4 * radialCombination A W f y p.1 p.2|) (J ×ˢ univ) := by
  have hq := contMDiffOn_radialCombination A W hf hy
  have hE := gradient_norm_sq_continuousOn_family (fun _ => g)
    (contMDiffOn_const_metric_family g (J ×ˢ univ)) (radialCombination A W f y) hq
  exact (hE.sub (continuousOn_const.mul hq.continuousOn)).abs

omit [T2Space M] in
/-- Joint continuity of the pairing defect for smooth ingredients. -/
theorem radialCombination_pairing_continuousOn (g : SmoothRiemannianMetric I M) {k : ℕ}
    (A W : ℝ) {J : Set ℝ} {f : ℝ → M → ℝ} {y : Fin k → ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (J ×ˢ univ))
    (hy : ∀ a, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y a)) (J ×ˢ univ))
    (a : Fin k) :
    ContinuousOn (fun p : ℝ × M => |g.inner p.2 (gradFun g (radialCombination A W f y p.1) p.2)
      (gradFun g (y a p.1) p.2)|) (J ×ˢ univ) :=
  (gradient_inner_continuousOn_family (fun _ => g) (contMDiffOn_const_metric_family g (J ×ˢ univ))
    (radialCombination A W f y) (y a) (contMDiffOn_radialCombination A W hf hy) (hy a)).abs

/-- **Local defect continuity.** For ingredients smooth only on an open space-time set
`J × O`, the three defects of the radial combination are jointly continuous there. -/
theorem radialDefects_continuousOn (g : SmoothRiemannianMetric I M) {k : ℕ} (A W : ℝ)
    {J : Set ℝ} {O : Set M} (hJ : IsOpen J) (hO : IsOpen O) {f : ℝ → M → ℝ}
    {y : Fin k → ℝ → M → ℝ}
    (hf : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry f) (J ×ˢ O))
    (hy : ∀ a, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y a)) (J ×ˢ O)) :
    ContinuousOn (fun p : ℝ × M => normSq0S g p.2 2
        (hessTensorAt g (radialCombination A W f y p.1) p.2 - (2 : ℝ) •
          (metricTensor0S g p.2 - ∑ a : Fin k,
            (differential1FormFun (I := I) (y a p.1) p.2).product
              (differential1FormFun (I := I) (y a p.1) p.2)))) (J ×ˢ O) ∧
      ContinuousOn (fun p : ℝ × M => |normGradSqFun g (radialCombination A W f y p.1) p.2 -
        4 * radialCombination A W f y p.1 p.2|) (J ×ˢ O) ∧
      ∀ a : Fin k, ContinuousOn (fun p : ℝ × M =>
        |g.inner p.2 (gradFun g (radialCombination A W f y p.1) p.2)
          (gradFun g (y a p.1) p.2)|) (J ×ˢ O) := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun a p hp => ?_⟩
  · obtain ⟨s, d, f', y', hsd, hnhds, hf', hy', hev⟩ := exists_local_model hJ hO hf hy hp
    have hN : Icc s d ×ˢ (univ : Set M) ∈ 𝓝 p := prod_mem_nhds hnhds univ_mem
    refine (((radialCombination_hessian_continuousOn g A W hsd hf' hy').continuousAt
      hN).congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [hev] with q hq
    have h1 := hessTensorAt_congr_of_eventuallyEq g (radialCombination_eventuallyEq A W hq.1 hq.2)
    have h2 (a : Fin k) : differential1FormFun (I := I) (y a q.1) q.2 =
        differential1FormFun (I := I) (y' a q.1) q.2 :=
      differential1FormFun_congr_of_eventuallyEq (hq.2 a)
    simp only [h1, h2]
  · obtain ⟨s, d, f', y', hsd, hnhds, hf', hy', hev⟩ := exists_local_model hJ hO hf hy hp
    have hN : Icc s d ×ˢ (univ : Set M) ∈ 𝓝 p := prod_mem_nhds hnhds univ_mem
    refine (((radialCombination_energy_continuousOn g A W hf' hy').continuousAt
      hN).congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [hev] with q hq
    have h0 := radialCombination_eventuallyEq A W hq.1 hq.2
    simp only [normGradSqFun_def, gradFun_congr_of_eventuallyEq g h0, h0.eq_of_nhds]
  · obtain ⟨s, d, f', y', hsd, hnhds, hf', hy', hev⟩ := exists_local_model hJ hO hf hy hp
    have hN : Icc s d ×ˢ (univ : Set M) ∈ 𝓝 p := prod_mem_nhds hnhds univ_mem
    refine (((radialCombination_pairing_continuousOn g A W hf' hy' a).continuousAt
      hN).congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [hev] with q hq
    have h0 := radialCombination_eventuallyEq A W hq.1 hq.2
    simp only [gradFun_congr_of_eventuallyEq g h0, gradFun_congr_of_eventuallyEq g (hq.2 a)]

end Local

/-! ## The window -/

/-- A family whose chart expression is smooth on `J × V` is smooth on `J × c⁻¹(V)`. -/
theorem contMDiffOn_uncurry_of_chart {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N]
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 4))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin 4)) N) {J : Set ℝ}
    {V : Set (EuclideanSpace ℝ (Fin 4))} (hV : V ⊆ c.target) {u : ℝ → N → ℝ}
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => u p.1 (c.symm p.2))
      (J ×ˢ V)) :
    ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (Function.uncurry u) (J ×ˢ (c.symm '' V)) := by
  have hP : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => u p.1 (c.symm p.2)) (J ×ˢ V) := by
    have h := hu.contMDiffOn
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
    exact h
  have hchart : ContMDiffOn (𝓡 4) (𝓡 4) ∞ c c.source :=
    contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)
  have hφ : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)) ∞
      (fun p : ℝ × N => (p.1, c p.2)) (univ ×ˢ c.source) :=
    contMDiffOn_fst.prodMk (hchart.comp contMDiffOn_snd fun p hp => hp.2)
  refine (hP.comp (hφ.mono (prod_mono (subset_univ _) ?_)) ?_).congr ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact c.map_target (hV hz)
  · rintro p ⟨hp1, z, hz, hzp⟩
    refine ⟨hp1, ?_⟩
    change c p.2 ∈ V
    rw [← hzp, c.right_inv (hV hz)]
    exact hz
  · rintro p ⟨-, z, hz, hzp⟩
    change u p.1 p.2 = u p.1 (c.symm (c p.2))
    rw [← hzp, c.right_inv (hV hz)]

section Window
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Joint continuity of the limit defects** on every window of smooth convergence. -/
theorem radialWindowDefectContinuity {k : ℕ} : RadialWindowDefectContinuityStatement.{u} E k := by
  intro X y t L c hc K R
  have hsub : R.nbhd ⊆ c.symm.source := by
    rw [c.symm_source]
    exact R.nbhd_subset
  have hO : IsOpen (c.symm '' R.nbhd) := c.symm.isOpen_image_of_subset_source R.nbhd_open hsub
  have hf := contMDiffOn_uncurry_of_chart hc R.nbhd_subset R.potential_smooth
  have hy (a : Fin k) := contMDiffOn_uncurry_of_chart hc R.nbhd_subset (R.coordinate_smooth a)
  obtain ⟨hH, hE, hP⟩ := radialDefects_continuousOn L.metric L.age L.entropy isOpen_Ioo hO hf hy
  have hφ : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd) :=
    continuous_fst.continuousOn.prodMk
      (c.continuousOn_symm.comp continuous_snd.continuousOn fun p hp => R.nbhd_subset hp.2)
  have hmaps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin 4) => (p.1, c.symm p.2))
      (Ioo (-R.width) R.width ×ˢ R.nbhd) (Ioo (-R.width) R.width ×ˢ (c.symm '' R.nbhd)) :=
    fun p hp => ⟨hp.1, p.2, hp.2, rfl⟩
  have e (σ : ℝ) : R.radialPotential σ =
      radialCombination L.age L.entropy R.potential R.coordinate σ := rfl
  refine ⟨(hH.comp hφ hmaps).congr fun p _ => ?_, (hE.comp hφ hmaps).congr fun p _ => ?_,
    fun a => ((hP a).comp hφ hmaps).congr fun p _ => ?_⟩
  · simp only [Function.comp_apply, RadialWindow.hessianDefect, e]
  · simp only [Function.comp_apply, RadialWindow.energyDefect, e]
  · simp only [Function.comp_apply, RadialWindow.pairingDefect, e]

end Window

/-! ## The limit passage -/

/-- Pulling a nonnegative integrable function back through a measurable embedding of an
open domain only loses mass: the pulled back integral over any set is at most the full
integral. -/
theorem lintegral_comap_domRestrict_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {U : Set α} (hU : MeasurableSet U) {φ : α → β} (hφ : MeasurableEmbedding (U.domRestrict φ))
    (ν : Measure β) {h : β → ℝ} (h0 : ∀ z, 0 ≤ h z) (hi : Integrable h ν) (S : Set α) :
    ∫⁻ x in S, ENNReal.ofReal (h (φ x)) ∂(Measure.map Subtype.val (ν.comap (U.domRestrict φ)))
      ≤ ENNReal.ofReal (∫ z, h z ∂ν) := by
  have hι := MeasurableEmbedding.subtype_coe hU
  calc ∫⁻ x in S, ENNReal.ofReal (h (φ x)) ∂(Measure.map Subtype.val (ν.comap (U.domRestrict φ)))
      ≤ ∫⁻ x, ENNReal.ofReal (h (φ x)) ∂(Measure.map Subtype.val
          (ν.comap (U.domRestrict φ))) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ w, ENNReal.ofReal (h (U.domRestrict φ w)) ∂(ν.comap (U.domRestrict φ)) :=
        hι.lintegral_map _
    _ = ∫⁻ z, ENNReal.ofReal (h z) ∂(Measure.map (U.domRestrict φ)
          (ν.comap (U.domRestrict φ))) :=
        (hφ.lintegral_map (μ := ν.comap (U.domRestrict φ)) (fun z => ENNReal.ofReal (h z))).symm
    _ = ∫⁻ z in range (U.domRestrict φ), ENNReal.ofReal (h z) ∂ν := by rw [hφ.map_comap]
    _ ≤ ∫⁻ z, ENNReal.ofReal (h z) ∂ν := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (∫ z, h z ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0)).symm

/-- Translating a window lower integral into the row window integral. -/
theorem rowWindowIntegral_eq_shift (G : ℝ → ℝ) (τ σ₀ σ₁ : ℝ) :
    rowWindowIntegral G τ σ₀ σ₁ = ∫⁻ σ in Icc σ₀ σ₁, ENNReal.ofReal (G (τ + σ)) := by
  unfold rowWindowIntegral
  rw [← image_const_add_Icc, ← (measurePreserving_add_left volume τ).setLIntegral_comp_emb
    (MeasurableEquiv.addLeft τ).measurableEmbedding]

/-- **Time assembly.** Slice bounds holding uniformly in time, up to an arbitrarily small
error, integrate to a bound by the `liminf` of the row window integrals. -/
theorem lintegral_le_liminf_rowWindowIntegral {Λ : ℝ → ℝ≥0∞} {G : ℕ → ℝ → ℝ} {τ : ℕ → ℝ}
    {σ₀ σ₁ : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁,
      Λ σ ≤ ENNReal.ofReal (G i (τ i + σ)) + ENNReal.ofReal ε) :
    ∫⁻ σ in Icc σ₀ σ₁, Λ σ ≤ liminf (fun i => rowWindowIntegral (G i) (τ i) σ₀ σ₁) atTop := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hℓ : 0 < |σ₁ - σ₀| + 1 := by positivity
  have hε0 : (0 : ℝ) < ε := by exact_mod_cast hε
  have hε' : 0 < (ε : ℝ) / (|σ₁ - σ₀| + 1) := div_pos hε0 hℓ
  have hlen : volume (Icc σ₀ σ₁) * ENNReal.ofReal ((ε : ℝ) / (|σ₁ - σ₀| + 1)) ≤ ε := by
    rw [Real.volume_Icc, ← ENNReal.ofReal_mul' hε'.le, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hle : σ₁ - σ₀ ≤ |σ₁ - σ₀| + 1 := (le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)
    calc (σ₁ - σ₀) * ((ε : ℝ) / (|σ₁ - σ₀| + 1))
        ≤ (|σ₁ - σ₀| + 1) * ((ε : ℝ) / (|σ₁ - σ₀| + 1)) :=
          mul_le_mul_of_nonneg_right hle hε'.le
      _ = ε := mul_div_cancel₀ _ hℓ.ne'
  have hev : ∀ᶠ i in atTop, (∫⁻ σ in Icc σ₀ σ₁, Λ σ) - ε ≤
      rowWindowIntegral (G i) (τ i) σ₀ σ₁ := by
    filter_upwards [h _ hε'] with i hi
    rw [tsub_le_iff_right, rowWindowIntegral_eq_shift]
    calc ∫⁻ σ in Icc σ₀ σ₁, Λ σ
        ≤ ∫⁻ σ in Icc σ₀ σ₁, (ENNReal.ofReal (G i (τ i + σ)) +
            ENNReal.ofReal ((ε : ℝ) / (|σ₁ - σ₀| + 1))) :=
          setLIntegral_mono' measurableSet_Icc hi
      _ = (∫⁻ σ in Icc σ₀ σ₁, ENNReal.ofReal (G i (τ i + σ))) +
            ∫⁻ _ in Icc σ₀ σ₁, ENNReal.ofReal ((ε : ℝ) / (|σ₁ - σ₀| + 1)) :=
          lintegral_add_right _ measurable_const
      _ ≤ (∫⁻ σ in Icc σ₀ σ₁, ENNReal.ofReal (G i (τ i + σ))) + ε := by
          rw [setLIntegral_const, mul_comm]
          gcongr
  exact tsub_le_iff_right.mp (le_liminf_of_le (by isBoundedDefault) hev)

section LimitPassage
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

namespace ClosedUnitRicciSource
variable (X : ClosedUnitRicciSource.{u} E) {k : ℕ} (w : Fin k → ℝ → X.data.M → ℝ)

/-- The row Hessian defect integrand `|∇²q - 2(g - Σ dyₐ ⊗ dyₐ)|²` at time `s`. -/
def radialHessianIntegrand (s : ℝ) (x : X.data.M) : ℝ :=
  normSq0S (X.data.S.base.metric s) x 2
    (hessTensorAt (X.data.S.base.metric s)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint w s) x -
      (2 : ℝ) • (metricTensor0S (X.data.S.base.metric s) x - ∑ a : Fin k,
        (differential1FormFun (I := 𝓘(ℝ, E)) (w a s) x).product
          (differential1FormFun (I := 𝓘(ℝ, E)) (w a s) x)))

/-- The row energy defect integrand `||∇q|² - 4q|` at time `s`. -/
def radialEnergyIntegrand (s : ℝ) (x : X.data.M) : ℝ :=
  |normGradSqFun (X.data.S.base.metric s)
      (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint w s) x -
    4 * almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint w s x|

/-- The row pairing defect integrand `|⟨∇q, ∇yₐ⟩|` at time `s`. -/
def radialPairingIntegrand (a : Fin k) (s : ℝ) (x : X.data.M) : ℝ :=
  |(X.data.S.base.metric s).inner x
      (gradientFun (X.data.S.base.metric s)
        (almostRadialPotential X.data.S.base.metric X.kernel X.time 1 X.data.basepoint w s) x)
      (gradientFun (X.data.S.base.metric s) (w a s) x)|

/-- The row conjugate measure at time `s`. -/
abbrev rowMeasure (s : ℝ) : Measure X.data.M :=
  conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s

end ClosedUnitRicciSource

namespace SplitStaticLimit
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ}

/-- The row conjugate measure at time `s` pulled back to the limit through the `i`-th
chart, as in the compact-test field of `SplitStaticLimit`. -/
def pullbackMeasure (L : SplitStaticLimit k X y t) (i : ℕ) (s : ℝ) :
    @Measure L.Limit (borel L.Limit) :=
  letI : MeasurableSpace L.Limit := borel L.Limit
  Measure.map Subtype.val (((X (L.subsequence i)).rowMeasure s).comap
    ((L.domain i).domRestrict (L.chart i)))

end SplitStaticLimit

namespace RadialWindow
variable {k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
  {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ} {t : ℕ → ℝ} {L : SplitStaticLimit k X y t}
  {c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))}
  {K : Set (EuclideanSpace ℝ (Fin 4))}

/-- The limit slice integral of a defect over `c⁻¹(K')` at time `σ`. -/
def sliceIntegral (R : RadialWindow L c K) (D : ℝ → L.Limit → ℝ) (σ : ℝ)
    (K' : Set (EuclideanSpace ℝ (Fin 4))) : ℝ≥0∞ :=
  letI : MeasurableSpace L.Limit := borel L.Limit
  ∫⁻ x in c.symm '' K', ENNReal.ofReal (R.density σ x * D σ x)
    ∂riemannianVolumeMeasure (𝓡 4) L.Limit L.metric

/-- The `i`-th row slice integral of a row integrand over `c⁻¹(K')` at time `t + σ`,
against the pulled back row conjugate measure. -/
def rowSliceIntegral (_R : RadialWindow L c K) (i : ℕ)
    (D : ℝ → (X (L.subsequence i)).data.M → ℝ) (σ : ℝ)
    (K' : Set (EuclideanSpace ℝ (Fin 4))) : ℝ≥0∞ :=
  letI : MeasurableSpace L.Limit := borel L.Limit
  ∫⁻ x in c.symm '' K', ENNReal.ofReal (D (t (L.subsequence i) + σ) (L.chart i x))
    ∂L.pullbackMeasure i (t (L.subsequence i) + σ)

end RadialWindow

/-- **Child (row regularity).** On every split static row the three row defect integrands
are integrable against the row conjugate measure at every time of the window
`(t - 1/2, t + 1/2)`. -/
def RadialRowIntegrandIntegrableStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (i : ℕ) (σ : ℝ), σ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) →
    Integrable ((X i).radialHessianIntegrand (y i) (t i + σ)) ((X i).rowMeasure (t i + σ)) ∧
      Integrable ((X i).radialEnergyIntegrand (y i) (t i + σ)) ((X i).rowMeasure (t i + σ)) ∧
      ∀ a : Fin k, Integrable ((X i).radialPairingIntegrand (y i) a (t i + σ))
        ((X i).rowMeasure (t i + σ))

/-- **Row regularity.** At each time of the window the row defect integrands are
continuous on the closed row, hence integrable against the conjugate probability
measure. -/
theorem radialRowIntegrandIntegrable {k : ℕ} : RadialRowIntegrandIntegrableStatement.{u} E k := by
  intro A X δ y hrows t hage i σ hσ
  have hδ := hrows.tolerance_pos i
  have hinv : 4 ≤ (δ i)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ]
    linarith [hrows.tolerance_le i]
  have hband : t i + σ ∈ Icc (splittingStart (X i).time (δ i) 1)
      (splittingEnd (X i).time (δ i) 1) := by
    simp only [splittingStart, splittingEnd, one_pow, mul_one]
    constructor <;> linarith [(hage i).1, (hage i).2, hσ.1, hσ.2, hrows.tolerance_le i]
  have hT : t i + σ < (X i).time := by linarith [(hage i).1, hσ.2]
  have hstart : (X i).kernelStart ≤ t i + σ := (hrows.kernel_start i).trans hband.1
  have hkp := kernelPotential_contMDiff (X i).isKernel hstart hT le_rfl (X i).data.basepoint
  have hyc (a : Fin k) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (y i a (t i + σ)) :=
    splitting_component_contMDiff ((hrows.split i).smooth a) hband
  have _ := (X i).isKernel.isProbabilityMeasure_conjugate hstart hT.le le_rfl
    (X i).data.basepoint
  let f : ℝ → (X i).data.M → ℝ := fun _ => kernelPotential (X i).data.S.base.metric
    (X i).kernel (t i + σ) (X i).time (X i).data.basepoint
  let w : Fin k → ℝ → (X i).data.M → ℝ := fun a _ => y i a (t i + σ)
  have hf : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry f) univ :=
    (hkp.comp contMDiff_snd).contMDiffOn
  have hw (a : Fin k) : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (Function.uncurry (w a)) univ :=
    ((hyc a).comp contMDiff_snd).contMDiffOn
  have hint (F : (X i).data.M → ℝ) (hF : Continuous F) :
      Integrable F ((X i).rowMeasure (t i + σ)) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hslice : Continuous (fun x : (X i).data.M => (t i + σ, x)) :=
    continuous_const.prodMk continuous_id
  refine ⟨hint _ ?_, hint _ ?_, fun a => hint _ ?_⟩
  · have hc := radialCombination_hessian_continuousOn ((X i).data.S.base.metric (t i + σ))
      (X i).time (pointedNashEntropy (X i).data.S.base.metric (X i).kernel
        ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint)
      (s := t i + σ - 1) (d := t i + σ + 1) (by linarith) (hf.mono (subset_univ _))
      (fun a => (hw a).mono (subset_univ _))
    exact (hc.comp_continuous hslice fun x => ⟨⟨by linarith, by linarith⟩, mem_univ x⟩).congr
      fun _ => rfl
  · have hc := radialCombination_energy_continuousOn ((X i).data.S.base.metric (t i + σ))
      (X i).time (pointedNashEntropy (X i).data.S.base.metric (X i).kernel
        ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint)
      (J := univ) (hf.mono (subset_univ _)) (fun a => (hw a).mono (subset_univ _))
    exact (hc.comp_continuous hslice fun x => ⟨mem_univ _, mem_univ x⟩).congr fun _ => rfl
  · have hc := radialCombination_pairing_continuousOn ((X i).data.S.base.metric (t i + σ))
      (X i).time (pointedNashEntropy (X i).data.S.base.metric (X i).kernel
        ((X i).time - 1 ^ 2) (X i).time (X i).data.basepoint)
      (J := univ) (hf.mono (subset_univ _)) (fun a => (hw a).mono (subset_univ _)) a
    exact (hc.comp_continuous hslice fun x => ⟨mem_univ _, mem_univ x⟩).congr fun _ => rfl

/-- **Child (chart convergence).** On every window of smooth convergence, for every
compact time interval and compact chart set, the limit slice integrals are, uniformly in
time and up to any error `ε`, eventually at most the row slice integrals pulled back
through the charts. -/
def RadialWindowChartConvergenceStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (δ : ℕ → ℝ)
    (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ), SplitStaticRows k A X δ y →
  (∀ i, IsAlmostSelfsimilar (X i).data.S (X i).kernel (X i).time (δ i) 1
    (X i).data.basepoint) →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ (L : SplitStaticLimit k X y t) (c : OpenPartialHomeomorph L.Limit (EuclideanSpace ℝ (Fin 4))),
    c ∈ atlas (EuclideanSpace ℝ (Fin 4)) L.Limit →
  ∀ (K : Set (EuclideanSpace ℝ (Fin 4))) (R : RadialWindow L c K),
  ∀ σ₀ σ₁ : ℝ, -R.width < σ₀ → σ₁ < R.width →
  ∀ K' ⊆ R.nbhd, IsCompact K' → ∀ ε : ℝ, 0 < ε →
  ∀ᶠ i in atTop, ∀ σ ∈ Icc σ₀ σ₁,
    R.sliceIntegral R.hessianDefect σ K' ≤
        R.rowSliceIntegral (R.subsequence i)
          ((X (L.subsequence (R.subsequence i))).radialHessianIntegrand
            (y (L.subsequence (R.subsequence i)))) σ K' + ENNReal.ofReal ε ∧
      R.sliceIntegral R.energyDefect σ K' ≤
        R.rowSliceIntegral (R.subsequence i)
          ((X (L.subsequence (R.subsequence i))).radialEnergyIntegrand
            (y (L.subsequence (R.subsequence i)))) σ K' + ENNReal.ofReal ε ∧
      ∀ a : Fin k, R.sliceIntegral (R.pairingDefect a) σ K' ≤
        R.rowSliceIntegral (R.subsequence i)
          ((X (L.subsequence (R.subsequence i))).radialPairingIntegrand
            (y (L.subsequence (R.subsequence i))) a) σ K' + ENNReal.ofReal ε

/-- **Limit passage**, closed over the chart-convergence child. -/
theorem radialWindowDefectLimit_of_children {k : ℕ}
    (hconv : RadialWindowChartConvergenceStatement.{u} E k) :
    RadialWindowDefectLimitStatement.{u} E k := by
  have hint := radialRowIntegrandIntegrable (E := E) (k := k)
  intro hdim A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c
  let _ : MeasurableSpace L.Limit := borel L.Limit
  have _ : BorelSpace L.Limit := ⟨rfl⟩
  have hw := R.width_le
  have hconv' := hconv hdim A X δ y hrows hself t hage L c hc K R σ₀ σ₁ h0 h1 K' hK' hK'c
  have hwin (σ : ℝ) (hσ : σ ∈ Icc σ₀ σ₁) : σ ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hdom (i : ℕ) (s : ℝ) (D : (X (L.subsequence (R.subsequence i))).data.M → ℝ)
      (hD0 : ∀ x, 0 ≤ D x)
      (hDi : Integrable D ((X (L.subsequence (R.subsequence i))).rowMeasure s)) :
      ∫⁻ x in c.symm '' K', ENNReal.ofReal (D (L.chart (R.subsequence i) x))
        ∂L.pullbackMeasure (R.subsequence i) s ≤
        ENNReal.ofReal (∫ x, D x ∂(X (L.subsequence (R.subsequence i))).rowMeasure s) :=
    lintegral_comap_domRestrict_le ((L.domain_open _).measurableSet)
      (L.chart_embedding (R.subsequence i)) _ hD0 hDi _
  refine ⟨lintegral_le_liminf_rowWindowIntegral fun ε hε => ?_,
    lintegral_le_liminf_rowWindowIntegral fun ε hε => ?_,
    fun a => lintegral_le_liminf_rowWindowIntegral fun ε hε => ?_⟩
  · filter_upwards [hconv' ε hε] with i hi σ hσ
    refine (hi σ hσ).1.trans (add_le_add_left ?_ _)
    exact hdom i _ _ (fun _ => normSq0S_nonneg _ _ _ _)
      (hint A X δ y hrows t hage _ σ (hwin σ hσ)).1
  · filter_upwards [hconv' ε hε] with i hi σ hσ
    refine (hi σ hσ).2.1.trans (add_le_add_left ?_ _)
    exact hdom i _ _ (fun _ => abs_nonneg _) (hint A X δ y hrows t hage _ σ (hwin σ hσ)).2.1
  · filter_upwards [hconv' ε hε] with i hi σ hσ
    refine ((hi σ hσ).2.2 a).trans (add_le_add_left ?_ _)
    exact hdom i _ _ (fun _ => abs_nonneg _) ((hint A X δ y hrows t hage _ σ (hwin σ hσ)).2.2 a)

/-- **Row-bound transfer**, closed over the chart-convergence child alone. -/
theorem radialWindowTransfer_of_chartConvergence {k : ℕ}
    (hconv : RadialWindowChartConvergenceStatement.{u} E k) :
    RadialWindowTransferStatement.{u} E k :=
  radialWindowTransfer_of_children (radialWindowDefectLimit_of_children hconv)
    radialWindowDefectContinuity

end LimitPassage

end RicciFlow.Bamler.Structure
