/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Semigroup
import RicciFlow.Analysis.Parabolic.AdjointDissipation
import RicciFlow.Geometry.Operator.HeatBochner
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import DifferentialGeometry.Tensor.RSTensor.Evaluation
import RicciFlow.Geometry.Operator.IntrinsicHessian
/-!
# GradientComparison

Actual Bochner cancellation, moving kernel expectation derivatives and
gradient contraction on super Ricci flows. The same supplied K provides all
weak endpoints. The super-Ricci hypothesis is the actual scalar metric
derivative inequality. No kernel existence or full signed energy-interpolation
endpoint theorem is asserted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A genuine smooth-interior heat subsolution is below the same kernel's
evolution of its continuous initial value. Both weak endpoints are derived. -/
theorem subsolution_le_kernelEvolution
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (huc : ContinuousOn (Function.uncurry u) (Icc s t ×ˢ univ))
    (hsub : ∀ r ∈ Ioo s t, ∀ y : M,
      deriv (fun q => u q y) r - laplacian (LeviCivita (g r)) (g r) (u r) y ≤ 0)
    (x : M) : u t x ≤ kernelEvolution g K s (u s) t x := by
  let ν := conjugateKernelFiniteFamily g K hK htb x
  have h := adjoint_density_subsolution_dissipation hst g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htb⟩, hp.2⟩))
    (fun r y => K x t y r) u
    ((hK.smooth.contMDiff_earlier htb x).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2⟩, hp.2⟩)) hu huc
    (fun r hr y => (hK.positive r t (has.trans hr.1.le) hr.2 htb x y).le)
    (fun r hr y => hK.adjoint_hasDerivAt ⟨has.trans_lt hr.1, hr.2⟩ htb x y)
    ν (diracProba x).toFiniteMeasure
    (fun r hr => by rw [coe_conjugateKernelFiniteFamily hK htb x
      ⟨has.trans hr.1.le,hr.2.le⟩,conjugateKernelMeasure_of_lt g K hr.2];rfl)
    (hK.tendsto_conjugateKernelFiniteFamily_left hg has hst htb x)
    (hK.tendsto_conjugateKernelFiniteFamily_right hg (has.trans_lt hst) htb x) hsub
  have hn : 0 ≤ ∫ r in s..t, ∫ y,
      laplacian (LeviCivita (g r)) (g r) (u r) y - deriv (fun q => u q y) r
        ∂(ν r : Measure M) := by
    apply intervalIntegral.integral_nonneg_of_ae_restrict hst.le
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact integral_nonneg (fun y => sub_nonneg.mpr (sub_nonpos.mp (hsub r hr y)))
  rw [h.2,coe_conjugateKernelFiniteFamily hK htb x ⟨has,hst.le⟩] at hn
  have hd : (∫ y, u t y ∂((diracProba x).toFiniteMeasure : Measure M)) = u t x := by
    change (∫ y, u t y ∂Measure.dirac x) = _
    rw [integral_dirac]
  rw [hd,← hK.kernelEvolution_eq_integral has hst.le htb] at hn
  linarith

omit [CompactSpace M] in
/-- The exact intrinsic Bochner identity with the actual metric derivative.
Only interior time derivatives occur, and no curvature sign is required. -/
theorem heat_gradient_sq_evolution
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hr : r ∈ Ioo s t)
    (hforward : ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (x : M) :
    deriv (fun q => (g q).inner x (gradientFun (g q) (u q) x)
      (gradientFun (g q) (u q) x)) r -
      laplacian (LeviCivita (g r)) (g r)
        (fun y => (g r).inner y (gradientFun (g r) (u r) y)
          (gradientFun (g r) (u r) y)) x =
      -2 * normSq0S (g r) x 2 (hessTensorAt (g r) (u r) x) -
        (deriv (fun q => (g q).inner x (gradientFun (g r) (u r) x)
          (gradientFun (g r) (u r) x)) r +
          2 * ricciTensor (g r) x (gradientFun (g r) (u r) x)
            (gradientFun (g r) (u r) x)) := by
  let Q : Tensor0SSpace 2 I x :=
    (-1/2 : ℝ) • deriv (fun q => metricTensorField (g q) x) r
  have hd (X Y : TangentSpace I x) :
      HasDerivAt (fun q => (g q).inner x X Y)
        ((deriv (fun q => metricTensorField (g q) x) r) (vec2 X Y)) r := by
    have hm := ((metricTensorField_contDiffOn_time g (Icc a b) hg.contMDiffOn x).contDiffAt
      (Icc_mem_nhds (has.trans_lt hr.1) (hr.2.trans_le htb))).differentiableAt (by simp)
    have he := (tensor0SEvalCLM (vec2 X Y)).hasFDerivAt.comp_hasDerivAt r hm.hasDerivAt
    change HasDerivAt (fun q => (metricTensorField (g q) x) (vec2 X Y))
      ((deriv (fun q => metricTensorField (g q) x) r) (vec2 X Y)) r at he
    simpa only [metricTensorField_apply,
      vec2, Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] using he
  have hgd (X Y : TangentSpace I x) :
      HasDerivAt (fun q => (g q).inner x X Y) (-2 * Q (vec2 X Y)) r := by
    have he : -2 * Q (vec2 X Y) =
        (deriv (fun q => metricTensorField (g q) x) r) (vec2 X Y) := by
      dsimp only [Q]
      rw [smul_apply]
      simp only [smul_eq_mul]
      ring
    rw [he]
    exact hd X Y
  have huf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u r) := by
    rw [← contMDiffOn_univ]
    exact hu.comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun y _ => ⟨hr,mem_univ y⟩)
  have h := heat_norm_gradient_evolution isOpen_Ioo hr g (hu.of_le (by simp))
    huf x Q hgd hforward
  rw [hessianSec_eq_hessTensorAt] at h
  dsimp only [Q] at h
  rw [smul_apply,metricRicciAt_apply_eq_ricciTensor] at h
  simp only [smul_eq_mul] at h
  rw [← (hd (gradientFun (g r) (u r) x) (gradientFun (g r) (u r) x)).deriv] at h
  change deriv (fun q => (g q).inner x (gradientFun (g q) (u q) x)
    (gradientFun (g q) (u q) x)) r -
      laplacian (LeviCivita (g r)) (g r)
        (fun y => (g r).inner y (gradientFun (g r) (u r) y)
          (gradientFun (g r) (u r) y)) x = _ at h
  linarith

omit [CompactSpace M] in
/-- The actual super-Ricci derivative inequality gives the canonical pointwise
Bochner inequality, using the full nonpositive Hessian-square remainder. -/
theorem heat_gradient_sq_subsolution_of_superRicci
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hr : r ∈ Ioo s t)
    (hforward : ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    deriv (fun q => (g q).inner x (gradientFun (g q) (u q) x)
      (gradientFun (g q) (u q) x)) r -
      laplacian (LeviCivita (g r)) (g r)
        (fun y => (g r).inner y (gradientFun (g r) (u r) y)
          (gradientFun (g r) (u r) y)) x ≤ 0 := by
  rw [heat_gradient_sq_evolution hg has htb u hu hr hforward x]
  have hs := hSR x (gradientFun (g r) (u r) x)
  have hn := normSq0S_nonneg (g r) x 2 (hessTensorAt (g r) (u r) x)
  linarith

/-- Gradient contraction for the same actual heat evolution on every subinterval.
Smooth initial data justify the initial gradient; no comparison law is assumed. -/
theorem kernelEvolution_gradient_sq_le
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hSR : ∀ q ∈ Ioo r t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    (g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
      (gradientFun (g t) (kernelEvolution g K s φ t) x) ≤
    kernelEvolution g K r (fun y => (g r).inner y
      (gradientFun (g r) (kernelEvolution g K s φ r) y)
      (gradientFun (g r) (kernelEvolution g K s φ r) y)) t x := by
  rcases hrt.eq_or_lt with he | hrt
  · subst t
    rw [kernelEvolution_self]
  · have hs : s ∈ Ico a b := ⟨has,hsr.trans_lt (hrt.trans_le htb)⟩
    have hu := hK.smoothInitial s hs φ hφ
    have hui : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry (kernelEvolution g K s φ)) (Ioo r t ×ˢ univ) :=
      hu.mono (fun p hp => ⟨⟨hsr.trans hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)
    apply subsolution_le_kernelEvolution hK hg (has.trans hsr) hrt htb
      (fun q y => (g q).inner y (gradientFun (g q) (kernelEvolution g K s φ q) y)
        (gradientFun (g q) (kernelEvolution g K s φ q) y))
    · exact gradSq_joint g isOpen_Ioo
        (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
          (fun p hp => ⟨⟨has.trans (hsr.trans hp.1.1.le), hp.1.2.le.trans htb⟩, hp.2⟩))
        _ hui
    · exact gradient_norm_sq_continuousOn_family g
        (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans (hsr.trans hp.1.1),hp.1.2.trans htb⟩,hp.2⟩))
        _ (hu.mono (fun p hp => ⟨⟨hsr.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
    · intro q hq y
      exact heat_gradient_sq_subsolution_of_superRicci hg (has.trans hsr) htb
        _ hui hq (fun z => (hK.solvesContinuousData s hs φ hφ.continuous).equation q
          ⟨hsr.trans_lt hq.1,hq.2.trans_le htb⟩ z) (hSR q hq) y
/-- The derivative of an actual moving kernel expectation is its actual
parabolic residual. This is an interior identity and imposes no endpoint jets. -/
theorem kernelEvolution_moving_hasDerivAt
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (htb : t ≤ b) (hr : r ∈ Ioo s t)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (x : M) :
    HasDerivAt (fun q => kernelEvolution g K q (u q) t x)
      (kernelEvolution g K r (fun y => deriv (fun q => u q y) r -
        laplacian (LeviCivita (g r)) (g r) (u r) y) t x) r := by
  have h := integral_mul_hasDerivAt_of_adjoint_heat isOpen_Ioo hr g
    (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le, hp.1.2.le.trans htb⟩, hp.2⟩))
    hu ((hK.smooth.contMDiff_earlier htb x).mono
      (fun p hp => ⟨⟨has.trans hp.1.1.le,hp.1.2⟩,hp.2⟩))
    (fun y => hK.adjoint_hasDerivAt ⟨has.trans_lt hr.1,hr.2⟩ htb x y)
  have he : (∫ y, (deriv (fun q => u q y) r -
      laplacian (LeviCivita (g r)) (g r) (u r) y) * K x t y r
        ∂riemannianMeasureFamily g r) =
      kernelEvolution g K r (fun y => deriv (fun q => u q y) r -
        laplacian (LeviCivita (g r)) (g r) (u r) y) t x := by
    simp only [kernelEvolution,ite_eq_right hr.2.ne']
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => mul_comm _ _)
  rw [he] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq
  simp only [kernelEvolution,ite_eq_right hq.2.ne']
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => mul_comm _ _)

/-- An actual heat subsolution has nonincreasing expectation under the same
backward kernel family, continuously through both physical endpoints. -/
theorem kernelEvolution_subsolution_antitoneOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (huc : ContinuousOn (Function.uncurry u) (Icc s t ×ˢ univ))
    (hsub : ∀ r ∈ Ioo s t, ∀ y : M,
      deriv (fun q => u q y) r - laplacian (LeviCivita (g r)) (g r) (u r) y ≤ 0)
    (x : M) : AntitoneOn (fun r => kernelEvolution g K r (u r) t x) (Icc s t) := by
  have hc : ContinuousOn (fun r => kernelEvolution g K r (u r) t x) (Icc s t) := by
    apply (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
      (J := Icc s t) (fun r hr => ⟨has.trans hr.1,hr.2⟩) u huc).congr
    intro r hr
    exact hK.kernelEvolution_eq_integral (has.trans hr.1) hr.2 htb x _
  apply antitoneOn_of_deriv_nonpos (convex_Icc s t) hc
  · intro r hr
    rw [interior_Icc] at hr
    have hd := (kernelEvolution_moving_hasDerivAt hK hg has htb hr u hu x).differentiableAt
    exact hd.differentiableWithinAt
  · intro r hr
    rw [interior_Icc] at hr
    rw [(kernelEvolution_moving_hasDerivAt hK hg has htb hr u hu x).deriv,
      hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb]
    exact integral_nonpos (hsub r hr)

/-- The actual observed heat energy decreases on the original closed interval
under the genuine super-Ricci metric derivative inequality. -/
theorem kernelHeatEnergy_antitoneOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) : AntitoneOn (kernelHeatEnergy g K s t φ x) (Icc s t) := by
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  have hu := hK.smoothInitial s hs φ hφ
  have hui : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Ioo s t ×ˢ univ) :=
    hu.mono (fun p hp => ⟨⟨hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)
  apply kernelEvolution_subsolution_antitoneOn hK hg has hst htb
    (fun q y => (g q).inner y (gradientFun (g q) (kernelEvolution g K s φ q) y)
      (gradientFun (g q) (kernelEvolution g K s φ q) y))
  · exact gradSq_joint g isOpen_Ioo
      (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
        (fun p hp => ⟨⟨has.trans hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)) _ hui
  · exact gradient_norm_sq_continuousOn_family g
      (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
      _ (hu.mono (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
  · intro q hq y
    exact heat_gradient_sq_subsolution_of_superRicci hg has htb _ hui hq
      (fun z => (hK.solvesContinuousData s hs φ hφ.continuous).equation q
        ⟨hq.1,hq.2.trans_le htb⟩ z) (hSR q hq) y

/-- An actual heat subsolution has nonincreasing expectation under the same
backward kernel family, through the terminal endpoint.
No initial continuity of the test is required. -/
theorem kernelEvolution_subsolution_antitoneOn_Ioc
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (huc : ContinuousOn (Function.uncurry u) (Ioc s t ×ˢ univ))
    (hsub : ∀ r ∈ Ioo s t, ∀ y : M,
      deriv (fun q => u q y) r - laplacian (LeviCivita (g r)) (g r) (u r) y ≤ 0)
    (x : M) : AntitoneOn (fun r => kernelEvolution g K r (u r) t x) (Ioc s t) := by
  have hc : ContinuousOn (fun r => kernelEvolution g K r (u r) t x) (Ioc s t) := by
    apply (hK.continuousOn_conjugate_moving_integral hg (has.trans_lt hst) htb x
      (J := Ioc s t) (fun r hr => ⟨has.trans hr.1.le,hr.2⟩) u huc).congr
    intro r hr
    exact hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2 htb x _
  apply antitoneOn_of_deriv_nonpos (convex_Ioc s t) hc
  · intro r hr
    rw [interior_Ioc] at hr
    have hd := (kernelEvolution_moving_hasDerivAt hK hg has htb hr u hu x).differentiableAt
    exact hd.differentiableWithinAt
  · intro r hr
    rw [interior_Ioc] at hr
    rw [(kernelEvolution_moving_hasDerivAt hK hg has htb hr u hu x).deriv,
      hK.kernelEvolution_eq_integral (has.trans hr.1.le) hr.2.le htb]
    exact integral_nonpos (hsub r hr)

/-- The actual observed heat energy decreases on the positive-time interval
under the genuine super-Ricci metric derivative inequality. -/
theorem kernelHeatEnergy_antitoneOn_positive
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) : AntitoneOn (kernelHeatEnergy g K s t φ x) (Ioc s t) := by
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  have hu := hK.smoothPositiveTimeData s hs φ hφ
  have hui : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Ioo s t ×ˢ univ) :=
    hu.mono (fun p hp => ⟨⟨hp.1.1,hp.1.2.le.trans htb⟩,hp.2⟩)
  apply kernelEvolution_subsolution_antitoneOn_Ioc hK hg has hst htb
    (fun q y => (g q).inner y (gradientFun (g q) (kernelEvolution g K s φ q) y)
      (gradientFun (g q) (kernelEvolution g K s φ q) y))
  · exact gradSq_joint g isOpen_Ioo
      (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
        (fun p hp => ⟨⟨has.trans hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)) _ hui
  · exact gradient_norm_sq_continuousOn_family g
      (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1.le,hp.1.2.trans htb⟩,hp.2⟩))
      _ (hu.mono (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
  · intro q hq y
    exact heat_gradient_sq_subsolution_of_superRicci hg has htb _ hui hq
      (fun z => (hK.solvesContinuousData s hs φ hφ).equation q
        ⟨hq.1,hq.2.trans_le htb⟩ z) (hSR q hq) y

/-- Both endpoint-safe gradient comparisons for the same smooth-data heat
solution, including equality at either zero-length subinterval. -/
theorem kernelEvolution_gradient_comparisons
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsr : s ≤ r) (hrt : r ≤ t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    ((g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
      (gradientFun (g t) (kernelEvolution g K s φ t) x) ≤
      kernelEvolution g K r (fun y => (g r).inner y
        (gradientFun (g r) (kernelEvolution g K s φ r) y)
        (gradientFun (g r) (kernelEvolution g K s φ r) y)) t x) ∧
    ((g r).inner x (gradientFun (g r) (kernelEvolution g K s φ r) x)
      (gradientFun (g r) (kernelEvolution g K s φ r) x) ≤
      kernelEvolution g K s (fun y => (g s).inner y
        (gradientFun (g s) φ y) (gradientFun (g s) φ y)) r x) := by
  refine ⟨kernelEvolution_gradient_sq_le hK hg has hsr hrt htb φ hφ
    (fun q hq => hSR q ⟨hsr.trans_lt hq.1,hq.2⟩) x, ?_⟩
  have h := kernelEvolution_gradient_sq_le hK hg has le_rfl hsr (hrt.trans htb) φ hφ
    (fun q hq => hSR q ⟨hq.1,hq.2.trans_le hrt⟩) x
  have hi : kernelEvolution g K s φ s = φ := funext (kernelEvolution_self g K s φ)
  simpa only [hi] using h

end RicciFlow.Analysis.Heat.Evolving
