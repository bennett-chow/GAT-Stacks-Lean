/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Analysis.Heat.Evolving.KernelEntropy
import RicciFlow.Geometry.Operator.HeatInformation
/-!
# Actual heat information comparison

The actual metric derivative gives the full signed pointwise information identity.
On a super Ricci flow the observed information decreases, on positive times for
continuous nonnegative data and through initial time for positive smooth data.
The same supplied kernel is explicit. No evolving-kernel existence is asserted.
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

omit [CompactSpace M] in
/-- Exact information evolution with the actual metric derivative and intrinsic
logarithmic Hessian. The derivative fixes the tangent vectors at the given time. -/
theorem heat_information_density_evolution
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hpos : ∀ q ∈ Ioo s t, ∀ y : M, 0 < u q y) (hr : r ∈ Ioo s t)
    (hforward : ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r) (x : M) :
    deriv (fun q => (g q).inner x (gradientFun (g q) (u q) x)
      (gradientFun (g q) (u q) x) / u q x) r -
      laplacian (LeviCivita (g r)) (g r)
        (fun y => (g r).inner y (gradientFun (g r) (u r) y)
          (gradientFun (g r) (u r) y) / u r y) x =
      -(u r x * (2 * normSq0S (g r) x 2 (hessTensorAt (g r) (fun y => Real.log (u r y)) x) +
        (deriv (fun q => (g q).inner x (gradientFun (g r) (fun y => Real.log (u r y)) x)
          (gradientFun (g r) (fun y => Real.log (u r y)) x)) r +
          2 * ricciTensor (g r) x (gradientFun (g r) (fun y => Real.log (u r y)) x)
            (gradientFun (g r) (fun y => Real.log (u r y)) x)))) := by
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
  have h := heat_information_evolution isOpen_Ioo hr g (hu.of_le (by simp))
    huf hpos x Q hgd hforward
  rw [hessianSec_eq_hessTensorAt] at h
  dsimp only [Q] at h
  rw [smul_apply,metricRicciAt_apply_eq_ricciTensor] at h
  simp only [smul_eq_mul] at h
  rw [← (hd (gradientFun (g r) (fun y => Real.log (u r y)) x)
    (gradientFun (g r) (fun y => Real.log (u r y)) x)).deriv] at h
  change deriv (fun q => (g q).inner x (gradientFun (g q) (u q) x)
    (gradientFun (g q) (u q) x) / u q x) r -
      laplacian (LeviCivita (g r)) (g r)
        (fun y => (g r).inner y (gradientFun (g r) (u r) y)
          (gradientFun (g r) (u r) y) / u r y) x = _ at h
  rw [h]
  ring

omit [CompactSpace M] in
/-- A positive heat solution has subsolution information under the actual
super-Ricci derivative inequality. -/
theorem heat_information_subsolution_of_superRicci
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t r : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (has : a ≤ s) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioo s t ×ˢ univ))
    (hpos : ∀ q ∈ Ioo s t, ∀ y : M, 0 < u q y) (hr : r ∈ Ioo s t)
    (hforward : ∀ y : M, HasDerivAt (fun q => u q y)
      (laplacian (LeviCivita (g r)) (g r) (u r) y) r)
    (hSR : ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r) (x : M) :
    deriv (fun q => (g q).inner x (gradientFun (g q) (u q) x)
      (gradientFun (g q) (u q) x) / u q x) r -
      laplacian (LeviCivita (g r)) (g r)
        (fun y => (g r).inner y (gradientFun (g r) (u r) y)
          (gradientFun (g r) (u r) y) / u r y) x ≤ 0 := by
  rw [heat_information_density_evolution hg has htb u hu hpos hr hforward x]
  apply neg_nonpos.mpr
  apply mul_nonneg (hpos r hr x).le
  have hs := hSR x (gradientFun (g r) (fun y => Real.log (u r y)) x)
  have hn := normSq0S_nonneg (g r) x 2 (hessTensorAt (g r) (fun y => Real.log (u r y)) x)
  linarith
/-- The actual observed heat information decreases on the positive-time interval
under the genuine super-Ricci metric derivative inequality. -/
theorem kernelHeatInformation_antitoneOn_positive
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφ₀ : ∀ y, 0 ≤ φ y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) : AntitoneOn (kernelHeatInformation g K s t φ x) (Ioc s t) := by
  by_cases hzero : φ = 0
  · subst φ
    have hz : kernelHeatInformation g K s t 0 x = (fun _ => 0) :=
      funext (kernelHeatInformation_zero g K s t x)
    rw [hz]
    exact antitoneOn_const
  have hp (q : ℝ) (hq : q ∈ Ioc s t) (y : M) :
      0 < kernelEvolution g K s φ q y :=
    hK.kernelEvolution_pos has hq.1 (hq.2.trans htb) φ hφ hφ₀ hzero y
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  have hu := hK.smoothPositiveTimeData s hs φ hφ
  have hui : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Ioo s t ×ˢ univ) :=
    hu.mono (fun p hp => ⟨⟨hp.1.1,hp.1.2.le.trans htb⟩,hp.2⟩)
  apply kernelEvolution_subsolution_antitoneOn_Ioc hK hg has hst htb
    (fun q y => (g q).inner y (gradientFun (g q) (kernelEvolution g K s φ q) y)
      (gradientFun (g q) (kernelEvolution g K s φ q) y) / kernelEvolution g K s φ q y)
  · exact (gradSq_joint g isOpen_Ioo
      (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
        (fun p hp => ⟨⟨has.trans hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)) _ hui).div₀ hui
      (fun p hp' => (hp p.1 ⟨hp'.1.1,hp'.1.2.le⟩ p.2).ne')
  · exact (gradient_norm_sq_continuousOn_family g
      (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1.le,hp.1.2.trans htb⟩,hp.2⟩))
      _ (hu.mono (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))).div
      ((hK.solvesContinuousData s hs φ hφ).continuous.mono
        (fun p hp => ⟨⟨hp.1.1.le,hp.1.2.trans htb⟩,hp.2⟩))
      (fun p hp' => (hp p.1 hp'.1 p.2).ne')
  · intro q hq y
    exact heat_information_subsolution_of_superRicci hg has htb _ hui
      (fun r hr y => hp r ⟨hr.1,hr.2.le⟩ y) hq
      (fun z => (hK.solvesContinuousData s hs φ hφ).equation q
        ⟨hq.1,hq.2.trans_le htb⟩ z) (hSR q hq) y


/-- The actual observed heat information decreases on the original closed interval
under the genuine super-Ricci metric derivative inequality. -/
theorem kernelHeatInformation_antitoneOn
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hφpos : ∀ y, 0 < φ y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) : AntitoneOn (kernelHeatInformation g K s t φ x) (Icc s t) := by
  have hne : φ ≠ 0 := by
    intro hz
    have hp := hφpos x
    simp only [hz,Pi.zero_apply,lt_self_iff_false] at hp
  have hp (q : ℝ) (hq : q ∈ Icc s t) (y : M) :
      0 < kernelEvolution g K s φ q y := by
    rcases hq.1.eq_or_lt with he | he
    · subst q
      simpa only [kernelEvolution_self] using hφpos y
    · exact hK.kernelEvolution_pos has he (hq.2.trans htb) φ hφ.continuous
        (fun z => (hφpos z).le) hne y
  have hs : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  have hu := hK.smoothInitial s hs φ hφ
  have hui : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (kernelEvolution g K s φ)) (Ioo s t ×ˢ univ) :=
    hu.mono (fun p hp => ⟨⟨hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)
  apply kernelEvolution_subsolution_antitoneOn hK hg has hst htb
    (fun q y => (g q).inner y (gradientFun (g q) (kernelEvolution g K s φ q) y)
      (gradientFun (g q) (kernelEvolution g K s φ q) y) / kernelEvolution g K s φ q y)
  · exact (gradSq_joint g isOpen_Ioo
      (fun α i j => (chartGramMatrix_joint_contMDiffOn g (Icc a b) hg.contMDiffOn α i j).mono
        (fun p hp => ⟨⟨has.trans hp.1.1.le,hp.1.2.le.trans htb⟩,hp.2⟩)) _ hui).div₀ hui
      (fun p hp' => (hp p.1 ⟨hp'.1.1.le,hp'.1.2.le⟩ p.2).ne')
  · exact (gradient_norm_sq_continuousOn_family g
      (hg.contMDiffOn.mono (fun p hp => ⟨⟨has.trans hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
      _ (hu.mono (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))).div
      ((hK.solvesContinuousData s hs φ hφ.continuous).continuous.mono
        (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,hp.2⟩))
      (fun p hp' => (hp p.1 hp'.1 p.2).ne')
  · intro q hq y
    exact heat_information_subsolution_of_superRicci hg has htb _ hui
      (fun r hr y => hp r ⟨hr.1.le,hr.2.le⟩ y) hq
      (fun z => (hK.solvesContinuousData s hs φ hφ.continuous).equation q
        ⟨hq.1,hq.2.trans_le htb⟩ z) (hSR q hq) y


omit [I.Boundaryless] in
/-- The initial information expectation uses the original smooth initial data. -/
theorem kernelHeatInformation_initial (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s t : ℝ) (φ : M → ℝ) (x : M) :
    kernelHeatInformation g K s t φ x s = kernelEvolution g K s
      (fun y => (g s).inner y (gradientFun (g s) φ y) (gradientFun (g s) φ y) / φ y) t x := by
  have hi : kernelEvolution g K s φ s = φ := funext (kernelEvolution_self g K s φ)
  simp only [kernelHeatInformation,hi]

end RicciFlow.Analysis.Heat.Evolving
