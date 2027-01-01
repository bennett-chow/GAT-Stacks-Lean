/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.GradientLipschitz
import RicciFlow.Analysis.Heat.Evolving.GradientComparison
import RicciFlow.Geometry.Metric.Lipschitz
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Metric.Distance.Topology

/-!
# Metric Lipschitz contraction by actual heat evolution
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Smooth initial gradient bounds give actual later metric Lipschitz bounds. -/
theorem kernelEvolution_lipschitz_of_gradient_bound
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {C : ℝ≥0} (hC : 0 < C)
    (hgrad : ∀ y, (g s).inner y (gradientFun (g s) φ y) (gradientFun (g s) φ y) ≤ (C : ℝ) ^ 2)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x y : M) :
    edist (kernelEvolution g K s φ t x) (kernelEvolution g K s φ t y) ≤
      (C : ℝ≥0∞) * riemannianEDistOf (g t) x y := by
  have hb (z : M) : (g t).inner z (gradientFun (g t) (kernelEvolution g K s φ t) z)
      (gradientFun (g t) (kernelEvolution g K s φ t) z) ≤ (C : ℝ) ^ 2 := by
    have hh := (kernelEvolution_gradient_comparisons hK hg has hst.le le_rfl htb φ hφ hSR z).2
    apply hh.trans
    rw [hK.kernelEvolution_eq_integral has hst.le htb]
    let := hK.isProbabilityMeasure_conjugate has hst.le htb z
    have hi : Integrable (fun w => (g s).inner w (gradientFun (g s) φ w)
        (gradientFun (g s) φ w)) (conjugateKernelMeasure g K t z s) :=
      (normGradSqFun_continuous (g s) hφ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    calc
      _ ≤ ∫ w, (C : ℝ) ^ 2 ∂conjugateKernelMeasure g K t z s :=
        integral_mono hi (integrable_const _) hgrad
      _ = _ := by simp only [integral_const,probReal_univ,one_smul]
  have hinc : ContMDiff I (𝓘(ℝ, ℝ).prod I) ∞ (fun z : M => (t,z)) :=
    contMDiff_const.prodMk contMDiff_id
  have hu := (hK.smoothPositiveTimeData s ⟨has,hst.trans_le htb⟩ φ hφ.continuous).comp_contMDiff
    hinc (fun z => ⟨⟨hst,htb⟩,mem_univ z⟩)
  exact DifferentialGeometry.Geometry.edist_map_le_of_metric_mfderiv_bound (g t) hC
    (hu.of_le (by simp)) (fun z v => norm_mfderiv_le_of_gradient_sq_le _ _ z (hb z) v) x y
end RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual heat evolution preserves every nonnegative metric Lipschitz constant,
including zero, without assuming the initial test is smooth. -/
theorem kernelEvolution_abs_sub_le_of_lipschitz
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (φ : M → ℝ) {L : ℝ≥0}
    (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf (g s) x y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x y : M) :
    |kernelEvolution g K s φ t x - kernelEvolution g K s φ t y| ≤
      (L : ℝ) * (riemannianEDistOf (g t) x y).toReal := by
  rcases hst.eq_or_lt with he | hst
  · subst t
    rw [kernelEvolution_self,kernelEvolution_self]
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (riemannianEDistOf_ne_top (g s) x y)) (hφ x y)
    simpa only [edist_dist,Real.dist_eq,ENNReal.toReal_ofReal (abs_nonneg _),
      ENNReal.toReal_mul,ENNReal.coe_toReal] using hh
  have hφc := continuous_of_riemannianEDistOf_lipschitz (g s) hφ
  let d := (riemannianEDistOf (g t) x y).toReal
  have hd : 0 ≤ d := ENNReal.toReal_nonneg
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ/(2+d)
  have hε : 0 < ε := div_pos hδ (by linarith)
  obtain ⟨h,hh,_hc,_hs,happ,hder⟩ :=
    DifferentialGeometry.Geometry.exists_contMDiff_approximation_of_lipschitz_hasCompactSupport
      (g s) hφ (HasCompactSupport.of_compactSpace _) isOpen_univ (subset_univ _) hε
  let C : ℝ≥0 := ⟨(L : ℝ)+ε,by positivity⟩
  have hC : 0 < C := show 0 < (L : ℝ)+ε from add_pos_of_nonneg_of_pos L.coe_nonneg hε
  have hgrad (w : M) : (g s).inner w (gradientFun (g s) h w) (gradientFun (g s) h w) ≤
      (C : ℝ) ^ 2 := gradient_sq_le_of_directional_bound (g s) h w (hder w)
  have hmap := kernelEvolution_lipschitz_of_gradient_bound hK hg has hst htb h hh hC hgrad hSR x y
  have hdist := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (riemannianEDistOf_ne_top (g t) x y)) hmap
  have hdist' : |kernelEvolution g K s h t x - kernelEvolution g K s h t y| ≤
      ((L : ℝ)+ε)*d := by
    rw [ENNReal.toReal_mul] at hdist
    change (edist (kernelEvolution g K s h t x) (kernelEvolution g K s h t y)).toReal ≤
      ((L : ℝ)+ε)*d at hdist
    simpa only [edist_dist,Real.dist_eq,ENNReal.toReal_ofReal (abs_nonneg _)] using hdist
  have herr (w : M) : |kernelEvolution g K s φ t w - kernelEvolution g K s h t w| ≤ ε := by
    let ν := conjugateKernelMeasure g K t w s
    let := hK.isProbabilityMeasure_conjugate has hst.le htb w
    have hφi : Integrable φ ν := hφc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have hhi : Integrable h ν := hh.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [hK.kernelEvolution_eq_integral has hst.le htb,hK.kernelEvolution_eq_integral has hst.le htb]
    have hn := norm_integral_le_of_norm_le_const (μ := ν)
      (Eventually.of_forall (fun v => show ‖φ v-h v‖ ≤ ε by
        rw [Real.norm_eq_abs,abs_sub_comm]; exact (happ v).le))
    rw [integral_sub hφi hhi] at hn
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hn
  have htri : |kernelEvolution g K s φ t x - kernelEvolution g K s φ t y| ≤
      |kernelEvolution g K s φ t x - kernelEvolution g K s h t x| +
      |kernelEvolution g K s h t x - kernelEvolution g K s h t y| +
      |kernelEvolution g K s φ t y - kernelEvolution g K s h t y| := by
    have h1 := abs_sub_le (kernelEvolution g K s φ t x) (kernelEvolution g K s h t x)
      (kernelEvolution g K s h t y)
    have h2 := abs_sub_le (kernelEvolution g K s φ t x) (kernelEvolution g K s h t y)
      (kernelEvolution g K s φ t y)
    rw [abs_sub_comm (kernelEvolution g K s h t y)] at h2
    linarith
  have he : ε*(2+d) = δ := div_mul_cancel₀ δ (by linarith : 2+d ≠ 0)
  change _ ≤ (L : ℝ)*d+δ
  nlinarith [herr x,herr y]

/-- The extended-distance form of actual heat Lipschitz contraction. -/
theorem kernelEvolution_lipschitz
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (φ : M → ℝ) {L : ℝ≥0}
    (hφ : ∀ x y, edist (φ x) (φ y) ≤ (L : ℝ≥0∞) * riemannianEDistOf (g s) x y)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x y : M) :
    edist (kernelEvolution g K s φ t x) (kernelEvolution g K s φ t y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf (g t) x y := by
  have hh := ENNReal.ofReal_le_ofReal
    (kernelEvolution_abs_sub_le_of_lipschitz hK hg has hst htb φ hφ hSR x y)
  simpa only [edist_dist,Real.dist_eq,ENNReal.ofReal_mul L.coe_nonneg,
    ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (g t) x y)] using hh
end RicciFlow.Analysis.Heat.Evolving
