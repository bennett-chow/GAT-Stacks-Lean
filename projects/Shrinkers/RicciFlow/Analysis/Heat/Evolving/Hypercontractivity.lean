/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PowerInterpolation
import RicciFlow.Analysis.Heat.Evolving.ClassicalComparison
import RicciFlow.MeasureTheory.Information.PowerNorm

/-!
# Hypercontractivity along the actual conjugate kernel measures

Bamler, arXiv:2008.07093v3, theorem labelled `thm:hypercontractivity` in the
integrated blueprint. The finite-regularity signed solution and nonnegative
subsolution cases share one actual K. Kernel existence remains an explicit
separate dependency. The proof smooths continuous positive majorants
|initial data| + delta, uses positive interpolation, then removes delta by
Minkowski. No regularity or sign assumption is added to the original solution.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
/-- Hypercontractivity for the same kernel's evolution of positive continuous data. -/
theorem kernelEvolution_hypercontractivity_pos
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) (hφpos : ∀ y, 0 < φ y)
    (hSR : ∀ z ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g z) y V V ≤ deriv (fun w => (g w).inner y V V) z)
    {p q : ℝ} (hp : 0 < p) (hq : 1 < q)
    (hpq : p ≤ 1 + (q - 1) * (t - s) / (t - r)) (x : M) :
    lpNorm (kernelEvolution g K s φ r) (ENNReal.ofReal p) (conjugateKernelMeasure g K t x r) ≤
      lpNorm φ (ENNReal.ofReal q) (conjugateKernelMeasure g K t x s) := by
  have hst := hsr.trans hrt
  have hsb : s ∈ Ico a b := ⟨has,hst.trans_le htb⟩
  let v := kernelEvolution g K s φ
  have hv := hK.solvesContinuousData s hsb φ hφ
  have hvc : ContinuousOn (Function.uncurry v) (Ico s t ×ˢ univ) :=
    hv.continuous.mono (fun z hz => ⟨⟨hz.1.1,hz.1.2.le.trans htb⟩,hz.2⟩)
  have hvpos (z : ℝ) (hz : z ∈ Ico s t) (y : M) : 0 < v z y := by
    rcases hz.1.eq_or_lt with he | he
    · subst z
      simpa only [v,kernelEvolution_self] using hφpos y
    · exact hK.kernelEvolution_pos has he (hz.2.le.trans htb) φ hφ
        (fun y => (hφpos y).le) (fun hzero => (hφpos x).ne' (congrFun hzero x)) y
  have hmono := conjugateKernel_log_power_antitone hK hg has hst htb v
    ((hK.smoothPositiveTimeData s hsb φ hφ).mono
      (fun z hz => ⟨⟨hz.1.1,hz.1.2.le.trans htb⟩,hz.2⟩)) hvc hvpos
    (fun z hz y => hv.equation z ⟨hz.1,hz.2.trans_le htb⟩ y) hSR hq x
  let P := 1 + (q - 1) * (t - s) / (t - r)
  have hP : 0 < P := hp.trans_le hpq
  have hvr : Continuous (v r) := hvc.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hsr.le,hrt⟩,mem_univ y⟩)
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt.le htb x
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  have hn := lpNorm_mono_exponent_of_memLp
    (hvr.memLp_of_hasCompactSupport (μ := conjugateKernelMeasure g K t x r)
      (p := ENNReal.ofReal P) (HasCompactSupport.of_compactSpace _))
    (ENNReal.ofReal_le_ofReal hpq)
  apply hn.trans
  rw [lpNorm_eq_exp_log_integral_of_pos hvr (hvpos r ⟨hsr.le,hrt⟩) hP,
    lpNorm_eq_exp_log_integral_of_pos hφ hφpos (zero_lt_one.trans hq)]
  apply Real.exp_le_exp.mpr
  have hh := hmono ⟨le_rfl,hst⟩ ⟨hsr.le,hrt⟩ hsr.le
  have hps : 1 + (q - 1) * (t - s) / (t - s) = q := by
    field_simp [(sub_pos.mpr hst).ne']
    ring
  simpa only [hps,v,kernelEvolution_self] using hh

/-- Conditional same-kernel hypercontractivity with exactly finite spatial and
interior time regularity. Signed solutions and nonnegative subsolutions are both
included. The norms are Mathlib's actual `lpNorm` for the conjugate measures. -/
theorem conjugateKernel_hypercontractivity
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc s r ×ˢ univ))
    (hu2 : ∀ z ∈ Ioo s r, ContMDiff I 𝓘(ℝ, ℝ) 2 (u z))
    (hud : ∀ z ∈ Ioo s r, ∀ y, DifferentiableAt ℝ (fun w => u w y) z)
    (hcase : (∀ z ∈ Ioo s r, ∀ y,
        deriv (fun w => u w y) z = sliceLaplacian g z (u z) y) ∨
      ((∀ z ∈ Icc s r, ∀ y, 0 ≤ u z y) ∧
        (∀ z ∈ Ioo s r, ∀ y,
          deriv (fun w => u w y) z ≤ sliceLaplacian g z (u z) y)))
    (hSR : ∀ z ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g z) y V V ≤ deriv (fun w => (g w).inner y V V) z)
    {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p)
    (hpq : (p - 1) / (q - 1) ≤ (t - s) / (t - r)) (x : M) :
    lpNorm (u r) (ENNReal.ofReal p) (conjugateKernelMeasure g K t x r) ≤
      lpNorm (u s) (ENNReal.ofReal q) (conjugateKernelMeasure g K t x s) := by
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt.le htb x
  let := hK.isProbabilityMeasure_conjugate has (hsr.trans hrt).le htb x
  have hus : Continuous (u s) := hu.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨le_rfl,hsr.le⟩,mem_univ y⟩)
  have hp : 0 < p := (zero_lt_one.trans hq).trans_le hqp
  have hpbound : p ≤ 1 + (q - 1) * (t - s) / (t - r) := by
    have hh := (div_le_iff₀ (sub_pos.mpr hq)).mp hpq
    have he : (t - s) / (t - r) * (q - 1) = (q - 1) * (t - s) / (t - r) := by ring
    rw [he] at hh
    linarith
  apply le_of_forall_pos_le_add
  intro δ hδ
  let φ : M → ℝ := fun y => |u s y|+δ
  have hφ : Continuous φ := hus.abs.add continuous_const
  have hφpos : ∀ y, 0 < φ y := fun y => add_pos_of_nonneg_of_pos (abs_nonneg _) hδ
  have hv := hK.solvesContinuousData s ⟨has,(hsr.trans hrt).trans_le htb⟩ φ hφ
  have hvr : Continuous (kernelEvolution g K s φ r) := hv.continuous.comp_continuous
    (continuous_const.prodMk continuous_id) (fun y => ⟨⟨hsr.le,hrt.le.trans htb⟩,mem_univ y⟩)
  have hpoint : ∀ y, |u r y| ≤ kernelEvolution g K s φ r y := by
    rcases hcase with hheat | ⟨hnonneg,hsub⟩
    · have hsol : IsHeatSolution g s r (u s) u :=
        ⟨hu,hu2,fun z hz y => by rw [← hheat z hz y]; exact (hud z hz y).hasDerivAt,fun _ => rfl⟩
      exact hsol.abs_le_kernelEvolution hK has hsr (hrt.le.trans htb) φ hφ
        (fun y => le_add_of_nonneg_right hδ.le) r ⟨hsr.le,le_rfl⟩
    · have hc := subsolution_le_kernelEvolution_of_C2 hK has hsr (hrt.le.trans htb)
        u hu hu2 hud hsub φ hφ
        (fun y => (le_abs_self _).trans (le_add_of_nonneg_right hδ.le)) r ⟨hsr.le,le_rfl⟩
      simpa only [abs_of_nonneg (hnonneg r ⟨hsr.le,le_rfl⟩ _)] using hc
  have hfirst := lpNorm_mono_real (f := u r)
    (hvr.memLp_of_hasCompactSupport (μ := conjugateKernelMeasure g K t x r)
      (p := ENNReal.ofReal p) (HasCompactSupport.of_compactSpace _))
    (fun y => by simpa only [Real.norm_eq_abs] using hpoint y)
  have hsecond := kernelEvolution_hypercontractivity_pos hK hg has hsr hrt htb
    φ hφ hφpos hSR hp hq hpbound x
  apply (hfirst.trans hsecond).trans
  have htri := lpNorm_add_le (g := fun _ => δ)
    (hus.abs.memLp_of_hasCompactSupport (μ := conjugateKernelMeasure g K t x s)
      (p := ENNReal.ofReal q) (HasCompactSupport.of_compactSpace _))
    (ENNReal.one_le_ofReal.mpr hq.le)
  change lpNorm φ (ENNReal.ofReal q) (conjugateKernelMeasure g K t x s) ≤
    lpNorm (fun y => |u s y|) (ENNReal.ofReal q) (conjugateKernelMeasure g K t x s) +
      lpNorm (fun _ : M => δ) (ENNReal.ofReal q) (conjugateKernelMeasure g K t x s) at htri
  simpa only [lpNorm_fun_abs hus.aestronglyMeasurable,
    lpNorm_const' (show ENNReal.ofReal q ≠ 0 by positivity) ENNReal.ofReal_ne_top,
    Measure.real,measure_univ,ENNReal.toReal_one,Real.one_rpow,mul_one,
    Real.norm_eq_abs,abs_of_pos hδ]
    using htri

/-- The paper's backward-time form, with both solution alternatives and the
sharp ratio (p-1)/(q-1) <= tau2/tau1. -/
theorem conjugateKernel_hypercontractivity_backwards
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t₀ τ₁ τ₂ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hτ₁ : 0 < τ₁) (hτ₂ : τ₁ < τ₂) (has : a ≤ t₀ - τ₂) (htb : t₀ ≤ b)
    (u : ℝ → M → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc (t₀ - τ₂) (t₀ - τ₁) ×ˢ univ))
    (hu2 : ∀ z ∈ Ioo (t₀ - τ₂) (t₀ - τ₁), ContMDiff I 𝓘(ℝ, ℝ) 2 (u z))
    (hud : ∀ z ∈ Ioo (t₀ - τ₂) (t₀ - τ₁), ∀ y, DifferentiableAt ℝ (fun w => u w y) z)
    (hcase : (∀ z ∈ Ioo (t₀ - τ₂) (t₀ - τ₁), ∀ y,
        deriv (fun w => u w y) z = sliceLaplacian g z (u z) y) ∨
      ((∀ z ∈ Icc (t₀ - τ₂) (t₀ - τ₁), ∀ y, 0 ≤ u z y) ∧
        (∀ z ∈ Ioo (t₀ - τ₂) (t₀ - τ₁), ∀ y,
          deriv (fun w => u w y) z ≤ sliceLaplacian g z (u z) y)))
    (hSR : ∀ z ∈ Ioo (t₀ - τ₂) t₀, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g z) y V V ≤ deriv (fun w => (g w).inner y V V) z)
    {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p) (hpq : (p - 1) / (q - 1) ≤ τ₂ / τ₁) (x : M) :
    lpNorm (u (t₀ - τ₁)) (ENNReal.ofReal p) (conjugateKernelMeasure g K t₀ x (t₀ - τ₁)) ≤
      lpNorm (u (t₀ - τ₂)) (ENNReal.ofReal q) (conjugateKernelMeasure g K t₀ x (t₀ - τ₂)) := by
  apply conjugateKernel_hypercontractivity hK hg has (by linarith) (by linarith) htb
    u hu hu2 hud hcase hSR hq hqp
  simpa only [sub_sub_cancel] using hpq

/-- Natural receiving interface for a supplied signed classical heat solution. -/
theorem IsHeatSolution.hypercontractivity
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    {u : ℝ → M → ℝ} {φ : M → ℝ} (hu : IsHeatSolution g s r φ u)
    (hSR : ∀ z ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g z) y V V ≤ deriv (fun w => (g w).inner y V V) z)
    {p q : ℝ} (hq : 1 < q) (hqp : q ≤ p) (hpq : (p - 1) / (q - 1) ≤ (t - s) / (t - r)) (x : M) :
    lpNorm (u r) (ENNReal.ofReal p) (conjugateKernelMeasure g K t x r) ≤
      lpNorm φ (ENNReal.ofReal q) (conjugateKernelMeasure g K t x s) := by
  have hh := conjugateKernel_hypercontractivity hK hg has hsr hrt htb u hu.continuous hu.spatialC2
    (fun z hz y => (hu.equation z hz y).differentiableAt)
    (Or.inl (fun z hz y => (hu.equation z hz y).deriv)) hSR hq hqp hpq x
  simpa only [show u s = φ from funext hu.initial] using hh

end RicciFlow.Analysis.Heat.Evolving
