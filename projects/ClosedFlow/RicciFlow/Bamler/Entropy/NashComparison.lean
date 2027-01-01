/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashBasepoint
import RicciFlow.MeasureTheory.WassersteinOne.Compact
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound
import DifferentialGeometry.Geometry.Metric.Distance.Topology
/-!
# Conditional common-slice Nash comparison

EntropyRevision iteration136, cor:nash-comparison, Bamler arXiv2008.07093v3
Cor_NN_variation. The reviewed correction uses the scalar bound at the original
entropy reference s. The ordered logarithm uses the second later pole t2.
Target energy is explicit, separate from kernel existence. The same K defines
all entropy and transition measures. Dirac endpoints and zero Lipschitz
constant are included, with no division by that constant.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
include hK has

omit [I.Boundaryless] in
/-- Actual Nash entropy is jointly continuous through the outer terminal time. -/
theorem pointedNashEntropy_continuousOn :
    ContinuousOn (fun q : ℝ × M => pointedNashEntropy g K s q.1 q.2) (Ioc s b ×ˢ univ) := by
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hk : ContinuousOn (fun q : (ℝ × M) × M => K q.1.2 q.1.1 q.2 s)
      ((Ioc s b ×ˢ univ) ×ˢ univ) :=
    hK.smooth.contMDiffOn.continuousOn.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      (fun q hq => ⟨has,hq.1.1.1,hq.1.1.2⟩)
  have he := hk.mul (hk.log (fun q hq =>
    (hK.positive s q.1.1 has hq.1.1.1 hq.1.1.2 q.1.2 q.2).ne'))
  have hi := continuousOn_integral_of_compact_support (μ := sliceVolume g s)
    (f := fun q : ℝ × M => fun y => K q.2 q.1 y s * Real.log (K q.2 q.1 y s))
    (k := univ) isCompact_univ he (by simp)
  have hl : ContinuousOn (fun q : ℝ × M => Real.log (4*Real.pi*(q.1-s)))
      (Ioc s b ×ˢ univ) := by
    apply (continuous_const.mul (continuous_fst.sub continuous_const)).continuousOn.log
    intro q hq
    exact (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hq.1.1)).ne'
  exact ((hi.neg.sub (continuousOn_const.mul hl)).sub continuousOn_const)

/-- Time differentiability at an actual positive interior gap. -/
theorem pointedNashEntropy_differentiableAt (hst : s < t) (htb : t < b) (x : M) :
    DifferentiableAt ℝ (fun q => pointedNashEntropy g K s q x) t := by
  have h := (pointedNashEntropy_contMDiffOn hK has).contMDiffAt (x := (t,x))
    ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨⟨hst,htb⟩,mem_univ x⟩)
  exact (h.comp t (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt.differentiableAt (by simp)

/-- The same kernel transports the earlier Nash value above its actual later value. -/
theorem pointedNashEntropy_le_expectation
    (hg : MetricFamilyLocallySmoothOn g a b) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    pointedNashEntropy g K s t x ≤
      ∫ y, pointedNashEntropy g K s r y ∂conjugateKernelMeasure g K t x r := by
  by_cases hrt' : r = t
  · subst r
    rw [conjugateKernelMeasure_self,integral_dirac]
  have hrt0 := lt_of_le_of_ne hrt hrt'
  have h := subsolution_le_kernelEvolution hK hg (has.trans hsr.le) hrt0 htb
    (fun q y => pointedNashEntropy g K s q y)
    ((pointedNashEntropy_contMDiffOn hK has).mono
      (fun q hq => ⟨⟨hsr.trans hq.1.1,hq.1.2.trans_le htb⟩,hq.2⟩))
    ((pointedNashEntropy_continuousOn hK has).mono
      (fun q hq => ⟨⟨hsr.trans_le hq.1.1,hq.1.2.trans htb⟩,hq.2⟩))
    (fun q hq y => pointedNashEntropy_heatOperator_nonpos hK has
      (hsr.trans hq.1) (hq.2.trans_le htb) hg (fun u hu => hSR u ⟨hu.1, hu.2.trans hq.2⟩) y) x
  rw [hK.kernelEvolution_eq_integral (has.trans hsr.le) hrt htb] at h
  exact h
end RicciFlow.Bamler.Entropy

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
include hK has

/-- The exact ordered logarithmic loss controls the transported earlier entropy. -/
theorem expectation_pointedNashEntropy_le
    (hg : MetricFamilyLocallySmoothOn g a b) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (x : M) :
    (∫ y, pointedNashEntropy g K s r y ∂conjugateKernelMeasure g K t x r) ≤
      pointedNashEntropy g K s t x +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log ((t - s)/(r - s)) := by
  by_cases heq : r = t
  · subst r
    rw [conjugateKernelMeasure_self,integral_dirac,div_self (sub_pos.mpr hsr).ne',Real.log_one]
    simp
  have hrt0 := lt_of_le_of_ne hrt heq
  let n : ℝ := Module.finrank ℝ E
  let u : ℝ → M → ℝ := fun q y => -pointedNashEntropy g K s q y - n/2 * Real.log (q - s)
  have hns : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => pointedNashEntropy g K s q.1 q.2) (Ioo r t ×ˢ univ) :=
    (pointedNashEntropy_contMDiffOn hK has).mono
      (fun q hq => ⟨⟨hsr.trans hq.1.1,hq.1.2.trans_le htb⟩,hq.2⟩)
  have hnc : ContinuousOn (fun q : ℝ × M => pointedNashEntropy g K s q.1 q.2)
      (Icc r t ×ˢ univ) :=
    (pointedNashEntropy_continuousOn hK has).mono
      (fun q hq => ⟨⟨hsr.trans_le hq.1.1,hq.1.2.trans htb⟩,hq.2⟩)
  have hl : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => Real.log (q.1-s)) (Ioo r t ×ˢ univ) :=
    (contMDiffOn_fst.sub_const s).log (fun q hq => (sub_pos.mpr (hsr.trans hq.1.1)).ne')
  have hlc : ContinuousOn (fun q : ℝ × M => Real.log (q.1-s)) (Icc r t ×ˢ univ) :=
    (continuous_fst.sub continuous_const).continuousOn.log
      (fun q hq => (sub_pos.mpr (hsr.trans_le hq.1.1)).ne')
  have hsub (q : ℝ) (hq : q ∈ Ioo r t) (y : M) :
      deriv (fun z => u z y) q - laplacian (LeviCivita (g q)) (g q) (u q) y ≤ 0 := by
    have hs := pointedNashEntropy_contMDiff hK has (hsr.trans hq.1) (hq.2.le.trans htb)
    have hd := pointedNashEntropy_differentiableAt hK has (hsr.trans hq.1)
      (hq.2.trans_le htb) y
    have hlog := ((hasDerivAt_id q).sub_const s).log (sub_pos.mpr (hsr.trans hq.1)).ne'
    have ht := hd.hasDerivAt.neg.sub (hlog.const_mul (n/2))
    have hneg := laplacian_const_smul (LeviCivita (g q)) (g q) (-1)
      (hs.mdifferentiable (by simp))
      ((gradientFun_smooth (g q) hs).mdifferentiable (by simp) y)
    have he : (-1 : ℝ) • pointedNashEntropy g K s q =
        (fun z => -pointedNashEntropy g K s q z) := by
      funext z
      simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul]
    rw [he] at hneg
    have hlap : laplacian (LeviCivita (g q)) (g q) (u q) y =
        -laplacian (LeviCivita (g q)) (g q) (pointedNashEntropy g K s q) y := by
      dsimp only [u]
      rw [laplacian_sub_const _ _ _ (hs.neg.mdifferentiable (by simp)),hneg,neg_one_mul]
    rw [show deriv (fun z => u z y) q =
      -deriv (fun z => pointedNashEntropy g K s z y) q - n/2 * (1/(q - s)) from ht.deriv,hlap]
    have hh := pointedNashEntropy_heatOperator_lower_bound hK has (hsr.trans hq.1)
      (hq.2.trans_le htb) y
    change -n/(2*(q - s)) ≤ _ at hh
    have heq : n/2*(1/(q - s)) = n/(2*(q - s)) := by field_simp
    rw [heq]
    simp only [neg_div] at hh
    linarith
  have h := subsolution_le_kernelEvolution hK hg (has.trans hsr.le) hrt0 htb u
    (hns.neg.sub (contMDiffOn_const.mul hl))
    (hnc.neg.sub (continuousOn_const.mul hlc)) hsub x
  rw [hK.kernelEvolution_eq_integral (has.trans hsr.le) hrt htb] at h
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt htb x
  have hi : Integrable (fun y => -pointedNashEntropy g K s r y)
      (conjugateKernelMeasure g K t x r) :=
    (pointedNashEntropy_contMDiff hK has hsr (hrt.trans htb)).continuous.neg
      |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  dsimp only [u] at h
  rw [integral_sub hi (integrable_const _),integral_neg,integral_const] at h
  simp only [measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at h
  rw [Real.log_div (sub_pos.mpr (hsr.trans_le hrt)).ne' (sub_pos.mpr hsr).ne']
  change _ ≤ _ + n/2 * _
  nlinarith
end RicciFlow.Bamler.Entropy

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
include hK has


/-- Target energy gives the actual source Lipschitz constant, including zero constant. -/
theorem pointedNashEntropy_lipschitz_of_target_energy [ConnectedSpace M]
    (hg : MetricFamilyLocallySmoothOn g a b) (hsr : s < r) (hrb : r ≤ b)
    (hSR : ∀ q ∈ Ioo s r, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y)
    (hE : ∀ x, (r - s) * (∫ y, (g s).inner y
      (gradientFun (g s) (kernelPotential g K s r x) y)
      (gradientFun (g s) (kernelPotential g K s r x) y) + metricScalarAt (g s) y
      ∂conjugateKernelMeasure g K r x s) ≤ (Module.finrank ℝ E : ℝ) / 2) :
    letI := (g r).toPseudoMetricSpace
    LipschitzWith ⟨Real.sqrt ((Module.finrank ℝ E : ℝ)/(2*(r - s))-Rmin),Real.sqrt_nonneg _⟩
      (pointedNashEntropy g K s r) := by
  let := (g r).toPseudoMetricSpace
  have h := DifferentialGeometry.Geometry.Riemannian.lip_of_grad_norm_le (g r)
    (RiemannianMetricComplete.of_compact (g r))
    (pointedNashEntropy_contMDiff hK has hsr hrb)
    (L := ⟨Real.sqrt ((Module.finrank ℝ E : ℝ)/(2*(r - s))-Rmin),Real.sqrt_nonneg _⟩)
    (fun x => Real.sqrt_le_sqrt
      (pointedNashEntropy_gradient_sq_le_of_target_energy hK has hsr hrb hg hSR x Rmin hR (hE x)))
  exact h

/-- The displayed radicand is nonnegative, as a consequence of actual target energy. -/
theorem pointedNashEntropy_comparison_radicand_nonneg
    (hg : MetricFamilyLocallySmoothOn g a b) (hsr : s < r) (hrb : r ≤ b)
    (hSR : ∀ q ∈ Ioo s r, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y)
    (hE : (r - s) * (∫ y, (g s).inner y
      (gradientFun (g s) (kernelPotential g K s r x) y)
      (gradientFun (g s) (kernelPotential g K s r x) y) + metricScalarAt (g s) y
      ∂conjugateKernelMeasure g K r x s) ≤ (Module.finrank ℝ E : ℝ) / 2) :
    0 ≤ (Module.finrank ℝ E : ℝ)/(2*(r - s))-Rmin :=
  (metric_inner_self_nonneg (g r) x _).trans
    (pointedNashEntropy_gradient_sq_le_of_target_energy hK has hsr hrb hg hSR x Rmin hR hE)
end RicciFlow.Bamler.Entropy

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Score
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
include hK has


/-- Conditional common-slice Nash comparison with the actual metric W1 and ordered logarithm. -/
theorem pointedNashEntropy_comparison_of_target_energy [ConnectedSpace M]
    (hg : MetricFamilyLocallySmoothOn g a b) {t₁ t₂ : ℝ}
    (hsr : s < r) (hrt₁ : r ≤ t₁) (hrt₂ : r ≤ t₂) (ht₁b : t₁ ≤ b) (ht₂b : t₂ ≤ b)
    (hSR : ∀ q ∈ Ioo s b, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (g s) y)
    (hE : ∀ x, (r - s) * (∫ y, (g s).inner y
      (gradientFun (g s) (kernelPotential g K s r x) y)
      (gradientFun (g s) (kernelPotential g K s r x) y) + metricScalarAt (g s) y
      ∂conjugateKernelMeasure g K r x s) ≤ (Module.finrank ℝ E : ℝ) / 2)
    (x₁ x₂ : M) :
    letI := (g r).toPseudoMetricSpace
    pointedNashEntropy g K s t₁ x₁ - pointedNashEntropy g K s t₂ x₂ ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ)/(2*(r - s))-Rmin) *
        (ProbabilityMeasure.wassersteinOne
          (conjugateKernelProbability g K hK (has.trans hsr.le) hrt₁ ht₁b x₁)
          (conjugateKernelProbability g K hK (has.trans hsr.le) hrt₂ ht₂b x₂)).toReal +
      (Module.finrank ℝ E : ℝ) / 2 * Real.log ((t₂ - s)/(r - s)) := by
  let := (g r).toPseudoMetricSpace
  have hLip := pointedNashEntropy_lipschitz_of_target_energy hK has hg hsr
    (hrt₁.trans ht₁b) (fun q hq => hSR q ⟨hq.1,hq.2.trans_le (hrt₁.trans ht₁b)⟩) Rmin hR hE
  have hW := ProbabilityMeasure.abs_integral_sub_le_lipschitz_mul_wassersteinOne_toReal
    (conjugateKernelProbability g K hK (has.trans hsr.le) hrt₁ ht₁b x₁)
    (conjugateKernelProbability g K hK (has.trans hsr.le) hrt₂ ht₂b x₂) hLip
  have h₁ := pointedNashEntropy_le_expectation hK has hg hsr hrt₁ ht₁b
    (fun q hq => hSR q ⟨hq.1,hq.2.trans_le ht₁b⟩) x₁
  have h₂ := expectation_pointedNashEntropy_le hK has hg hsr hrt₂ ht₂b x₂
  have hW' := (le_abs_self _).trans hW
  change (∫ y, pointedNashEntropy g K s r y ∂conjugateKernelMeasure g K t₁ x₁ r) -
      (∫ y, pointedNashEntropy g K s r y ∂conjugateKernelMeasure g K t₂ x₂ r) ≤ _ at hW'
  calc
    _ ≤ (∫ y, pointedNashEntropy g K s r y ∂conjugateKernelMeasure g K t₁ x₁ r) -
        (∫ y, pointedNashEntropy g K s r y ∂conjugateKernelMeasure g K t₂ x₂ r) +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log ((t₂ - s)/(r - s)) := by linarith only [h₁,h₂]
    _ ≤ _ := add_le_add hW' le_rfl
end RicciFlow.Bamler.Entropy
