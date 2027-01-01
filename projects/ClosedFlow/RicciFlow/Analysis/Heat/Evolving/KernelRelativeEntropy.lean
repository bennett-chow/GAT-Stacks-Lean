/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.LogHarnack
import RicciFlow.MeasureTheory.Information.PositiveDensityKL
/-!
# Sharp spatial relative entropy of the same kernel

EntropyRevision iteration136 cor:kernel-kl. Actual kernel columns supply
the ratio, normalization, canonical likelihood and finite KL. Applying
logarithmic Harnack gives the sharp distance squared over 4(t-s) bound.
The ordered poles may be interchanged; kernel existence remains separate.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold InformationTheory
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
include hK has hst htb
omit [I.Boundaryless] in
/-- The actual kernel density ratio has integral one under its denominator column. -/
theorem kernelEvolution_column_ratio (x y : M) :
    kernelEvolution g K s (fun z => K x t z s / K y t z s) t y = 1 := by
  rw [kernelEvolution,ite_eq_right hst.ne']
  calc
    _ = ∫ z, K x t z s ∂sliceVolume g s := by
      apply integral_congr_ae
      filter_upwards with z
      field_simp [(hK.positive s t has hst htb y z).ne']
    _ = 1 := hK.mass s t has hst htb x

omit [I.Boundaryless] in
/-- Mathlib's canonical KL equals the genuine kernel-column log-ratio integral. -/
theorem conjugateKernel_klDiv_eq (x y : M) :
    klDiv (conjugateKernelMeasure g K t x s) (conjugateKernelMeasure g K t y s) =
      ENNReal.ofReal (∫ z, Real.log (K x t z s / K y t z s)
        ∂conjugateKernelMeasure g K t x s) := by
  let := hK.isProbabilityMeasure_conjugate has hst.le htb x
  let := hK.isProbabilityMeasure_conjugate has hst.le htb y
  have he (z : M) : conjugateKernelMeasure g K t z s =
      (sliceVolume g s).withDensity (fun w => ENNReal.ofReal (K z t w s)) := by
    simp only [conjugateKernelMeasure,ite_eq_right hst.ne]
  have hc (z : M) : Continuous (fun w => K z t w s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hp (z w : M) : 0 < K z t w s := hK.positive s t has hst htb z w
  let : IsProbabilityMeasure ((sliceVolume g s).withDensity
      (fun w => ENNReal.ofReal (K x t w s))) := by rw [← he x]; infer_instance
  let : IsProbabilityMeasure ((sliceVolume g s).withDensity
      (fun w => ENNReal.ofReal (K y t w s))) := by rw [← he y]; infer_instance
  simp_rw [he]
  exact klDiv_withDensity_of_positive (sliceVolume g s) _ _ (hc x) (hc y) (hp x) (hp y)

/-- Sharp actual kernel-column entropy cost from logarithmic Harnack. -/
theorem conjugateKernel_log_ratio_le [ConnectedSpace M]
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x y : M) :
    (∫ z, Real.log (K x t z s / K y t z s) ∂conjugateKernelMeasure g K t x s) ≤
      (riemannianEDistOf (g t) x y).toReal ^ 2/(4 * (t-s)) := by
  have hs (z : M) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun w => K z t w s) :=
    (hK.smooth.contMDiff_spatial has hst htb).comp (contMDiff_const.prodMk contMDiff_id)
  have hp (z w : M) : 0 < K z t w s := hK.positive s t has hst htb z w
  have hh := kernelEvolution_log_harnack hK hg has hst htb
    (fun z => K x t z s/K y t z s) ((hs x).div₀ (hs y) (fun z => (hp y z).ne'))
    (fun z => div_pos (hp x z) (hp y z)) hSR x y
  rw [kernelEvolution_column_ratio hK has hst htb x y,Real.log_one,zero_add,
    hK.kernelEvolution_eq_integral has hst.le htb] at hh
  exact hh

/-- The sharp bound is also a bound on Mathlib's actual extended KL divergence. -/
theorem conjugateKernel_klDiv_le [ConnectedSpace M]
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x y : M) :
    klDiv (conjugateKernelMeasure g K t x s) (conjugateKernelMeasure g K t y s) ≤
      ENNReal.ofReal ((riemannianEDistOf (g t) x y).toReal ^ 2/(4 * (t-s))) := by
  rw [conjugateKernel_klDiv_eq hK has hst htb]
  exact ENNReal.ofReal_le_ofReal (conjugateKernel_log_ratio_le hK has hst htb hg hSR x y)
end RicciFlow.Analysis.Heat.Evolving
