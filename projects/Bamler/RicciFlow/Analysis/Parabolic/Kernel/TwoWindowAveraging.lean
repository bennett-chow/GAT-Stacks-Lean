/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Kernel.WindowTimeIntegrals

/-! # Combining actual forward and backward kernel averages -/
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry.Metric.Family
open RicciFlow.Analysis.Integration.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Forward and backward actual kernel averages combine into a two-window
average of the original measurable-set pairing. Continuity, integrability and
Fubini are derived from the original positive-gap kernel; only the two
pointwise bounds supplied by the mean-value producers are inputs. -/
theorem kernel_two_window_average_of_mean_value
    {g : ℝ → SmoothRiemannianMetric I M} {a b c d e f s t C₁ C₂ : ℝ}
    {K : KernelFunction M} (hkernel : KernelSmoothOn (I := I) K a b)
    (hg : LocallySmoothOn g (Icc a b)) (has : a ≤ s) (hse : s ≤ e)
    (hcd : c ≤ d) (hef : e ≤ f) (hfc : f < c) (hdb : d ≤ b)
    {A B : Set M} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (x y : M) (hC₁ : 0 ≤ C₁)
    (hforward : K x t y s ≤ C₁ *
      ∫ v in c..d, ∫ z in B, K z v y s ∂sliceVolume g v)
    (hbackward : ∀ v ∈ Icc c d, ∀ z ∈ B, K z v y s ≤
      C₂ * ∫ w in e..f, ∫ u in A, K z v u w ∂sliceVolume g w) :
    K x t y s ≤ (C₁ * C₂) *
      ∫ v in c..d, ∫ w in e..f,
        ∫ z in B, ∫ u in A, K z v u w ∂sliceVolume g w ∂sliceVolume g v := by
  have hsc : s < c := lt_of_le_of_lt (le_trans hse hef) hfc
  have hwin : Icc c d ⊆ Icc a b := fun v hv =>
    ⟨le_trans has (le_trans hsc.le hv.1), le_trans hv.2 hdb⟩
  have hfield : ContinuousOn (fun z : ℝ × M => K z.2 z.1 y s) (Icc c d ×ˢ univ) :=
    (hkernel.contMDiffOn_fixed_earlier_pole has y).continuousOn.mono
      (fun z hz => ⟨⟨lt_of_lt_of_le hsc hz.1.1, le_trans hz.1.2 hdb⟩, hz.2⟩)
  have hwindow := continuousOn_kernel_earlier_window_mass hkernel hg (le_trans has hse)
    hef hfc hdb hA
  let F := fun v => ∫ z in B, K z v y s ∂sliceVolume g v
  let G := fun v => ∫ z in B,
    (∫ w in e..f, ∫ u in A, K z v u w ∂sliceVolume g w) ∂sliceVolume g v
  have hF : ContinuousOn F (Icc c d) :=
    continuousOn_parameterized_setIntegral_moving_volume hg (g a)
      continuous_id.continuousOn hwin hB hfield
  have hG : ContinuousOn G (Icc c d) :=
    continuousOn_parameterized_setIntegral_moving_volume hg (g a)
      continuous_id.continuousOn hwin hB hwindow
  have hFG (v : ℝ) (hv : v ∈ Icc c d) : F v ≤ C₂ * G v := by
    let : IsFiniteMeasureOnCompacts (sliceVolume g v) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g v)
    have hcF : Continuous (fun z => K z v y s) :=
      hfield.comp_continuous (continuous_const.prodMk continuous_id)
        (fun z => ⟨hv, mem_univ z⟩)
    have hcG : Continuous (fun z => ∫ w in e..f, ∫ u in A, K z v u w ∂sliceVolume g w) :=
      hwindow.comp_continuous (continuous_const.prodMk continuous_id)
        (fun z => ⟨hv, mem_univ z⟩)
    have hiF := hcF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := (sliceVolume g v).restrict B)
    have hiG := hcG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := (sliceVolume g v).restrict B)
    have hb := integral_mono_ae hiF (hiG.const_mul C₂) (by
      filter_upwards [ae_restrict_mem hB] with z hz
      exact hbackward v hv z hz)
    simpa only [F, G, integral_const_mul] using hb
  have hiF := hF.intervalIntegrable_of_Icc hcd (μ := volume)
  have hiG := hG.intervalIntegrable_of_Icc hcd (μ := volume)
  have hle := intervalIntegral.integral_mono_on hcd hiF (hiG.const_mul C₂) hFG
  rw [intervalIntegral.integral_const_mul] at hle
  have he : (∫ v in c..d, G v) = ∫ v in c..d, ∫ w in e..f,
      ∫ z in B, ∫ u in A, K z v u w ∂sliceVolume g w ∂sliceVolume g v := by
    apply intervalIntegral.integral_congr
    intro v hv
    exact kernel_earlier_window_integral_swap hkernel hg (le_trans has hse) hef
      (lt_of_lt_of_le hfc ((uIcc_of_le hcd) ▸ hv).1)
      (le_trans ((uIcc_of_le hcd) ▸ hv).2 hdb) hA
  rw [he] at hle
  calc
    K x t y s ≤ C₁ * ∫ v in c..d, F v := hforward
    _ ≤ C₁ * (C₂ * ∫ v in c..d, ∫ w in e..f,
        ∫ z in B, ∫ u in A, K z v u w ∂sliceVolume g w ∂sliceVolume g v) :=
      mul_le_mul_of_nonneg_left hle hC₁
    _ = _ := (mul_assoc _ _ _).symm

end RicciFlow.Analysis.Heat.Evolving
