/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLineSecondMoment

/-! # Square mass for the original closed heat kernel on the entire source slice -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
/-- One bound on the entire original closed slice, uniformly in time on the
fixed band. The measure is the volume of the physical metric on the same row. -/
theorem closedStrongLine_closed_slice_second_moment_bound
    {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
    (p : ℕ → N) {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (y : ℕ → Fin 1 → ℝ → N → ℝ) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
    (∀ᶠ n in atTop, IsStrongSplittingMap (g n) (K n) h
      (closedStrongLineAdmissibleDefect δ n) 1 (p n) (y n)) →
    ∀ᶠ n in atTop, ∀ t ∈ Icc (splittingStart h ε 1) (splittingEnd h ε 1),
      (∫⁻ x, ENNReal.ofReal (y n 0 t x ^ 2 * K n (p n) h x t)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (g n t)) ≤
        ENNReal.ofReal (2 * (h - splittingStart h ε 1) + 1) := by
  intro K hy
  let D := closedStrongLineAdmissibleDefect δ
  have hunif := closedStrongLine_second_moment_uniform_on_fixed_band hh g hg p hlim y hε hy
  have he := Metric.tendstoUniformlyOn_iff.mp hunif 1 zero_lt_one
  have hD := closedStrongLineAdmissibleDefect_tendsto hlim
  let : BorelSpace N := ⟨rfl⟩
  filter_upwards [hy, he, hD.eventually (Iio_mem_nhds hε.1)] with n hn hbound hsmall t ht
  have hin : Icc (splittingStart h ε 1) (splittingEnd h ε 1) ⊆
      Icc (splittingStart h (D n) 1) (splittingEnd h (D n) 1) :=
    Icc_subset_Icc (sub_le_sub_left (mul_le_mul_of_nonneg_right
      (inv_anti₀ (closedStrongLineAdmissibleDefect_pos δ n) hsmall.le) (sq_nonneg _)) _)
      (sub_le_sub_left (mul_le_mul_of_nonneg_right hsmall.le (sq_nonneg _)) _)
  have hth := ht.2.trans_lt (splitting_time_order (T := h) hε.1 hε.2 zero_lt_one).2
  have htime := closedStrongLineAdmissibleDefect_window hh δ n (hin ht)
  have htop : h ∈ (closedPoleSlab n h hh).carrier := ⟨htime.1.trans hth.le, le_rfl⟩
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (g n) ordConnected_Icc
    (hg n).locallySmooth t htime h htop hth.le
  have hk : Continuous (fun x => K n (p n) h x t) :=
    (hK.smooth.contMDiff_spatial le_rfl hth le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hcoord := (splitting_component_contMDiff (hn.smooth 0) (hin ht)).continuous.pow 2
  let ν := conjugateKernelMeasure (g n) (K n) h (p n) t
  let : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate le_rfl hth.le le_rfl (p n)
  have hi₂ : Integrable (fun x => y n 0 t x ^ 2) ν := hcoord.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hglobal := hbound t ht
  rw [Real.dist_eq] at hglobal
  change |2 * (h - t) - ∫ x, y n 0 t x ^ 2 ∂ν| < 1 at hglobal
  have hglo := (abs_lt.mp hglobal).1
  have hreal : (∫ x, y n 0 t x ^ 2 ∂ν) ≤ 2 * (h - splittingStart h ε 1) + 1 := by
    linarith only [hglo, ht.1]
  have hrep := lintegral_withDensity_eq_lintegral_mul₀
    (μ := sliceVolume (g n) t) (g := fun x => ENNReal.ofReal (y n 0 t x ^ 2))
    hk.measurable.ennreal_ofReal.aemeasurable hcoord.measurable.ennreal_ofReal.aemeasurable
  calc
    _ = ∫⁻ x, ENNReal.ofReal (K n (p n) h x t) * ENNReal.ofReal (y n 0 t x ^ 2)
        ∂sliceVolume (g n) t := by
      apply lintegral_congr
      intro x
      rw [mul_comm, ENNReal.ofReal_mul' (sq_nonneg _)]
    _ = ∫⁻ x, ENNReal.ofReal (y n 0 t x ^ 2) ∂ν := by
      rw [show ν = _ from conjugateKernelMeasure_of_lt (g n) (K n) hth (p n)]
      exact hrep.symm
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal hi₂ (ae_of_all _ fun x => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hreal

end RicciFlow.VolumeDichotomy
