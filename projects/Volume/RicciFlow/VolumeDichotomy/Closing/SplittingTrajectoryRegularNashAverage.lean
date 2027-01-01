/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashLocal
import RicciFlow.Bamler.Entropy.SmallTime
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Original-kernel entropy on the literal shrinking age band

Only almost every admitted age needs the core/tail bounds. This retains the
exceptional-age qualification in Bamler III v2 `Thm_NN_in_limit_c` and uses
precisely the normalization appearing in `Thm_limit_from_strong_splitting`.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry Manifold
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Topology Manifold ContDiff
namespace RicciFlow.VolumeDichotomy.Closing

/-- An almost-everywhere lower bound survives normalized averaging over the
actual half-age band, with no loss in its constant. -/
theorem half_age_average_ge_of_ae
    {F : ℝ → ℝ} {τ L : ℝ} (hτ : 0 < τ)
    (hF : IntervalIntegrable F volume (τ / 2) τ)
    (hlower : ∀ᵐ ξ ∂volume.restrict (Icc (τ / 2) τ), L ≤ F ξ) :
    L ≤ (2 / τ) * ∫ ξ in (τ / 2)..τ, F ξ := by
  have hle : τ / 2 ≤ τ := by linarith
  have hi := intervalIntegral.integral_mono_ae_restrict hle
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => L) volume (τ / 2) τ)
    hF hlower
  have hm := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 / τ)
  rw [intervalIntegral.integral_const] at hm
  have he : (2 / τ) * ((τ - τ / 2) * L) = L := by
    field_simp [hτ.ne']
    ring
  simpa only [smul_eq_mul, he] using hm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original compact kernel supplies actual age integrability; local
Gaussian-core and probability-tail errors give the same averaged Nash bound.
Neither the kernel nor its moving sample times are replaced. -/
theorem pointedNashEntropy_half_age_average_ge_neg_of_core_and_tail
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T τ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hT : T ≤ b) (hτ : 0 < τ) (hadmit : τ ≤ T - a)
    (p : M) (B : ℝ → Set M) (hB : ∀ ξ, MeasurableSet (B ξ))
    {C ε : ℝ} (hC : 0 ≤ C)
    (hdata : ∀ᵐ ξ ∂volume.restrict (Icc (τ / 2) τ),
      (∀ᵐ y ∂conjugateKernelMeasure g K T p (T - ξ),
        -C ≤ kernelPotential g K (T - ξ) T p y) ∧
      ((Module.finrank ℝ E : ℝ) / 2 - ε ≤
        ∫ y in B ξ, kernelPotential g K (T - ξ) T p y
          ∂conjugateKernelMeasure g K T p (T - ξ)) ∧
      (conjugateKernelMeasure g K T p (T - ξ)).real (B ξ)ᶜ ≤ ε) :
    -(C + 1) * ε ≤
      (2 / τ) * ∫ ξ in (τ / 2)..τ, pointedNashEntropy g K (T - ξ) T p := by
  have hle : τ / 2 ≤ τ := by linarith
  have hc := (pointedNashEntropy_continuousOn_scale hK hg hT p).mono
    (show uIcc (τ / 2) τ ⊆ Ioc 0 (T - a) from by
      rw [uIcc_of_le hle]
      intro ξ hξ
      exact ⟨by linarith [hξ.1], hξ.2.trans hadmit⟩)
  apply half_age_average_ge_of_ae hτ hc.intervalIntegrable
  filter_upwards [hdata, ae_restrict_mem measurableSet_Icc] with ξ hξ hξage
  exact pointedNashEntropy_ge_neg_of_core_and_tail hK
    (by linarith [hξage.2]) (by linarith [hξage.1]) hT p (hB ξ) hC
    hξ.1 hξ.2.1 hξ.2.2

end RicciFlow.VolumeDichotomy.Closing
