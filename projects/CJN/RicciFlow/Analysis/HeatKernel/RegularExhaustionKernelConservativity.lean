/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.HeatKernel.RegularExhaustionKernelMass
import RicciFlow.Analysis.Parabolic.RegularExhaustionHeatDefect

/-!
# Integrable heat rows and conservation from constructed cutoff data

The canonical kernel is integrable, with integral at most one. Compact smooth
cutoffs whose Laplacians tend uniformly to zero and whose values tend to one
at the source imply mass one. The criterion is applied unconditionally on
compact manifolds using the constant function. Noncompact geometric cutoff
construction remains separate from this analytic implication.
-/
noncomputable section
open Manifold MeasureTheory Set Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)

theorem regularExhaustionHeatKernel_integrable
    (t : ℝ) (ht : 0 < t) (x : M) :
    Integrable (fun y => regularExhaustionHeatKernel I g t ht (x, y))
      (riemannianVolumeMeasure I M g) := by
  apply (lintegral_ofReal_ne_top_iff_integrable
    (regularExhaustionHeatKernel_row_smooth I g t ht x).continuous.aestronglyMeasurable
    (Eventually.of_forall (regularExhaustionHeatKernel_nonneg I g t ht x))).mp
  exact (lt_of_le_of_lt (regularExhaustionHeatKernel_mass_le_one I g t ht x)
    ENNReal.one_lt_top).ne

theorem regularExhaustionHeatKernel_integral_le_one
    (t : ℝ) (ht : 0 < t) (x : M) :
    (∫ y, regularExhaustionHeatKernel I g t ht (x, y) ∂riemannianVolumeMeasure I M g) ≤ 1 := by
  have hmass := regularExhaustionHeatKernel_mass_le_one I g t ht x
  rw [← ofReal_integral_eq_lintegral_ofReal
    (regularExhaustionHeatKernel_integrable I g t ht x)
    (Eventually.of_forall (regularExhaustionHeatKernel_nonneg I g t ht x))] at hmass
  exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    (by simpa only [ENNReal.ofReal_one] using hmass)

theorem regularExhaustionHeatKernel_mass_one_of_cutoffs
    (χ : ℕ → C^∞⟮I, M; ℝ⟯) (hχc : ∀ n, HasCompactSupport (χ n : M → ℝ))
    (hχle : ∀ n y, χ n y ≤ 1) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (hΔ : ∀ n y, |ΔG g (χ n) y| ≤ c n) (hlim : Tendsto c atTop (𝓝 0))
    (x : M) (hχx : Tendsto (fun n => χ n x) atTop (𝓝 1)) (t : ℝ) (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal (regularExhaustionHeatKernel I g t ht (x, y))
      ∂riemannianVolumeMeasure I M g) = 1 := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let K : M → ℝ := fun y => regularExhaustionHeatKernel I g t ht (x, y)
  have hK := regularExhaustionHeatKernel_integrable I g t ht x
  have hbound (n : ℕ) : χ n x - c n * t ≤ ∫ y, K y ∂μ := by
    have hχ : MemLp (χ n : M → ℝ) 2 μ :=
      (χ n).contMDiff.continuous.memLp_of_hasCompactSupport (hχc n)
    let U := hχ.toLp (χ n)
    have hdef := regularExhaustionHeat_smooth_laplacian_bound I g (χ n) (hχc n) U
      hχ.coeFn_toLp (hc n) (hΔ n) t ht x
    have hprod : Integrable (fun y => K y * χ n y) μ := by
      have hKLp : MemLp K 2 μ :=
        (memLp_congr_ae (regularExhaustionHeatKernel_ae_row I g t ht x)).mpr (Lp.memLp _)
      exact hKLp.integrable_mul hχ
    have hrepr : (∫ y, K y * χ n y ∂μ) = regularExhaustionSmoothHeat I g t ht U x := by
      calc
        _ = ∫ y, K y * U y ∂μ := by
          apply integral_congr_ae
          filter_upwards [hχ.coeFn_toLp] with y hy
          rw [hy]
        _ = _ := regularExhaustionHeatKernel_integral I g t ht U x
    have hle : (∫ y, K y * χ n y ∂μ) ≤ ∫ y, K y ∂μ := by
      apply integral_mono_ae hprod hK
      exact Eventually.of_forall fun y =>
        mul_le_of_le_one_right (regularExhaustionHeatKernel_nonneg I g t ht x y) (hχle n y)
    rw [hrepr] at hle
    linarith [(abs_le.mp hdef).1]
  have hlim' : Tendsto (fun n => χ n x - c n * t) atTop (𝓝 1) := by
    simpa only [zero_mul, sub_zero] using hχx.sub (hlim.mul_const t)
  have hlo : (1 : ℝ) ≤ ∫ y, K y ∂μ := le_of_tendsto hlim' (Eventually.of_forall hbound)
  have heq : (∫ y, K y ∂μ) = 1 := le_antisymm
    (regularExhaustionHeatKernel_integral_le_one I g t ht x) hlo
  rw [← ofReal_integral_eq_lintegral_ofReal hK
    (Eventually.of_forall (regularExhaustionHeatKernel_nonneg I g t ht x)), heq, ENNReal.ofReal_one]

theorem regularExhaustionHeatKernel_mass_one_compact [CompactSpace M]
    (t : ℝ) (ht : 0 < t) (x : M) :
    (∫⁻ y, ENNReal.ofReal (regularExhaustionHeatKernel I g t ht (x, y))
      ∂riemannianVolumeMeasure I M g) = 1 := by
  let χ : C^∞⟮I, M; ℝ⟯ := ⟨fun _ => 1, contMDiff_const⟩
  apply regularExhaustionHeatKernel_mass_one_of_cutoffs I g (fun _ => χ)
    (fun _ => HasCompactSupport.of_compactSpace _) (fun _ _ => le_rfl) (fun _ => 0)
    (fun _ => le_rfl) (fun _ y => ?_) tendsto_const_nhds x tendsto_const_nhds t ht
  have h : χ = ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) (M := M) 1 := rfl
  rw [h, Δ_g_const, abs_zero]
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
