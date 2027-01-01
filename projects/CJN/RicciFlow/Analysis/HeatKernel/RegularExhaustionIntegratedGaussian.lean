/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Parabolic.RegularExhaustionOffDiagonal
import RicciFlow.Analysis.HeatKernel.RegularExhaustionKernel

/-!
# Integrated Gaussian decay for the actual heat kernel

Kernel representation and finite-volume indicator functions turn the sharp
Davies–Gaffney estimate into an integral bound. Integrability is proved separately;
this statement does not assert a pointwise Gaussian bound.
-/

noncomputable section
open Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Integral.Measure
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric I M)
local notation "μ" => riemannianVolumeMeasure I M g

private theorem kernel_setIntegral_ae (t : ℝ) (ht : 0 < t)
    {S : Set M} (hS : MeasurableSet S) (hμS : μ S ≠ (⊤ : ℝ≥0∞)) :
    (fun y => ∫ x in S, regularExhaustionHeatKernel I g t ht (y, x) ∂μ) =ᵐ[μ]
      regularExhaustionHeat I g t ht (indicatorConstLp 2 hS hμS (1 : ℝ)) := by
  let F := indicatorConstLp 2 hS hμS (1 : ℝ)
  have he (y : M) : (∫ x in S, regularExhaustionHeatKernel I g t ht (y, x) ∂μ) =
      regularExhaustionSmoothHeat I g t ht F y := by
    rw [← regularExhaustionHeatKernel_integral, ← integral_indicator hS]
    apply integral_congr_ae
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hS) (hμs := hμS) (c := (1 : ℝ))]
      with x hx
    change _ = _ * F x
    rw [hx]
    by_cases hxs : x ∈ S <;> simp [hxs]
  have H := regularExhaustionSmoothHeat_ae I g t ht F
  rw [regularExhaustionHeatSemigroup_apply_pos I g ht] at H
  exact Filter.EventuallyEq.trans (Eventually.of_forall he) H

/-- The heat-kernel average over a finite-volume set is integrable on any finite-volume set. -/
theorem regularExhaustionHeatKernel_setIntegral_integrableOn (t : ℝ) (ht : 0 < t)
    {S T : Set M} (hS : MeasurableSet S) (hμS : μ S ≠ (⊤ : ℝ≥0∞)) (hμT : μ T ≠ (⊤ : ℝ≥0∞)) :
    IntegrableOn (fun y => ∫ x in S, regularExhaustionHeatKernel I g t ht (y, x) ∂μ) T μ := by
  let F := indicatorConstLp 2 hS hμS (1 : ℝ)
  let : IsFiniteMeasure ((μ).restrict T) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hμT.lt_top⟩
  have H := MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    ((Lp.memLp (regularExhaustionHeat I g t ht F)).restrict T)
  exact H.congr (ae_restrict_of_ae (kernel_setIntegral_ae I g t ht hS hμS).symm)

/-- Sharp integrated Gaussian decay for the actual kernel between separated finite-volume sets. -/
theorem regularExhaustionHeatKernel_integrated_gaussian [ConnectedSpace M]
    (t : ℝ) (ht : 0 < t) {S T : Set M}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hμS : μ S ≠ (⊤ : ℝ≥0∞)) (hμT : μ T ≠ (⊤ : ℝ≥0∞))
    {r : ℝ} (hr : 0 ≤ r)
    (hsep : ∀ x ∈ S, ∀ y ∈ T, ENNReal.ofReal r ≤ riemannianEDistOf g x y) :
    (∫ y in T, ∫ x in S, regularExhaustionHeatKernel I g t ht (y, x) ∂μ ∂μ) ≤
      Real.exp (-(r ^ 2) / (4 * t)) * Real.sqrt ((μ).real S) * Real.sqrt ((μ).real T) := by
  let F := indicatorConstLp 2 hS hμS (1 : ℝ)
  let G := indicatorConstLp 2 hT hμT (1 : ℝ)
  have hF : ∀ᵐ x ∂μ, F x ≠ 0 → x ∈ S := by
    filter_upwards [indicatorConstLp_coeFn_notMem (p := 2) (hs := hS) (hμs := hμS)
      (c := (1 : ℝ))] with x hx hFx
    by_contra hxs
    exact hFx (hx hxs)
  have hG : ∀ᵐ x ∂μ, G x ≠ 0 → x ∈ T := by
    filter_upwards [indicatorConstLp_coeFn_notMem (p := 2) (hs := hT) (hμs := hμT)
      (c := (1 : ℝ))] with x hx hGx
    by_contra hxt
    exact hGx (hx hxt)
  have hb := regularExhaustionHeat_davies_gaffney I g S T hr ht hsep F G hF hG
  have hi : ⟪regularExhaustionHeat I g t ht F, G⟫_ℝ =
      ∫ y in T, ∫ x in S, regularExhaustionHeatKernel I g t ht (y, x) ∂μ ∂μ := by
    rw [real_inner_comm, L2.inner_indicatorConstLp_one hT hμT]
    exact integral_congr_ae (ae_restrict_of_ae (kernel_setIntegral_ae I g t ht hS hμS).symm)
  have hFn : ‖F‖ = Real.sqrt ((μ).real S) := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    norm_num [Real.sqrt_eq_rpow]
  have hGn : ‖G‖ = Real.sqrt ((μ).real T) := by
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    norm_num [Real.sqrt_eq_rpow]
  rw [hi, hFn, hGn] at hb
  exact (le_abs_self _).trans hb
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
end
