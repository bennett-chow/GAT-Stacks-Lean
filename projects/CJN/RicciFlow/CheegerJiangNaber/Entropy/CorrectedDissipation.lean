/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Entropy.DissipationRegularity
import RicciFlow.CheegerJiangNaber.Entropy.GradientCorrection
import RicciFlow.CheegerJiangNaber.Entropy.HessianEnergy

/-! The full corrected dissipation in Theorem 4.22(1), retaining both its Ricci
term and its extra nonnegative gradient term. -/

noncomputable section
open Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Operator Geometry.Connection
  Geometry.Riemannian.BonnetMyers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I M}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual compact-cutoff integral of `|Hess f - g/(2t)|² + Ric(∇f,∇f)`
plus the printed `2(n-1)δ²|∇f|²` correction. -/
def localizedCorrectedDissipation (g : SmoothRiemannianMetric I M) (n : ℕ)
    (ρ : ℝ → M → M → ℝ) (φ : M → ℝ) (δ t : ℝ) (x : M) : ℝ :=
  ∫ y, (entropyDissipation g n ρ t x y + 2 * ((n : ℝ) - 1) * δ ^ 2 *
    normGradSqFun g (heatLogDensity n ρ t x) y) * φ y ∂kernelMeasure g ρ t x

variable [NeZero (Module.finrank ℝ E)]

/-- Splitting the corrected integral is justified by genuine spatial
integrability of both summands. -/
theorem PositiveHeatKernel.localizedCorrectedDissipation_eq (K : PositiveHeatKernel g)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (δ : ℝ) {t : ℝ} (ht : 0 < t) (x : M) :
    localizedCorrectedDissipation g (Module.finrank ℝ E) K.density φ δ t x =
      (∫ y, entropyDissipation g (Module.finrank ℝ E) K.density t x y * φ y
        ∂kernelMeasure g K.density t x) +
      2 * ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 *
        localizedGradientEnergy g (Module.finrank ℝ E) K.density φ t x := by
  let n := Module.finrank ℝ E
  let ν := kernelMeasure g K.density t x
  let : IsProbabilityMeasure ν := K.isProbabilityMeasure ht x
  have hD := K.integrable_cutoffEntropyDissipation hφ.continuous hc ht x
  have hG : Integrable (fun y => normGradSqFun g (heatLogDensity n K.density t x) y * φ y) ν :=
    ((normGradSqFun_contMDiff g (K.heatLogDensity_smooth n ht x)).continuous.mul hφ.continuous)
      |>.integrable_of_hasCompactSupport hc.mul_left
  unfold localizedCorrectedDissipation
  calc
    _ = ∫ y, (entropyDissipation g n K.density t x y * φ y +
        (2 * ((n : ℝ) - 1) * δ ^ 2) *
          (normGradSqFun g (heatLogDensity n K.density t x) y * φ y)) ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun y => by ring)
    _ = _ := by
      rw [integral_add hD (hG.const_mul _), integral_const_mul]
      rfl

/-- The Ricci lower bound leaves a nonnegative surplus over the genuine
Hessian-defect energy. -/
theorem PositiveHeatKernel.hessianEnergy_le_correctedDissipation (K : PositiveHeatKernel g)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (hφ0 : ∀ y, 0 ≤ φ y) (δ : ℝ)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    {t : ℝ} (ht : 0 < t) (x : M) :
    localizedHessianDefectEnergy g (Module.finrank ℝ E) K.density φ t x ≤
      localizedCorrectedDissipation g (Module.finrank ℝ E) K.density φ δ t x := by
  rw [K.localizedCorrectedDissipation_eq hφ hc δ ht x]
  have hD := K.integral_dissipation_lower_bound hφ hc hφ0 hRic ht x
  have hn : 1 ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Module.finrank ℝ E))
  have hG := localizedGradientEnergy_nonneg g (Module.finrank ℝ E) K.density hφ0 t x
  have hκG : 0 ≤ ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 *
      localizedGradientEnergy g (Module.finrank ℝ E) K.density φ t x :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hn) (sq_nonneg δ)) hG
  nlinarith only [hD, hκG]

/-- Positive-time continuity of the full corrected spatial energy. This is
sufficient for its integrability on every closed positive time interval. -/
theorem PositiveHeatKernel.correctedDissipation_continuousOn (K : PositiveHeatKernel g)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (δ : ℝ) (x : M) :
    ContinuousOn
      (fun s => localizedCorrectedDissipation g (Module.finrank ℝ E) K.density φ δ s x)
      (Ioi 0) := by
  intro t ht
  have hd := (K.cutoffDissipation_differentiableAt hφ hc ht x).add
    ((K.localizedGradientEnergy_differentiableAt (Module.finrank ℝ E) hφ hc ht x).const_mul
      (2 * ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
  have he : (fun s => localizedCorrectedDissipation g (Module.finrank ℝ E) K.density φ δ s x)
      =ᶠ[𝓝 t] (fun s => (∫ y,
        entropyDissipation g (Module.finrank ℝ E) K.density s x y * φ y
          ∂kernelMeasure g K.density s x) +
        2 * ((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2 *
          localizedGradientEnergy g (Module.finrank ℝ E) K.density φ s x) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact K.localizedCorrectedDissipation_eq hφ hc δ hs x
  exact (hd.congr_of_eventuallyEq he).continuousAt.continuousWithinAt

end CheegerJiangNaber
