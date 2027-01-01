/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.CenterTransport
import Mathlib.Tactic.FieldSimp

/-!
# Source-distance comparison through actual heat-kernel centers

Two actual centers at the original time compare arbitrary original poles
with the distance between their later poles. The weighted square form
retains the exact coefficients used in Bamler I's Gaussian bootstrap,
arXiv:2008.07093v3, lines 1665–1676.

The original and later metric slices, the same actual kernel, and equal
time are retained. No Gaussian estimate or distance minimizer is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M] [I.Boundaryless]

/-- Arbitrary original poles are separated by at most their two center
errors, the later-pole distance, and the two actual center root budgets. -/
theorem IsHnCenter.source_dist_le_of_center_transport
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hrb : r ≤ b)
    (hSR : ∀ q ∈ Ioo s r, ∀ (y : M) (v : TangentSpace I y),
      -2 * ricciTensor (g q) y v v ≤ deriv (fun u => (g u).inner y v v) q)
    {v₁ v₂ z₁ z₂ : M} (hz₁ : IsHnCenter g K v₁ r s z₁)
    (hz₂ : IsHnCenter g K v₂ r s z₂) (w₁ w₂ : M) :
    (riemannianEDistOf (g s) w₁ w₂).toReal ≤
      (riemannianEDistOf (g s) z₁ w₁).toReal +
        (riemannianEDistOf (g s) z₂ w₂).toReal +
        (riemannianEDistOf (g r) v₁ v₂).toReal +
        2 * Real.sqrt (Hn (Module.finrank ℝ E) * (r - s)) := by
  have h₁ := riemannianEDistOf_toReal_triangle (g s) w₁ z₁ w₂
    (riemannianEDistOf_ne_top (g s) w₁ z₁) (riemannianEDistOf_ne_top (g s) z₁ w₂)
  have h₂ := riemannianEDistOf_toReal_triangle (g s) z₁ z₂ w₂
    (riemannianEDistOf_ne_top (g s) z₁ z₂) (riemannianEDistOf_ne_top (g s) z₂ w₂)
  have hc := hz₁.dist_le_center_transport hK hg has hrb hSR hz₂
  rw [riemannianEDistOf_comm (g s) w₁ z₁] at h₁
  linarith only [h₁, h₂, hc]

/-- The weighted squared comparison with the exact three-error coefficient
of the source Gaussian bootstrap. The weight need only be positive. -/
theorem IsHnCenter.source_dist_sq_le_of_center_transport
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hrb : r ≤ b)
    (hSR : ∀ q ∈ Ioo s r, ∀ (y : M) (v : TangentSpace I y),
      -2 * ricciTensor (g q) y v v ≤ deriv (fun u => (g u).inner y v v) q)
    {v₁ v₂ z₁ z₂ : M} (hz₁ : IsHnCenter g K v₁ r s z₁)
    (hz₂ : IsHnCenter g K v₂ r s z₂) (w₁ w₂ : M)
    {β : ℝ} (hβ : 0 < β) :
    (riemannianEDistOf (g s) w₁ w₂).toReal ^ 2 ≤
      (1 + β) * (riemannianEDistOf (g r) v₁ v₂).toReal ^ 2 +
        3 * (1 + β) / β *
          ((riemannianEDistOf (g s) z₁ w₁).toReal ^ 2 +
            (riemannianEDistOf (g s) z₂ w₂).toReal ^ 2 +
            4 * Hn (Module.finrank ℝ E) * (r - s)) := by
  let d := (riemannianEDistOf (g s) w₁ w₂).toReal
  let D := (riemannianEDistOf (g r) v₁ v₂).toReal
  let e₁ := (riemannianEDistOf (g s) z₁ w₁).toReal
  let e₂ := (riemannianEDistOf (g s) z₂ w₂).toReal
  let h := Real.sqrt (Hn (Module.finrank ℝ E) * (r - s))
  let u := e₁ + e₂ + 2 * h
  have hlinear : d ≤ D + u := by
    have hh := hz₁.source_dist_le_of_center_transport hK hg has hrb hSR hz₂ w₁ w₂
    dsimp only [d, D, u, e₁, e₂, h]
    linarith only [hh]
  have hsq : d ^ 2 ≤ (D + u) ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hlinear 2
  have hsqrt : h ^ 2 = Hn (Module.finrank ℝ E) * (r - s) :=
    Real.sq_sqrt (mul_nonneg (Hn_pos _).le (sub_nonneg.mpr hz₁.1))
  have htriple : u ^ 2 ≤
      3 * (e₁ ^ 2 + e₂ ^ 2 + 4 * Hn (Module.finrank ℝ E) * (r - s)) := by
    dsimp only [u]
    nlinarith only [sq_nonneg (e₁ - e₂), sq_nonneg (e₁ - 2 * h),
      sq_nonneg (e₂ - 2 * h), hsqrt]
  have hyoung : β * (D + u) ^ 2 ≤
      β * (1 + β) * D ^ 2 + (1 + β) * u ^ 2 := by
    nlinarith only [sq_nonneg (β * D - u)]
  have hnum : β * d ^ 2 ≤ β * (1 + β) * D ^ 2 +
      3 * (1 + β) *
        (e₁ ^ 2 + e₂ ^ 2 + 4 * Hn (Module.finrank ℝ E) * (r - s)) := by
    calc
      _ ≤ β * (D + u) ^ 2 := mul_le_mul_of_nonneg_left hsq hβ.le
      _ ≤ β * (1 + β) * D ^ 2 + (1 + β) * u ^ 2 := hyoung
      _ ≤ β * (1 + β) * D ^ 2 + (1 + β) *
          (3 * (e₁ ^ 2 + e₂ ^ 2 + 4 * Hn (Module.finrank ℝ E) * (r - s))) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left htriple (by positivity))
      _ = _ := by ring
  change d ^ 2 ≤ (1 + β) * D ^ 2 + 3 * (1 + β) / β *
    (e₁ ^ 2 + e₂ ^ 2 + 4 * Hn (Module.finrank ℝ E) * (r - s))
  apply (mul_le_mul_iff_of_pos_left hβ).mp
  calc
    β * d ^ 2 ≤ _ := hnum
    _ = _ := by
      field_simp [ne_of_gt hβ]

end RicciFlow.Analysis.Heat.Evolving
