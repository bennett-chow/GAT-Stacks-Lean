/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartKernelSpeedBCutoff
import RicciFlow.Bamler.MetricFlow.RegularChartBarrierExamples
import RicciFlow.Geometry.Flow.RicciFlow.ChartCutoffExamples

/-!
# Non-vacuity of the chart cutoff of Lemma 9.19(b) (CP-G2c)

- `RicciFlow.Geometry.ChartCutoff.Examples.exists_flowCutoff_of_rm_bound_staticCircle`: Theorem
  W0 without the Shi-shaped hypothesis (`exists_flowCutoff_of_rm_bound`) on the static flat circle
  `staticCircle t = (ℝ/ℤ, dθ²)`, on the slab `[0, 1]` at scale `r = 2` with `A = 1`, where the
  circle is collapsed (`N_0(2) ≥ 2`). Degenerate (R-AIR4 AD-2): every point lies within `1/2` of
  `0`, so the plateau `B(0, 1/2)` is dense and `w ≡ 1`.
- `RicciFlow.Geometry.ChartCutoff.Examples.exists_flowCutoff_of_rm_bound_staticCircle_four_fifths`:
  the same at `r = 4/5` with `A = 2`, where collapse (`N_0(6/5) ≥ 2`) meets a non-constant
  cutoff (plateau `B(0, 1/5)`, support in `B(0, 2/5)`; the antipode is at distance `1/2`, a
  lower bound not formalized here).
- `Bamler.MetricFlow.sphereChart_exists_chartCutoff`: the regular-chart form
  `RegularChart.exists_chartCutoff` on the identity chart `sphereChart` of the shrinking round
  sphere `S²`, for every slab `[t₁, t₂]`, `t₁ < t₂ < 0`, at every centre, at a scale given by
  `sphereChart_exists_scale_curvDerivNorm_le`; every hypothesis is discharged.
-/

noncomputable section

open Set
open scoped ContDiff ENNReal Manifold

namespace RicciFlow.Geometry.ChartCutoff.Examples

open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open Bamler.StdParabolic.StaticCircle

/-- **Theorem W0 from a curvature bound alone on the collapsed static flat circle** (non-vacuity
of CP-G2c). On the slab `[0, 1]` at scale `r = 2` the circle is collapsed (`N_0(2) ≥ 2`), and the
flow cutoff of `exists_flowCutoff_of_rm_bound` exists with gradient and Laplacian bounds at every
time of the slab. Degenerate (R-AIR4 AD-2): at `r = 2` the plateau `B(0, 1/2)` is dense, so
`w ≡ 1`; see `exists_flowCutoff_of_rm_bound_staticCircle_four_fifths`. -/
theorem exists_flowCutoff_of_rm_bound_staticCircle :
    2 ≤ fiberCount (staticCircle 1) 0 0 2 ∧
    ∃ C : ℝ, 0 < C ∧ ∃ w : AddCircle (1 : ℝ) → ℝ,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, riemannianEDistOf (staticCircle 1) 0 y < ENNReal.ofReal (2 / 4) → w y = 1) ∧
      tsupport w ⊆ {y | riemannianEDistOf (staticCircle 1) 0 y < ENNReal.ofReal (2 / 2)} ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
        Real.sqrt ((staticCircle s).inner y (gradientFun (staticCircle s) w y)
          (gradientFun (staticCircle s) w y)) ≤ C / 2 ∧
        |laplacian (Geometry.Connection.LeviCivita (staticCircle s)) (staticCircle s) w y| ≤
          C / 2 ^ 2 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  refine ⟨two_le_fiberCount_staticCircle 1, ?_⟩
  obtain ⟨C, hC, hcut⟩ := exists_flowCutoff_of_rm_bound.{0} ℝ 1
  obtain ⟨hcpt, -⟩ := staticCircle_hypotheses 1 (0 : AddCircle (1 : ℝ)) (r := 2)
  obtain ⟨w, hw, h01, h1, hsupp, hder⟩ := hcut (AddCircle (1 : ℝ)) staticCircle
    isRicciFlowOn_staticCircle (t₁ := 0) (t₂ := 1) (r := 2) 0 one_pos (subset_univ _) two_pos
    (by norm_num) hcpt
    (fun s _ y _ => by
      rw [curvDerivNorm_staticCircle]
      positivity)
  exact ⟨C, hC, w, hw, h01, h1, hsupp, fun s hs y => ⟨(hder s hs y).1, (hder s hs y).2.1⟩⟩

/-- **Theorem W0 from a curvature bound alone on the collapsed static flat circle at `r = 4/5`**
(non-vacuity of CP-G2c; R-AIR4 AD-2). On the slab `[0, 1]` with `A = 2` (`1 ≤ 2 (4/5)²`) the
circle is collapsed (`N_0(6/5) ≥ 2`), and the flow cutoff of `exists_flowCutoff_of_rm_bound`
exists with `w = 1` on `B(0, 1/5)`, `tsupport w ⊆ B(0, 2/5)` and gradient and Laplacian bounds at
every time of the slab. The cutoff is not constant (the antipode is at distance `1/2 > 2/5`; not
formalized). -/
theorem exists_flowCutoff_of_rm_bound_staticCircle_four_fifths :
    2 ≤ fiberCount (staticCircle 1) 0 0 (6 / 5) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ w : AddCircle (1 : ℝ) → ℝ,
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, riemannianEDistOf (staticCircle 1) 0 y < ENNReal.ofReal (1 / 5) → w y = 1) ∧
      tsupport w ⊆ {y | riemannianEDistOf (staticCircle 1) 0 y < ENNReal.ofReal (2 / 5)} ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y,
        Real.sqrt ((staticCircle s).inner y (gradientFun (staticCircle s) w y)
          (gradientFun (staticCircle s) w y)) ≤ C / (4 / 5) ∧
        |laplacian (Geometry.Connection.LeviCivita (staticCircle s)) (staticCircle s) w y| ≤
          C / (4 / 5) ^ 2 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  refine ⟨two_le_fiberCount_staticCircle_six_fifths 1, ?_⟩
  obtain ⟨C, hC, hcut⟩ := exists_flowCutoff_of_rm_bound.{0} ℝ 2
  obtain ⟨hcpt, -⟩ := staticCircle_hypotheses 1 (0 : AddCircle (1 : ℝ)) (r := 4 / 5)
  obtain ⟨w, hw, h01, h1, hsupp, hder⟩ := hcut (AddCircle (1 : ℝ)) staticCircle
    isRicciFlowOn_staticCircle (t₁ := 0) (t₂ := 1) (r := 4 / 5) 0 one_pos (subset_univ _)
    (by norm_num) (by norm_num) hcpt
    (fun s _ y _ => by
      rw [curvDerivNorm_staticCircle]
      positivity)
  have e1 : (4 / 5 : ℝ) / 4 = 1 / 5 := by norm_num
  have e2 : (4 / 5 : ℝ) / 2 = 2 / 5 := by norm_num
  rw [e1] at h1
  rw [e2] at hsupp
  exact ⟨C, hC, w, hw, h01, h1, hsupp, fun s hs y => ⟨(hder s hs y).1, (hder s hs y).2.1⟩⟩

end RicciFlow.Geometry.ChartCutoff.Examples

namespace Bamler.MetricFlow

open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open Bamler.SmoothFlow Bamler.SmoothFlow.ShrinkingRoundSphere

/-- **The chart cutoff of Lemma 9.19(b) on an actual regular chart** (non-vacuity of
`RegularChart.exists_chartCutoff`): on the identity chart `sphereChart` of the shrinking round
sphere, for `t₁ < t₂ < 0` there are a scale `r > 0` and a constant `C > 0` such that at every
centre `p` one smooth time-independent `w : S² → [0, 1]` has `w = 1` on `B_{g_{t₂}}(p, r/4)`,
`tsupport w ⊆ B_{g_{t₂}}(p, r/2)`, and `|∇w|_{g_s} ≤ C/r`, `|Δ_{g_s} w| ≤ C/r²` for every
`s ∈ [t₁, t₂]`. -/
theorem sphereChart_exists_chartCutoff {t₁ t₂ : ℝ} (h₁₂ : t₁ < t₂) (h₂ : t₂ < 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 < C ∧ ∀ p : sphereChart.Carrier,
      ∃ w : sphereChart.Carrier → ℝ, ContMDiff (𝓡 sphereChart.dim) 𝓘(ℝ, ℝ) ∞ w ∧
        (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
        (∀ y, riemannianEDistOf (sphereChart.metric t₂) p y < ENNReal.ofReal (r / 4) →
          w y = 1) ∧
        tsupport w ⊆
          {y | riemannianEDistOf (sphereChart.metric t₂) p y < ENNReal.ofReal (r / 2)} ∧
        ∀ s ∈ Icc t₁ t₂, ∀ y,
          Real.sqrt ((sphereChart.metric s).inner y (gradientFun (sphereChart.metric s) w y)
            (gradientFun (sphereChart.metric s) w y)) ≤ C / r ∧
          |laplacian (Geometry.Connection.LeviCivita (sphereChart.metric s))
            (sphereChart.metric s) w y| ≤ C / r ^ 2 := by
  obtain ⟨ρ, hρ, hgeom⟩ := sphereChart_exists_scale_curvDerivNorm_le h₁₂.le h₂
  have hr : 0 < ρ / 2 := by positivity
  have h2r : 2 * (ρ / 2) = ρ := by ring
  obtain ⟨C, hC, hcut⟩ := RegularChart.exists_chartCutoff.{0} 2 two_ne_zero
    ((t₂ - t₁) / (ρ / 2) ^ 2)
  refine ⟨ρ / 2, hr, C, hC, fun p => ?_⟩
  obtain ⟨hcpt, hcurv⟩ := hgeom p
  obtain ⟨w, hw, h01, h1, hsupp, hder⟩ := hcut sphereFlow sphereChart rfl p
    (h₁₂.trans h₂ : t₁ < 0) (h₂ : t₂ < 0) h₁₂ hr
    (div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')).ge (by rwa [h2r])
    (fun z hz => (hcurv z (by rwa [h2r] at hz)).trans
      (inv_anti₀ (pow_pos hr 2) (pow_le_pow_left₀ hr.le (by linarith) 2)))
  exact ⟨w, hw, h01, h1, hsupp, fun s hs y => ⟨(hder s hs y).1, (hder s hs y).2.1⟩⟩

end Bamler.MetricFlow
