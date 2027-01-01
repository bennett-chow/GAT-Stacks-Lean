/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolic
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapterHardenedExamples

/-!
# Non-vacuity of local parabolic compactness on a `LocalFlowLimit`

The headline theorems of `LocalFlowLimitParabolic` applied, with every hypothesis discharged, to
the local flow limit `HardenedExamples.staticCircleLimit` of the constant sequence of the static
flat circle (window `[-1, 1]`, convergence window `[0, 1]`):

- `staticCircle_exists_density_smooth_limit`: the constant conjugate heat density `u ≡ 1`
  (`Δ 1 = 0` and `R = 0` in dimension one; slice mass the finite volume of the circle), through
  `exists_density_smooth_limit_of_total_mass`; the limit is identified as `v = 1` on the window.
- `staticCircle_exists_heat_smooth_limit`: the constant heat flow `u ≡ -1` with `|u| ≤ 1` (a
  solution with no sign), through `exists_heat_smooth_limit`; the limit is `v = -1`.
- `staticCircle_density_limit_on_ball`: the consumer shape for later lanes, combining the density
  limit with a connected relatively compact ball from `exists_ball`: uniform convergence on the
  compact set `[1/4, 3/4] × closure(B)`.
-/

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Geometry.LocalFlowLimitAdapter.HardenedExamples
open Bamler.StdParabolic.StaticCircle
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.ParabolicExamples

/-- **The density limit applies to the static circle** (`exists_density_smooth_limit_of_total_mass`
with the constant density `u ≡ 1`): the pull-backs subconverge, locally uniformly and uniformly on
compacts, to a smooth limit `v` on `(0, 1) × domain` solving the conjugate heat equation of the
limit flow, and `v = 1`. -/
theorem staticCircle_exists_density_smooth_limit :
    ∃ (φ : ℕ → ℕ) (v : ℝ × staticCircleLimit.Q → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ v
        (Ioo ((-1 + 1) / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q)) ∧
      TendstoLocallyUniformlyOn
        (fun n => staticCircleLimit.pullbackFun (fun _ _ _ => (1 : ℝ)) (φ n)) v atTop
        (Ioo ((-1 + 1) / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q)) ∧
      (∀ K, K ⊆ Ioo ((-1 + 1) / 2 : ℝ) 1 ×ˢ
          (staticCircleLimit.domain : Set staticCircleLimit.Q) → IsCompact K →
        TendstoUniformlyOn
          (fun n => staticCircleLimit.pullbackFun (fun _ _ _ => (1 : ℝ)) (φ n)) v atTop K) ∧
      (∀ σ ∈ Ioo ((-1 + 1) / 2 : ℝ) 1, ∀ x : staticCircleLimit.domain,
        HasDerivAt (fun σ' => v (σ', x.val))
          (-(laplacian (LeviCivita (staticCircleLimit.limit σ)) (staticCircleLimit.limit σ)
              (fun z : staticCircleLimit.domain => v (σ, z.val)) x -
            metricScalarAt (staticCircleLimit.limit σ) x * v (σ, x.val))) σ) ∧
      ∀ z ∈ Ioo ((-1 + 1) / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q),
        v z = 1 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
      AddCircle.flatMetric) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  obtain ⟨φ, v, hφ, hvs, hvl, hvc, -, hvpde, -⟩ :=
    staticCircleLimit.exists_density_smooth_limit_of_total_mass
      (D := RealTimeInterval.closed (-1) 1 (by norm_num))
      (fun _ => isSolutionOn_staticCircle (show (-1 : ℝ) < 1 by norm_num))
      (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩) (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩)
      (fun _ _ _ => (1 : ℝ))
      (M₀ := (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) AddCircle.flatMetric
        univ).toReal) ENNReal.toReal_nonneg (fun _ => contMDiffOn_const)
      (fun _ σ _ x => by
        have h0 : metricScalarAt (staticCircle σ) x = 0 :=
          metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) x
        have h1 : laplacian (LeviCivita (staticCircle σ)) (staticCircle σ)
            (fun _ : AddCircle (1 : ℝ) => (1 : ℝ)) x = 0 :=
          laplacian_const _ _ _ _
        change HasDerivAt (fun _ => (1 : ℝ))
          (-(laplacian (LeviCivita (staticCircle σ)) (staticCircle σ)
              (fun _ : AddCircle (1 : ℝ) => (1 : ℝ)) x -
            metricScalarAt (staticCircle σ) x * 1)) σ
        rw [h0, h1]
        simpa using hasDerivAt_const σ (1 : ℝ))
      (fun _ _ _ _ => zero_le_one)
      (fun _ _ _ => by
        change ∫⁻ _, ENNReal.ofReal 1 ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
          AddCircle.flatMetric ≤ _
        rw [ENNReal.ofReal_one, lintegral_one, ENNReal.ofReal_toReal (measure_ne_top _ _)])
  exact ⟨φ, v, hφ, hvs, hvl, hvc, hvpde, fun z hz =>
    tendsto_nhds_unique (hvl.tendsto_at hz) tendsto_const_nhds⟩

/-- **The heat-flow limit applies to the static circle** (`exists_heat_smooth_limit` with the
constant solution `u ≡ -1`, `|u| ≤ 1`, no sign condition): the pull-backs subconverge, locally
uniformly, to a smooth limit `v` on `(0, 1) × domain` solving the heat equation of the limit flow,
with `|v| ≤ 1`, and `v = -1`. -/
theorem staticCircle_exists_heat_smooth_limit :
    ∃ (φ : ℕ → ℕ) (v : ℝ × staticCircleLimit.Q → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ v
        (Ioo ((-1 + 1) / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q)) ∧
      TendstoLocallyUniformlyOn
        (fun n => staticCircleLimit.pullbackFun (fun _ _ _ => (-1 : ℝ)) (φ n)) v atTop
        (Ioo ((-1 + 1) / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q)) ∧
      (∀ σ ∈ Ioo ((-1 + 1) / 2 : ℝ) 1, ∀ x : staticCircleLimit.domain,
        HasDerivAt (fun σ' => v (σ', x.val))
          (laplacian (LeviCivita (staticCircleLimit.limit σ)) (staticCircleLimit.limit σ)
            (fun z : staticCircleLimit.domain => v (σ, z.val)) x) σ) ∧
      (∀ z ∈ Ioo ((-1 + 1) / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q),
        |v z| ≤ 1) ∧
      ∀ z ∈ Ioo ((-1 + 1) / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q),
        v z = -1 := by
  obtain ⟨φ, v, hφ, hvs, hvl, -, -, hvpde, hvC⟩ :=
    staticCircleLimit.exists_heat_smooth_limit
      (D := RealTimeInterval.closed (-1) 1 (by norm_num))
      (fun _ => isSolutionOn_staticCircle (show (-1 : ℝ) < 1 by norm_num))
      (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩) (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩)
      (fun _ _ _ => (-1 : ℝ)) (C := 1) (fun _ => contMDiffOn_const)
      (fun _ σ _ x => by
        change HasDerivAt (fun _ => (-1 : ℝ))
          (laplacian (LeviCivita (staticCircle σ)) (staticCircle σ)
            (fun _ : AddCircle (1 : ℝ) => (-1 : ℝ)) x) σ
        rw [laplacian_const]
        exact hasDerivAt_const σ (-1 : ℝ))
      (fun _ _ _ _ => by norm_num)
  exact ⟨φ, v, hφ, hvs, hvl, hvpde, hvC, fun z hz =>
    tendsto_nhds_unique (hvl.tendsto_at hz) tendsto_const_nhds⟩

/-- **The consumer shape: the density limit on a ball** (for lanes L4–L6). Combining
`staticCircle_exists_density_smooth_limit` with a connected relatively compact ball `B` about the
limit base point from `exists_ball` (`Ball.isCompact_closure_image`,
`Ball.closure_image_subset_domain`), the pulled-back densities converge uniformly on the compact
set `[1/4, 3/4] × closure(B)`, to the limit `v = 1`. -/
theorem staticCircle_density_limit_on_ball :
    ∃ (φ : ℕ → ℕ) (v : ℝ × staticCircleLimit.Q → ℝ) (ρ : ℝ), StrictMono φ ∧ 0 < ρ ∧
      ∃ B : staticCircleLimit.Ball ⟨staticCircleLimit.center, staticCircleLimit.center_mem⟩ ρ,
        TendstoUniformlyOn
          (fun n => staticCircleLimit.pullbackFun (fun _ _ _ => (1 : ℝ)) (φ n)) v atTop
          (Icc (1 / 4 : ℝ) (3 / 4) ×ˢ
            closure (Subtype.val '' (B.opens : Set staticCircleLimit.domain))) ∧
        ∀ z ∈ Icc (1 / 4 : ℝ) (3 / 4) ×ˢ
            closure (Subtype.val '' (B.opens : Set staticCircleLimit.domain)), v z = 1 := by
  obtain ⟨φ, v, hφ, -, -, hvc, -, hv1⟩ := staticCircle_exists_density_smooth_limit
  obtain ⟨ρ₀, hρ₀, hB⟩ :=
    staticCircleLimit.exists_ball ⟨staticCircleLimit.center, staticCircleLimit.center_mem⟩
  obtain ⟨B⟩ := hB ρ₀ hρ₀ le_rfl
  have hsub : Icc (1 / 4 : ℝ) (3 / 4) ×ˢ
      closure (Subtype.val '' (B.opens : Set staticCircleLimit.domain)) ⊆
      Ioo ((-1 + 1) / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q) :=
    prod_mono (fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
      B.closure_image_subset_domain
  exact ⟨φ, v, ρ₀, hφ, hρ₀, B, hvc _ hsub (isCompact_Icc.prod B.isCompact_closure_image),
    fun z hz => hv1 z (hsub hz)⟩

end RicciFlow.Geometry.LocalFlowLimitAdapter.ParabolicExamples

end
