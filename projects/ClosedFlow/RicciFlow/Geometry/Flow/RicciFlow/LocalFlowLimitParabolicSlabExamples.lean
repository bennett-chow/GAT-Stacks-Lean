/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicSlab
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicExamples

/-!
# Non-vacuity of the time-localized heat-flow limit on a `LocalFlowLimit`

- `staticCircle_exists_heat_smooth_limit_of_le`: `exists_heat_smooth_limit_of_le` applied, with
  every hypothesis discharged, to the local flow limit `HardenedExamples.staticCircleLimit` of the
  static flat circle (convergence window `[0, 1]`) on the slab `(1/2, 1)`, with the function
  `u(σ, x) = -1` for `σ > 1/2` and `u(σ, x) = 0` for `σ ≤ 1/2`. It is smooth, solves the heat
  equation and satisfies `|u| ≤ 1` on `(1/2, 1) × M`, but is not continuous on `(0, 1) × M`, so
  `exists_heat_smooth_limit` does not apply to it. The limit is identified as `v = -1` on the
  slab.
- An `example` checking that `t₀ = (s + t)/2` recovers the conclusion of
  `exists_heat_smooth_limit`.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Geometry.LocalFlowLimitAdapter.HardenedExamples
open Bamler.StdParabolic.StaticCircle
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.ParabolicSlabExamples

/-- **The time-localized heat-flow limit applies to the static circle on `(1/2, 1)`**
(`exists_heat_smooth_limit_of_le` with `t₀ = 1/2` and the function `u = -1` after time `1/2`,
`u = 0` before, which is a bounded heat flow on `(1/2, 1)` only): the pull-backs subconverge,
locally uniformly, to a smooth limit `v` on `(1/2, 1) × domain` solving the heat equation of the
limit flow, with `|v| ≤ 1`, and `v = -1`. -/
theorem staticCircle_exists_heat_smooth_limit_of_le :
    ∃ (φ : ℕ → ℕ) (v : ℝ × staticCircleLimit.Q → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ v
        (Ioo (1 / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q)) ∧
      TendstoLocallyUniformlyOn
        (fun n => staticCircleLimit.pullbackFun
          (fun _ σ _ => if 1 / 2 < σ then (-1 : ℝ) else 0) (φ n)) v atTop
        (Ioo (1 / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q)) ∧
      (∀ σ ∈ Ioo (1 / 2 : ℝ) 1, ∀ x : staticCircleLimit.domain,
        HasDerivAt (fun σ' => v (σ', x.val))
          (laplacian (LeviCivita (staticCircleLimit.limit σ)) (staticCircleLimit.limit σ)
            (fun z : staticCircleLimit.domain => v (σ, z.val)) x) σ) ∧
      (∀ z ∈ Ioo (1 / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q),
        |v z| ≤ 1) ∧
      ∀ z ∈ Ioo (1 / 2 : ℝ) 1 ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q),
        v z = -1 := by
  obtain ⟨φ, v, hφ, hvs, hvl, -, -, hvpde, hvC⟩ :=
    staticCircleLimit.exists_heat_smooth_limit_of_le
      (D := RealTimeInterval.closed (-1) 1 (by norm_num))
      (fun _ => isSolutionOn_staticCircle (show (-1 : ℝ) < 1 by norm_num))
      (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩) (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩)
      (t₀ := 1 / 2) (by norm_num) (by norm_num)
      (fun _ σ _ => if 1 / 2 < σ then (-1 : ℝ) else 0) (C := 1)
      (fun _ => contMDiffOn_const.congr fun z hz =>
        show (if 1 / 2 < z.1 then (-1 : ℝ) else 0) = -1 from ite_eq_left hz.1.1)
      (fun _ σ hσ x => by
        change HasDerivAt (fun σ' => if 1 / 2 < σ' then (-1 : ℝ) else 0)
          (laplacian (LeviCivita (staticCircle σ)) (staticCircle σ)
            (fun _ : AddCircle (1 : ℝ) => if 1 / 2 < σ then (-1 : ℝ) else 0) x) σ
        rw [laplacian_const]
        refine (hasDerivAt_const σ (-1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hσ.1] with σ' h
        exact ite_eq_left h)
      (fun _ σ hσ _ => by
        rw [ite_eq_left hσ.1]
        norm_num)
  exact ⟨φ, v, hφ, hvs, hvl, hvpde, hvC, fun z hz =>
    tendsto_nhds_unique (hvl.tendsto_at hz)
      (tendsto_const_nhds.congr fun _ => (ite_eq_left hz.1.1).symm)⟩

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

/-- **At `t₀ = (s + t)/2` the time-localized limit is `exists_heat_smooth_limit`**: with
`t₀ = (s + t)/2` (`ht₀ := le_rfl`), the conclusion of `exists_heat_smooth_limit_of_le` is,
verbatim, that of `exists_heat_smooth_limit`. -/
example [∀ i, SigmaCompactSpace (M i)] (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    (u : ∀ i, ℝ → M i → ℝ) {C : ℝ}
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo ((s + t) / 2) t ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x) σ)
    (hC : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x, |u (L.sub k) σ x| ≤ C) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ v
        (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)) ∧
      TendstoLocallyUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop
        (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)) ∧
      (∀ K, K ⊆ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) → IsCompact K →
        TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × L.Q) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
          ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts
          (c.target ∩ c.symm ⁻¹' (Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q)))
          (fun n z => L.pullbackFun u (φ n) (c.symm z)) (fun z => v (c.symm z))) ∧
      (∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x : L.domain,
        HasDerivAt (fun σ' => v (σ', x.val))
          (laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x)
          σ) ∧
      ∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), |v z| ≤ C :=
  L.exists_heat_smooth_limit_of_le hS hslab hreg le_rfl (by linarith) u hu hPDE hC

end RicciFlow.Geometry.LocalFlowLimitAdapter.ParabolicSlabExamples

end
