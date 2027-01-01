/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicDensitySlab
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicExamples

/-!
# Non-vacuity of the time-localized conjugate-density limit on a `LocalFlowLimit`

- `staticCircle_exists_density_smooth_limit_of_subset`: `exists_density_smooth_limit_of_subset`
  applied, with every hypothesis discharged, to the local flow limit
  `HardenedExamples.staticCircleLimit` of the static flat circle (convergence window `[0, 1]`) on
  the slab `(1/4, 3/4)`, strictly inside the window at both ends, with the function
  `u(σ, x) = 1` for `σ ∈ (1/4, 3/4)` and `u(σ, x) = 0` otherwise. It is smooth, a nonnegative
  conjugate heat density (`Δ 1 = 0`, `R = 0` in dimension one) and has finite slice mass on
  `(1/4, 3/4) × M`, but is not continuous on `(0, 1) × M`, nor on `(1/4, 1) × M`, nor on
  `(0, 3/4) × M`, so neither `exists_density_smooth_limit` nor a one-sided localization applies to
  it. The limit is identified as `v = 1` on the slab.
- An `example` checking that `a = (s + t)/2`, `b = t` recovers the conclusion of
  `exists_density_smooth_limit` from its hypotheses.
- An `example` checking that P-TL's coefficient lemma
  `LocalFlowLimit.parabolicCoefficientConvergence_forward_of_le` follows from
  `parabolicCoefficientConvergence_forward` by the translation lemma
  `ParabolicCoefficientConvergence.comp_const_add`.
-/

open Set Filter MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic
open RicciFlow.Geometry.LocalFlowLimitAdapter.HardenedExamples
open Bamler.StdParabolic.StaticCircle
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter.ParabolicDensitySlabExamples

/-- **The time-localized density limit applies to the static circle on `(1/4, 3/4)`**
(`exists_density_smooth_limit_of_subset` with `a = 1/4`, `b = 3/4` and the function `u = 1` on
`(1/4, 3/4)`, `u = 0` outside, which is a nonnegative conjugate heat density of bounded mass on
`(1/4, 3/4)` only): the pull-backs subconverge, locally uniformly, to a smooth limit `v` on
`(1/4, 3/4) × domain` solving the conjugate heat equation of the limit flow, and `v = 1`. -/
theorem staticCircle_exists_density_smooth_limit_of_subset :
    ∃ (φ : ℕ → ℕ) (v : ℝ × staticCircleLimit.Q → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ v
        (Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q)) ∧
      TendstoLocallyUniformlyOn
        (fun n => staticCircleLimit.pullbackFun
          (fun _ σ _ => if 1 / 4 < σ ∧ σ < 3 / 4 then (1 : ℝ) else 0) (φ n)) v atTop
        (Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q)) ∧
      (∀ σ ∈ Ioo (1 / 4 : ℝ) (3 / 4), ∀ x : staticCircleLimit.domain,
        HasDerivAt (fun σ' => v (σ', x.val))
          (-(laplacian (LeviCivita (staticCircleLimit.limit σ)) (staticCircleLimit.limit σ)
              (fun z : staticCircleLimit.domain => v (σ, z.val)) x -
            metricScalarAt (staticCircleLimit.limit σ) x * v (σ, x.val))) σ) ∧
      ∀ z ∈ Ioo (1 / 4 : ℝ) (3 / 4) ×ˢ (staticCircleLimit.domain : Set staticCircleLimit.Q),
        v z = 1 := by
  have : NeZero (Module.finrank ℝ ℝ) := ⟨by simp⟩
  have hfin : IsFiniteMeasure (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ))
      AddCircle.flatMetric) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  obtain ⟨φ, v, hφ, hvs, hvl, -, -, hvpde, -⟩ :=
    staticCircleLimit.exists_density_smooth_limit_of_subset
      (D := RealTimeInterval.closed (-1) 1 (by norm_num))
      (fun _ => isSolutionOn_staticCircle (show (-1 : ℝ) < 1 by norm_num))
      (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩) (fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩)
      (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
      (fun _ σ _ => if 1 / 4 < σ ∧ σ < 3 / 4 then (1 : ℝ) else 0)
      (M₀ := (riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) AddCircle.flatMetric
        univ).toReal) ENNReal.toReal_nonneg
      (fun _ => contMDiffOn_const.congr fun z hz =>
        show (if 1 / 4 < z.1 ∧ z.1 < 3 / 4 then (1 : ℝ) else 0) = 1 from ite_eq_left hz.1)
      (fun _ σ hσ x => by
        have h0 : metricScalarAt (staticCircle σ) x = 0 :=
          metricScalarAt_eq_zero_of_finrank_le_one _ (by simp) x
        have h1 : laplacian (LeviCivita (staticCircle σ)) (staticCircle σ)
            (fun _ : AddCircle (1 : ℝ) => (1 : ℝ)) x = 0 :=
          laplacian_const _ _ _ _
        change HasDerivAt (fun σ' => if 1 / 4 < σ' ∧ σ' < 3 / 4 then (1 : ℝ) else 0)
          (-(laplacian (LeviCivita (staticCircle σ)) (staticCircle σ)
              (fun _ : AddCircle (1 : ℝ) => if 1 / 4 < σ ∧ σ < 3 / 4 then (1 : ℝ) else 0) x -
            metricScalarAt (staticCircle σ) x *
              (if 1 / 4 < σ ∧ σ < 3 / 4 then (1 : ℝ) else 0))) σ
        rw [ite_eq_left (show 1 / 4 < σ ∧ σ < 3 / 4 from hσ), h0, h1, zero_mul, sub_zero, neg_zero]
        refine (hasDerivAt_const σ (1 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hσ.1 hσ.2] with σ' h
        exact ite_eq_left h)
      (fun _ σ _ _ => by
        split_ifs <;> norm_num)
      (fun _ σ hσ => by
        refine (setLIntegral_le_lintegral _ _).trans ?_
        change ∫⁻ _, ENNReal.ofReal (if 1 / 4 < σ ∧ σ < 3 / 4 then (1 : ℝ) else 0)
          ∂riemannianVolumeMeasure 𝓘(ℝ, ℝ) (AddCircle (1 : ℝ)) AddCircle.flatMetric ≤ _
        rw [ite_eq_left (show 1 / 4 < σ ∧ σ < 3 / 4 from hσ), ENNReal.ofReal_one, lintegral_one,
          ENNReal.ofReal_toReal (measure_ne_top _ _)])
  exact ⟨φ, v, hφ, hvs, hvl, hvpde, fun z hz =>
    tendsto_nhds_unique (hvl.tendsto_at hz)
      (tendsto_const_nhds.congr fun _ => (ite_eq_left hz.1).symm)⟩

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

/-- **At `a = (s + t)/2`, `b = t` the time-localized density limit is
`exists_density_smooth_limit`**: with `ha := le_rfl`, `hb := le_rfl`, the conclusion of
`exists_density_smooth_limit_of_subset` is, verbatim, that of `exists_density_smooth_limit`,
from its hypotheses. -/
example [∀ i, SigmaCompactSpace (M i)] [NeZero (Module.finrank ℝ E)]
    (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    (u : ∀ i, ℝ → M i → ℝ) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hu : ∀ k, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u (L.sub k))) (Ioo ((s + t) / 2) t ×ˢ univ))
    (hPDE : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x,
      HasDerivAt (fun σ' => u (L.sub k) σ' x)
        (-(laplacian (LeviCivita (g (L.sub k) σ)) (g (L.sub k) σ) (u (L.sub k) σ) x -
          metricScalarAt (g (L.sub k) σ) x * u (L.sub k) σ x)) σ)
    (hu0 : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t, ∀ x, 0 ≤ u (L.sub k) σ x)
    (hmass : ∀ k, ∀ σ ∈ Ioo ((s + t) / 2) t,
      ∫⁻ x in Subtype.val '' (L.chart k '' (L.domain : Set L.Q)), ENNReal.ofReal (u (L.sub k) σ x)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M (L.sub k)) (g (L.sub k) σ) ≤ ENNReal.ofReal M₀) :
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
          (-(laplacian (LeviCivita (L.limit σ)) (L.limit σ) (fun z : L.domain => v (σ, z.val)) x -
            metricScalarAt (L.limit σ) x * v (σ, x.val))) σ) ∧
      ∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), 0 ≤ v z :=
  L.exists_density_smooth_limit_of_subset hS hslab hreg le_rfl (by linarith) le_rfl u hM₀ hu
    hPDE hu0 hmass

/-- **P-TL's coefficient lemma from the translation lemma**: the statement of
`LocalFlowLimit.parabolicCoefficientConvergence_forward_of_le` (`LocalFlowLimitParabolicSlab`)
follows from the full-horizon `parabolicCoefficientConvergence_forward` translated by
`(t - s)/2 - T' ≥ 0` (`ParabolicCoefficientConvergence.comp_const_add`). -/
example [∀ i, SigmaCompactSpace (M i)] (L : LocalFlowLimit g y hst r R)
    {D : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) D))
    (hslab : Icc ((s + t) / 2) t ⊆ D.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ D.regular)
    {T' : ℝ} (hT' : T' ≤ (t - s) / 2) :
    ParabolicCoefficientConvergence L.domain T'
      (fun n τ => L.pullback n (t - (T' - τ)))
      (fun τ => L.limit (t - (T' - τ))) (fun _ _ _ => 0) (fun _ _ => 0) := by
  have h := (L.parabolicCoefficientConvergence_forward hS hslab hreg).comp_const_add
    (c := (t - s) / 2 - T') (T' := T') (by linarith) (by linarith)
  have e : ∀ τ : ℝ, (t - s) / 2 - ((t - s) / 2 - T' + τ) = T' - τ := fun τ => by ring
  simpa only [e] using h

end RicciFlow.Geometry.LocalFlowLimitAdapter.ParabolicDensitySlabExamples

end
