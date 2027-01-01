/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicPullback

/-!
# Local parabolic compactness on a `LocalFlowLimit`

Lane L2 of the scout S-HKC (the project notes): smooth subsequential limits,
along a local Hamilton limit `L : LocalFlowLimit g y hst r R`, of conjugate heat densities and of
bounded heat flows of the approximating flows, pulled back by the charts. This is the step of
Bamler's Theorem 9.21(b),(e) and Lemma 9.23 (Claims 9.23.2, 9.23.5) where conjugate heat kernels
and bounded heat flows pulled back by `φ_k` subconverge smoothly; the convergence is on the whole
window `((s + t)/2, t) × domain` of the local limit.

The pulled-back functions are `L.pullbackFun u k : (σ, q) ↦ u_{sub k}(σ, chart_k q)` on
`ℝ × L.Q`; the limit flow is `L.limit` on `L.domain`.

## Main results

- `LocalFlowLimit.exists_density_smooth_limit`: smooth nonnegative solutions of the conjugate heat
  equation `-∂_σ u = Δ_{g(σ)} u - R_{g(σ)} u` with slice masses at most `M₀` on the chart images
  `chart_k(domain)` have pull-backs that subconverge, locally uniformly, uniformly on compacts and
  in `C^∞` on compacts in every smooth chart, to a smooth `v ≥ 0` on `((s + t)/2, t) × domain`
  solving the conjugate heat equation of `L.limit`.
- `LocalFlowLimit.exists_density_smooth_limit_of_total_mass`: the same under a bound on the total
  slice mass (a conjugate heat kernel has total mass `1`).
- `LocalFlowLimit.exists_heat_smooth_limit`: smooth solutions of the heat equation
  `∂_σ u = Δ_{g(σ)} u` with `|u| ≤ C` (no sign) have pull-backs that subconverge in the same sense
  to a smooth `v` with `|v| ≤ C` solving the heat equation of `L.limit`.

All three apply when the original flows `g (sub k)` are Ricci flows (`IsSolutionOn`) on a time
interval containing the convergence window `[(s + t)/2, t]` (as D1 of IC-42 requires).
-/

open Set Metric Filter Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff Topology NNReal ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

open Parabolic

universe u

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace E (M i)] [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)]
  [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t : ℝ}
  {hst : s < t} {r R : ℝ}

namespace LocalFlowLimit

/-- **Smooth limits of pulled-back conjugate heat densities on a local flow limit** (Bamler,
Theorem 9.21(b) and Claim 9.23.2, locally). Let `L` be a local flow limit whose original flows
are Ricci flows on a time interval `D` containing the convergence window `[(s + t)/2, t]`, and let
`u i ≥ 0` be smooth on `((s + t)/2, t) × M i`, solve the conjugate heat equation
`-∂_σ u = Δ_{g(σ)} u - R_{g(σ)} u` there, and have slice masses
`∫_{chart_k(domain)} u_{sub k}(σ, ·) dg_{sub k}(σ) ≤ M₀` on the chart images. Then there are a
strictly increasing `φ` and `v : ℝ × Q → ℝ`, smooth and nonnegative on
`S = ((s + t)/2, t) × domain`, such that the pull-backs
`(σ, q) ↦ u_{sub (φ n)}(σ, chart_{φ n} q)` converge to `v` locally uniformly on `S`, uniformly on
compacts of `S`, and in `C^∞` on compacts in every smooth chart of `ℝ × Q`; and `v` solves the
conjugate heat equation of the limit flow on `S`. -/
theorem exists_density_smooth_limit [∀ i, SigmaCompactSpace (M i)]
    [NeZero (Module.finrank ℝ E)] (L : LocalFlowLimit g y hst r R)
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
      ∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), 0 ≤ v z := by
  have : Nonempty L.domain := ⟨⟨L.center, L.center_mem⟩⟩
  have hS' : (timeReflection t ⁻¹' Ioo 0 ((t - s) / 2)) ×ˢ (L.domain : Set L.Q) =
      Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) := by
    rw [preimage_timeReflection_Ioo]
  have hf (n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (L.pullbackFun u n)
      ((timeReflection t ⁻¹' Ioo 0 ((t - s) / 2)) ×ˢ (L.domain : Set L.Q)) := by
    rw [hS']
    exact L.contMDiffOn_pullbackFun u hu n
  obtain ⟨φ, v, hφ, hvs, hvl, hvc, hvch, hvpde, hvpos⟩ :=
    exists_smooth_limit_of_parabolic_family L.domain (timeReflection t)
      (contDiff_timeReflection t) (contDiff_timeReflection_symm t) (by linarith : 0 < (t - s) / 2)
      (L.parabolicCoefficientConvergence_backward hS hslab hreg) (L.pullbackFun u) hf
      (L.hasDerivAt_pullbackFun_backward u hu hPDE)
      (fun p _ _ _ _ _ x₀ ha₀ ha₀a hab hbT hρ hρ1 hrρ hball =>
        L.exists_eventual_density_bound hS hslab hreg u hM₀ hu hPDE hu0 hmass p x₀ ha₀ ha₀a hab
          hbT hρ hρ1 hrρ hball)
  rw [hS'] at hvs hvl hvc hvch hvpos
  refine ⟨φ, v, hφ, hvs, hvl, hvc, hvch, fun σ hσ x => ?_,
    hvpos fun n z hz => hu0 n z.1 hz.1 _⟩
  have hτ : t - σ ∈ Ioo 0 ((t - s) / 2) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have h := (hvpde (t - σ) hτ x).comp σ ((hasDerivAt_id' σ).const_sub t)
  simp only [Function.comp_def, timeReflection_symm_apply, sub_sub_cancel] at h
  convert h using 1
  ring

/-- **Smooth limits of pulled-back conjugate heat densities of bounded total mass.** The form of
`exists_density_smooth_limit` for densities whose total slice masses are at most `M₀`, e.g.
conjugate heat kernels (total mass `1`). -/
theorem exists_density_smooth_limit_of_total_mass [∀ i, SigmaCompactSpace (M i)]
    [NeZero (Module.finrank ℝ E)] (L : LocalFlowLimit g y hst r R)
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
      ∫⁻ x, ENNReal.ofReal (u (L.sub k) σ x)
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
  L.exists_density_smooth_limit hS hslab hreg u hM₀ hu hPDE hu0 fun k σ hσ =>
    (setLIntegral_le_lintegral _ _).trans (hmass k σ hσ)

/-- **Smooth limits of pulled-back bounded heat flows on a local flow limit** (Bamler,
Theorem 9.21(e) and Claim 9.23.5, locally). Let `L` be a local flow limit whose original flows
are Ricci flows on a time interval `D` containing the convergence window `[(s + t)/2, t]`, and let
`u i` be smooth on `((s + t)/2, t) × M i`, solve the heat equation `∂_σ u = Δ_{g(σ)} u` there,
and satisfy `|u| ≤ C` (no sign condition). Then there are a strictly increasing `φ` and
`v : ℝ × Q → ℝ`, smooth on `S = ((s + t)/2, t) × domain` with `|v| ≤ C` there, such that the
pull-backs `(σ, q) ↦ u_{sub (φ n)}(σ, chart_{φ n} q)` converge to `v` locally uniformly on `S`,
uniformly on compacts of `S`, and in `C^∞` on compacts in every smooth chart of `ℝ × Q`; and `v`
solves the heat equation of the limit flow on `S`. -/
theorem exists_heat_smooth_limit [∀ i, SigmaCompactSpace (M i)]
    (L : LocalFlowLimit g y hst r R)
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
      ∀ z ∈ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q), |v z| ≤ C := by
  have : Nonempty L.domain := ⟨⟨L.center, L.center_mem⟩⟩
  have hS' : (forwardTime t ((t - s) / 2) ⁻¹' Ioo 0 ((t - s) / 2)) ×ˢ (L.domain : Set L.Q) =
      Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) := by
    rw [preimage_forwardTime_Ioo]
  have hf (n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (L.pullbackFun u n)
      ((forwardTime t ((t - s) / 2) ⁻¹' Ioo 0 ((t - s) / 2)) ×ˢ (L.domain : Set L.Q)) := by
    rw [hS']
    exact L.contMDiffOn_pullbackFun u hu n
  obtain ⟨φ, v, hφ, hvs, hvl, hvc, hvch, hvpde, -⟩ :=
    exists_smooth_limit_of_parabolic_family L.domain (forwardTime t ((t - s) / 2))
      (contDiff_forwardTime t _) (contDiff_forwardTime_symm t _)
      (by linarith : 0 < (t - s) / 2)
      (L.parabolicCoefficientConvergence_forward hS hslab hreg) (L.pullbackFun u) hf
      (fun n τ hτ x => (L.hasDerivAt_pullbackFun_forward u hu hPDE n τ hτ x).congr_deriv
        (by simp only [zero_mul, add_zero]))
      (fun p a₀ a b _ _ x₀ ha₀ ha₀a hab hbT _ _ _ _ =>
        ⟨C.toNNReal, Eventually.of_forall fun n τ hτ w _ => by
          simp only [timeSpacetimeChart_symm_apply, pullbackFun_apply, forwardTime_symm_apply]
          exact (hC n _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ _).trans
            (Real.le_coe_toNNReal C)⟩)
  rw [hS'] at hvs hvl hvc hvch
  refine ⟨φ, v, hφ, hvs, hvl, hvc, hvch, fun σ hσ x => ?_, fun z hz => ?_⟩
  · have hτ : (t - s) / 2 - (t - σ) ∈ Ioo 0 ((t - s) / 2) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have h := (hvpde _ hτ x).comp σ (((hasDerivAt_id' σ).const_sub t).const_sub ((t - s) / 2))
    simp only [Function.comp_def, forwardTime_symm_apply, sub_sub_cancel, zero_mul,
      add_zero] at h
    convert h using 1
    ring
  · exact le_of_tendsto' ((continuous_abs.tendsto _).comp (hvl.tendsto_at hz))
      fun n => hC (φ n) z.1 hz.1 _

end LocalFlowLimit

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
