/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueJointSmooth

/-! # The time vector of the local maps of an atlas member

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31, journal
9.21), proof l.6018–6186: `ψ_k^* ∂_t → ∂_t`.

`limitRowGlueLocalTimeVector` proves `LimitRowGlueLocalTimeVectorStatement E`. Past the
embedding threshold of `K` (`ConvergenceChart.eventually_embedding`), the space-time read of
`ψ^K_k` is, near every point of the chart region of `W_K`, a function of the space coordinate
alone (`lrglRead_eventuallyEq_static`). So its time derivative vanishes near every point of the
region, hence the mixed coefficient `lrstTimeCoord` vanishes on a neighbourhood of every point
of the region, and all its derivatives vanish there: the convergence to `0` is exact from the
threshold on, uniformly on the whole region.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`LimitRowGlueLocalTimeVectorStatement E`**: `(ψ^K_k)^* ∂_t → ∂_t` in every chart, since
the mixed coefficient vanishes near the chart region of `W_K` past the embedding threshold. -/
theorem limitRowGlueLocalTimeVector : LimitRowGlueLocalTimeVectorStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS τ _ K c c' hc' L _ hLU p ε hε
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 K.eventually_embedding
  refine ⟨k₀, fun k hk r _ x hx => ?_⟩
  obtain ⟨hσint, hz, hW⟩ := hLU hx
  obtain ⟨G, -, hEq⟩ :=
    lrglRead_eventuallyEq_static hlim hZ hlt hS K (hk₀ k hk) c hc' hσint hz hW
  have hpr : ContinuousAt (fun y : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) => (y.1, y.2.1)) x :=
    continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
  have h2 := hpr.tendsto.eventually hEq.eventually_nhds
  have hzero : (fun y => lrstTimeCoord (Z (φ (τ k + M))).S.base.metric (Z (φ (τ k + M))).T
      (lrglMap K k) (Z (φ (τ k + M))).p c c' y - 0) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h2] with y hy
    have hd : (fun σ => lrstRead (lrglMap K k) (Z (φ (τ k + M))).p c c' (σ, y.2.1)) =ᶠ[𝓝 y.1]
        fun _ => G y.2.1 :=
      ((Continuous.prodMk_left y.2.1).continuousAt (x := y.1)).tendsto.eventually hy
    simp only [lrstTimeCoord, sub_zero, hd.mfderiv_eq, mfderiv_const]
    simp
  change mapDerivNorm r _ _ x ≤ ε
  simp only [mapDerivNorm]
  rw [(hzero.iteratedFDeriv ℝ r).eq_of_nhds, iteratedFDeriv_fun_zero]
  simpa using hε.le

end RicciFlow.Bamler.Structure
