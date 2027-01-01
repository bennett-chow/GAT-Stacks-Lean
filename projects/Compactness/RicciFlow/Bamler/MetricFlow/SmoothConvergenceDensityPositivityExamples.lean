/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceDensityPositivity
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationShrink

/-!
# Examples for the positivity of the limit density

A consumer of `Lemma923Map.Realization.exists_density_limit_pos_nhds` (module
`SmoothConvergenceDensityPositivity`).

- `exists_shrink_pos_density_limit`: the input of Air's CP-M on a shrunk realization. Under
  IC-45's hypotheses with the total-mass bound (a conjugate heat kernel has total mass `1`) and
  the stage identity `hemb`, `hν`, there are IC-45's limit `v` along `φ` and a shrunk realization
  `D'` (`Realization.shrink`: same subsequence, window `[lo', hi'] ∋ t(x_∞)`,
  neighbourhood `M'' ⊆ M'`) with `v(w - t(x_∞), q) > 0` for all `w ∈ [lo', hi']` and
  `q ∈ closure M''`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open RicciFlow.Analysis.Heat.SmoothKernel (borelOf)
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.DensityPositivityExamples

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

attribute [local instance] borelOf
attribute [-instance] Subtype.instMeasurableSpace

/-- **CP-M's input on a shrunk realization** (a consumer of
`Realization.exists_density_limit_pos_nhds`). Under IC-45's hypotheses with a bound `M₀` on the
total slice masses, and the stage identity `hemb`, `hν` of the chart densities, there are a
strictly increasing `φ`, IC-45's limit `v` of the pulled-back densities along `φ`, and a shrunk
realization `D'` (`Realization.shrink`) with the subsequence of `D`, a neighbourhood
`M'' ⊆ M'` and a window `[lo', hi']` about `t(x_∞)`, such that `v(w - t(x_∞), q) > 0` for every
`w ∈ [lo', hi']` and every `q` in the closure of `M''`. The window is
`[max lo (t(x_∞) + a), min hi (t(x_∞) + b)]` and `M'' = O ∩ M'` for the headline's `a`, `b`,
`O`. -/
theorem exists_shrink_pos_density_limit [∀ i, SigmaCompactSpace (M i)]
    [NeZero (Module.finrank ℝ E)] (D : Realization P C J H L τ xInf xs)
    {Dt : RealTimeInterval} (hS : ∀ k, IsSolutionOn (toSolutionOn (g (L.sub k)) Dt))
    (hslab : Icc ((s + t) / 2) t ⊆ Dt.carrier) (hreg : Ioo ((s + t) / 2) t ⊆ Dt.regular)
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
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (M (L.sub k)) (g (L.sub k) σ) ≤ ENNReal.ofReal M₀)
    (hemb : ∀ k w (hw : w ∈ Ioo D.lo D.hi), MeasurableEmbedding (D.slice k hw))
    (hν : ∀ k w (hw : w ∈ Ioo D.lo D.hi),
      ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hw⟩ :
          Measure _).comap (D.slice k hw) =
        (riemannianVolumeMeasure 𝓘(ℝ, E) L.domain (L.pullback k (w - τ (L.sub k)))).withDensity
          fun q => ENNReal.ofReal (L.pullbackFun u k (w - τ (L.sub k), q.val))) :
    ∃ (φ : ℕ → ℕ) (v : ℝ × L.Q → ℝ), StrictMono φ ∧
      (∀ K, K ⊆ Ioo ((s + t) / 2) t ×ˢ (L.domain : Set L.Q) → IsCompact K →
        TendstoUniformlyOn (fun n => L.pullbackFun u (φ n)) v atTop K) ∧
      ∃ D' : Realization P C J H L τ xInf xs, D'.idx = D.idx ∧ D'.space ⊆ D.space ∧
        ∀ w ∈ Icc D'.lo D'.hi, ∀ q ∈ closure D'.space, 0 < v (w - (xInf.time : ℝ), q.val) := by
  obtain ⟨φ, v, hφ, -, hvu, -, a, b, ha, hb, -, O, hO, hcO, -, hpos⟩ :=
    D.exists_density_limit_pos_nhds hS hslab hreg u hM₀ hu hPDE hu0
      (fun k σ hσ => (setLIntegral_le_lintegral _ _).trans (hmass k σ hσ)) hemb hν
  have hlo := D.time_mem.1
  have hhi := D.time_mem.2
  refine ⟨φ, v, hφ, hvu, D.shrink (max D.lo ((xInf.time : ℝ) + a))
    (min D.hi ((xInf.time : ℝ) + b)) (le_max_left _ _) (min_le_left _ _)
    ⟨max_lt hlo (by linarith), lt_min hhi (by linarith)⟩ (O ∩ D.space)
    (hO.inter D.isOpen_space) inter_subset_right ⟨hcO, D.center_mem_space⟩, rfl,
    inter_subset_right, fun w hw q hq => ?_⟩
  have hw' : max D.lo ((xInf.time : ℝ) + a) ≤ w ∧ w ≤ min D.hi ((xInf.time : ℝ) + b) := hw
  have hq' : q ∈ closure (O ∩ D.space) := hq
  refine hpos (w - (xInf.time : ℝ)) ⟨?_, ?_⟩ q (closure_mono inter_subset_left hq')
  · linarith [hw'.1, le_max_right D.lo ((xInf.time : ℝ) + a)]
  · linarith [hw'.2, min_le_right D.hi ((xInf.time : ℝ) + b)]

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.DensityPositivityExamples
