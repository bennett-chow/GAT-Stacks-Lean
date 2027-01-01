/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.CorrespondenceCauchyLimitSeparable
import RicciFlow.Bamler.MetricFlow.CorrespondenceAdjoinAmbient
import RicciFlow.Bamler.MetricFlow.CorrespondenceCountableModel
/-! # Actual Cauchy limit in the original complete correspondence -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow.Correspondence
universe u v w
variable {ι : Type w} {I : ι → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
/-- Construct an actual conull full-support Cauchy limit retaining J, with
isometries into the SAME ORIGINAL complete ambient slices and convergence in
the actual adjoined correspondence. The original ambient need NOT be separable
and may live in a different universe. The limit flow stays in the SOURCE
universe. An exact countable model is constructed and returned through its
actual ambient embedding. This is the flow-level engine of journal Lemma5.19. -/
theorem exists_conull_limit_within_of_cauchy
    {I : ℕ → Set ℝ} {F : ∀ n, MetricFlow.{u} (I n)} {A J : Set ℝ}
    (C : Correspondence.{u, v} F A) (μ : ∀ n, (F n).ConjugateHeatFlow)
    [∀ t : A, CompleteSpace (C.Space t)]
    (hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      C.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε) :
    ∃ (L : Set ℝ) (hLA : L ⊆ A), J ⊆ L ∧ volume (A \ L) = 0 ∧
      ∃ (G : MetricFlow.{u} L) (ν : G.ConjugateHeatFlow)
      (e : ∀ t, G.Slice t → C.Space ⟨t, hLA t.property⟩) (he : ∀ t, Isometry (e t)),
      (∀ t, (ν.probability t : Measure (G.Slice t)).support = univ) ∧
      Tendsto (fun n => (C.adjoinFlow hLA G e he).fDistanceWithin (some n) none (μ n) ν J)
        atTop (𝓝 0) := by
  obtain ⟨D, htimes, hcomplete, hsep, ⟨a⟩⟩ := C.exists_countable_model
  let := hcomplete
  let := hsep
  have hcD : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N,
      D.fDistanceWithin i j (μ i) (μ j) J ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [← a.fDistanceWithin_eq (fun k => by rw [htimes k])]
    exact hN i hi j hj
  obtain ⟨L, hLA, hJL, hnull, G, ν, e, he, hfull, hlim⟩ :=
    D.exists_conull_limit_within_of_cauchy_separable μ hcD
  let f (t : L) (x : G.Slice t) := a.map ⟨t, hLA t.property⟩ (e t x)
  have hf (t : L) : Isometry (f t) := (a.isometry_map _).comp (he t)
  refine ⟨L, hLA, hJL, hnull, G, ν, f, hf, hfull, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun _ => (a.adjoinFlow hLA G e he).fDistanceWithin_le)
end Bamler.MetricFlow.Correspondence
