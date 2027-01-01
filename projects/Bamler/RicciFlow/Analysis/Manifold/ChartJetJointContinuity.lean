/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.ChartJetUniformConvergence

/-!
# Actual joint continuity from finite observations

A continuous finite observation family is continuous as a family of original
continuous functions in the supremum norm. Evaluation then gives joint
continuity in the original parameter and manifold point, including closed
parameter sets and their endpoints.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ContDiff Manifold
namespace ChartedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M]

/-- A continuous family of actual finite observations is jointly continuous
in its original parameter and original manifold point. -/
theorem continuous_uncurry_of_finiteChartObservation {ι P : Type*} [Finite ι]
    [TopologicalSpace P] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (f : P → M → ℝ) (hf : ∀ p, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : Continuous (fun p => finiteChartJetObservation K m (f p) (hf p))) :
    Continuous (Function.uncurry f) := by
  let := Fintype.ofFinite ι
  let F : P → C(M, ℝ) := fun p => ⟨f p, (hf p).continuous⟩
  have hF : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro p
    change Tendsto F (𝓝 p) (𝓝 (F p))
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hu := tendstoUniformly_of_finiteChartJetFamily K hcover m univ f
      (fun q _ => hf q) (f p) (hf p) (𝓝 p) (Eventually.of_forall (fun _ => mem_univ _))
      (by
        have he : finiteChartJetFamily K m univ f (fun q _ => hf q) =
            fun q => finiteChartJetObservation K m (f q) (hf q) := by
          funext q
          exact finiteChartJetFamily_eq K m univ f _ (mem_univ _) (hf q)
        rw [he]
        exact hc.continuousAt)
    filter_upwards [(Metric.tendstoUniformly_iff.mp hu) (ε / 2) (by positivity)] with q hq
    have hh : dist (F q) (F p) ≤ ε / 2 := by
      apply (ContinuousMap.dist_le (by positivity)).mpr
      intro x
      exact (by simpa only [F, ContinuousMap.coe_mk, dist_comm] using (hq x).le)
    exact hh.trans_lt (by linarith)
  exact continuous_eval.comp ((hF.comp continuous_fst).prodMk continuous_snd)

/-- Continuity of actual finite observations on a closed or arbitrary
parameter set gives actual joint continuity on that same set times M. -/
theorem continuousOn_uncurry_of_finiteChartJetFamily {ι P : Type*} [Finite ι]
    [TopologicalSpace P] (K : ι → CompactPreferredChartCore I M)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (K i).center).symm '' (K i).carrier)
    (m : ℕ) (T : Set P) (f : P → M → ℝ)
    (hf : ∀ p ∈ T, ContMDiff I 𝓘(ℝ, ℝ) m (f p))
    (hc : ContinuousOn (finiteChartJetFamily K m T f hf) T) :
    ContinuousOn (Function.uncurry f) (T ×ˢ univ) := by
  have hobs : Continuous (fun p : T => finiteChartJetObservation K m (f p.val)
      (hf p.val p.property)) := by
    have h := hc.comp_continuous continuous_subtype_val (fun p : T => p.property)
    exact h.congr (fun p => finiteChartJetFamily_eq K m T f hf p.property (hf _ p.property))
  have hj := continuous_uncurry_of_finiteChartObservation K hcover m
    (fun p : T => f p.val) (fun p => hf p.val p.property) hobs
  rw [continuousOn_iff_continuous_domRestrict]
  exact hj.comp (((continuous_subtype_val.fst).subtype_mk
    (fun p : T ×ˢ (univ : Set M) => p.property.1)).prodMk continuous_subtype_val.snd)

end ChartedSpace
