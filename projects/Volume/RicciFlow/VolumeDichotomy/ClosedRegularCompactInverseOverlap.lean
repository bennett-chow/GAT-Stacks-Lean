/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # Uniform comparison of inverse chart coordinates on compact overlaps

This is the compact, fixed-time form of the first claim in the proof of
Bamler II, arXiv:2008.09298v2, `Thm_smooth_convergence`. The two charts
use the identical source point, and the observable may take values in
the Euclidean space used to average the inverse chart maps.
-/
noncomputable section
open Set Filter TopologicalSpace Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Topology
universe u v
namespace RicciFlow.VolumeDichotomy
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Over a compact set in one chart, represent every late source point
in the prescribed second chart. Compatible continuous observations at
these two inverse coordinates are uniformly close. -/
theorem closedRegularSlice_eventually_compact_inverse_overlap
    (B D : ConvergenceChart P C J) (t : ℝ) (hB : t ∈ B.lim.times) (hD : t ∈ D.lim.times)
    (S : Set B.lim.Carrier) (hS : IsCompact S) (V : Opens D.lim.Carrier)
    {Z : Type*} [PseudoMetricSpace Z] (f : B.lim.Carrier → Z) (g : D.lim.Carrier → Z)
    (hf : ContinuousOn f S) (hg : ContinuousOn g V)
    (overlap : ∀ p ∈ S, ∃ q ∈ V, B.lim.toSpaceTime (p, ⟨t, hB⟩) =
      D.lim.toSpaceTime (q, ⟨t, hD⟩) ∧ f p = g q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p ∈ S, ∃ (q : D.lim.Carrier) (hb : t ∈ (B.chart n).times)
      (hd : t ∈ (D.chart n).times), q ∈ V ∧
        (B.chart n).toSpaceTime (B.toCarrier n p, ⟨t, hb⟩) =
          (D.chart n).toSpaceTime (D.toCarrier n q, ⟨t, hd⟩) ∧ dist (f p) (g q) < ε := by
  classical
  by_contra h
  obtain ⟨k, hk, bad⟩ := extraction_of_frequently_atTop
    ((not_eventually.mp h).and_eventually B.eventually_embedding)
  have wrong (i : ℕ) := (bad i).1
  simp only [not_forall] at wrong
  choose p hp no using wrong
  let : SecondCountableTopology B.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin B.lim.dim)) _
  obtain ⟨a, ha, l, hl, pal⟩ := hS.tendsto_subseq hp
  obtain ⟨b, hb, eqpt, eqval⟩ := overlap a ha
  let ν := k ∘ l
  have mono : StrictMono ν := hk.comp hl
  have admitted (i : ℕ) : t ∈ (B.chart (ν i)).times := (bad (l i)).2.1 hB
  let xs (i : ℕ) := (B.chart (ν i)).toSpaceTime (B.toCarrier (ν i) (p (l i)), ⟨t, admitted i⟩)
  have conv := (B.converges_iff ν mono a ⟨t, hB⟩ xs).mpr
    ⟨fun i => (p (l i), t), Eventually.of_forall fun i => ⟨admitted i, hB, rfl⟩,
      pal.prodMk_nhds tendsto_const_nhds⟩
  rw [eqpt] at conv
  obtain ⟨q, matchRow, qb⟩ := (D.converges_iff ν mono b ⟨t, hD⟩ xs).mp conv
  have fp := (hf a ha).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨pal, Eventually.of_forall fun i => hp (l i)⟩)
  have gq := ((hg b hb).continuousAt (V.isOpen.mem_nhds hb)).tendsto.comp qb.fst_nhds
  have near := (fp.dist gq).eventually (gt_mem_nhds (by simpa [eqval] using hε :
    dist (f a) (g b) < ε))
  obtain ⟨i, ⟨ht, _, eq⟩, hV, he⟩ :=
    (matchRow.and ((qb.fst_nhds.eventually (V.isOpen.mem_nhds hb)).and near)).exists
  have ht' : (q i).2 = t := by
    simpa only [xs, RegularChart.toSpaceTime_time] using congrArg (fun z => (z.time : ℝ)) eq
  have hd : t ∈ (D.chart (ν i)).times := ht' ▸ ht
  apply no (l i)
  refine ⟨(q i).1, admitted i, hd, hV, eq.symm.trans ?_, he⟩
  exact congrArg (fun s : (D.chart (ν i)).times =>
    (D.chart (ν i)).toSpaceTime (D.toCarrier (ν i) (q i).1, s)) (Subtype.ext ht')

end RicciFlow.VolumeDichotomy
