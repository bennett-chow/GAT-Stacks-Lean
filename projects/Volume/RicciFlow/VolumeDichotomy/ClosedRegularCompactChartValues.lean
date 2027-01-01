/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal
import RicciFlow.VolumeDichotomy.ClosedRegularCompactInverseOverlap

/-! # Compatible observations on compact pieces of the comparison charts

Inverse chart functions agree in the limit wherever their physical points
agree. This assertion also applies to compact sets that intersect only
along their boundaries, or whose intersection is empty. It controls the
overlap terms used to extend the chart weights by zero in Bamler II, §9.
-/

noncomputable section
open Set Filter Function TopologicalSpace
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open scoped Topology NNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Uniform agreement at every collision of the actual row images of two
compact chart pieces. It suffices that the limiting observations agree at
coincident limit points. The time need only belong to both chart interiors. -/
theorem closedRegularSlice_eventually_close_at_common_chart_points
    {H : ℝ≥0} (setting : Setting P C J H) (B D : ConvergenceChart P C J)
    {t : ℝ} (ht : t ∈ interior B.lim.times) (hs : t ∈ interior D.lim.times)
    {S : Set B.lim.Carrier} {T : Set D.lim.Carrier} (hS : IsCompact S) (hT : IsCompact T)
    {Z : Type*} [PseudoMetricSpace Z] (f : B.lim.Carrier → Z) (g : D.lim.Carrier → Z)
    (hf : ContinuousOn f S) (hg : ContinuousOn g T)
    (agree : ∀ p ∈ S, ∀ q ∈ T, B.lim.toSpaceTime (p, ⟨t, interior_subset ht⟩) =
      D.lim.toSpaceTime (q, ⟨t, interior_subset hs⟩) → f p = g q) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (ha : t ∈ (B.chart k).times) (hb : t ∈ (D.chart k).times),
      ∀ p ∈ S, ∀ q ∈ T, (B.chart k).toSpaceTime (B.toCarrier k p, ⟨t, ha⟩) =
        (D.chart k).toSpaceTime (D.toCarrier k q, ⟨t, hb⟩) → dist (f p) (g q) < ε := by
  classical
  by_contra failure
  have bad := not_eventually.mp failure
  simp only [not_forall, not_lt, exists_prop] at bad
  obtain ⟨κ, hκ, collisions⟩ := extraction_of_frequently_atTop bad
  choose ha hb p hp q hq row far using collisions
  let : SecondCountableTopology B.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin B.lim.dim)) _
  let : SecondCountableTopology D.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin D.lim.dim)) _
  obtain ⟨⟨z, w⟩, ⟨hz, hw⟩, θ, hθ, close⟩ :=
    (hS.prod hT).tendsto_subseq (fun i => show (p i, q i) ∈ S ×ˢ T from ⟨hp i, hq i⟩)
  let ν := κ ∘ θ
  have mono : StrictMono ν := hκ.comp hθ
  let xs (i : ℕ) := (B.chart (ν i)).toSpaceTime (B.toCarrier (ν i) (p (θ i)), ⟨t, ha (θ i)⟩)
  have pc := (continuous_fst.tendsto (z, w)).comp close
  have qc := (continuous_snd.tendsto (z, w)).comp close
  have pconv := (B.converges_iff ν mono z ⟨t, interior_subset ht⟩ xs).mpr
    ⟨fun i => (p (θ i), t), .of_forall fun i => ⟨ha (θ i), interior_subset ht, rfl⟩,
      pc.prodMk_nhds tendsto_const_nhds⟩
  have qconv := (D.converges_iff ν mono w ⟨t, interior_subset hs⟩ xs).mpr
    ⟨fun i => (q (θ i), t), .of_forall fun i => ⟨hb (θ i), interior_subset hs, (row (θ i)).symm⟩,
      qc.prodMk_nhds tendsto_const_nhds⟩
  have same := ConvergenceChart.eq_of_pointConvergesWithin (setting.comp_strictMono mono)
    (B.comp mono) (D.comp mono) (p := z) (q := w) (xs := xs)
    (t := ⟨t, interior_subset ht⟩) (t' := ⟨t, interior_subset hs⟩) ht hs pconv qconv
  have fc := (hf z hz).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨pc, Eventually.of_forall fun i => hp (θ i)⟩)
  have gc := (hg w hw).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨qc, Eventually.of_forall fun i => hq (θ i)⟩)
  have lim := le_of_tendsto_of_tendsto tendsto_const_nhds (fc.dist gc)
    (Eventually.of_forall fun i => far (θ i))
  exact hε.not_ge (by simpa only [agree z hz w hw same, dist_self] using lim)

end RicciFlow.VolumeDichotomy
