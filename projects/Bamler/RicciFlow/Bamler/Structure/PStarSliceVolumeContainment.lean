/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodConvergence
import RicciFlow.Bamler.MetricFlow.ConvergenceChartSubseq
import RicciFlow.Bamler.MetricFlow.PointConvergenceSubsequence
import Mathlib.Topology.Sequences

/-! # Compact chart pieces in enlarged P-star neighborhoods

Compactness of chart coordinates upgrades actual pointwise P-star convergence
to eventual containment of the whole chart piece. The fixed slice need not
belong to the retained timewise convergence set. This is a local ingredient
for the limit slice-volume upper bound in Bamler III `Lem_tdrrm_h`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal
universe u v
namespace Bamler.MetricFlow.SmoothConvergence
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}

private theorem within_empty {T : ∀ o, (P o).times} {x : ∀ o, (P o).flow.Slice (T o)}
    (h : C.PointConvergesWithin T x J) : C.PointConvergesWithin T x ∅ := by
  refine ⟨h.1, fun a b hab => ?_⟩
  obtain ⟨_, _, E, hE, hgood, hvol, hW⟩ := h.2 a b hab
  exact ⟨by simp, .of_forall (fun _ => by simp), E, hE,
    hgood.mono (fun _ hn => ⟨by simp, hn.2⟩), hvol, hW⟩

/-- A compact limit-chart slice piece in a smaller actual P-star rectangle has
its entire stage image in the enlarged actual rectangle eventually. -/
theorem ConvergenceChart.eventually_sliceImage_subset_parabolicNeighborhood_of_isCompact
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hTimes : (P none).times.OrdConnected) (K : ConvergenceChart P C J)
    (x : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    {t : ℝ} (ht : t ∈ K.lim.times) {Q : Set K.lim.Carrier} (hQ : IsCompact Q)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hsourceBase : ∀ᶠ k in atTop,
      ((x (some k)).time : ℝ) - m₁ ∈ (P (some k)).times)
    (hmem : (fun q => K.lim.toSpaceTime (q, ⟨t, ht⟩)) '' Q ⊆
      (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀) :
    ∀ᶠ k in atTop, ∃ (hk : t ∈ (K.chart k).times)
      (hb : ((x (some k)).time : ℝ) - m₁ ∈ (P (some k)).times),
      (fun q => (K.chart k).toSpaceTime (K.toCarrier k q, ⟨t, hk⟩)) '' Q ⊆
        (P (some k)).flow.parabolicNeighborhood (x (some k)) A₁ m₁ p₁ hb := by
  classical
  by_contra h
  have hbad := not_eventually.mp h
  have hfail : ∃ᶠ k in atTop, ∃ (hk : t ∈ (K.chart k).times)
      (hb : ((x (some k)).time : ℝ) - m₁ ∈ (P (some k)).times),
      ∃ q ∈ Q, (K.chart k).toSpaceTime (K.toCarrier k q, ⟨t, hk⟩) ∉
        (P (some k)).flow.parabolicNeighborhood (x (some k)) A₁ m₁ p₁ hb := by
    apply (hbad.and_eventually (K.eventually_embedding.and hsourceBase)).mono
    intro k hh
    have hk := hh.2.1.1 ht
    have hb := hh.2.2
    have hn := fun hs => hh.1 ⟨hk, hb, hs⟩
    obtain ⟨y, ⟨q, hq, rfl⟩, hy⟩ := Set.not_subset.mp hn
    exact ⟨hk, hb, q, hq, hy⟩
  obtain ⟨κ, hκ, hκbad⟩ := extraction_of_frequently_atTop hfail
  choose hk hb q hq hnot using hκbad
  let : SecondCountableTopology K.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  obtain ⟨qInf, hqInf, μ, hμ, hqconv⟩ := hQ.tendsto_subseq hq
  let ν := κ ∘ μ
  have hν : StrictMono ν := hκ.comp hμ
  let xs : ∀ k, (P (some (ν k))).flow.SpaceTime := fun k =>
    (K.chart (ν k)).toSpaceTime (K.toCarrier (ν k) (q (μ k)), ⟨t, hk (μ k)⟩)
  let yInf := K.lim.toSpaceTime (qInf, ⟨t, ht⟩)
  have hy := (K.converges_iff ν hν qInf ⟨t, ht⟩ xs).2
    ⟨fun k => (q (μ k), t), Eventually.of_forall (fun k => ⟨hk (μ k), ht, rfl⟩),
      hqconv.prodMk_nhds tendsto_const_nhds⟩
  have hev := RicciFlow.Bamler.Structure.eventually_mem_parabolicNeighborhood_of_pointConverges
    (hconv.comp_strictMono hν) hTimes (fun o => x (o.map ν)) (extend yInf xs)
    (hx.comp_strictMono hν) (within_empty hy) hA hm hp hbase₀ hbase₁
    (hν.tendsto_atTop.eventually hsourceBase) (hmem ⟨qInf, hqInf, rfl⟩)
  obtain ⟨k, _, hkmem⟩ := hev.exists
  exact hnot (μ k) hkmem

end Bamler.MetricFlow.SmoothConvergence
