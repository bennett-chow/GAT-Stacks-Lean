/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicLimitIdentificationLocal

/-! # Disjoint compact convergence-chart slice images

Disjoint compact pieces of two actual limit charts have disjoint stage images
eventually. A collision subsequence would have converging carrier coordinates
in both charts and hence two regular within-limits of the same stage points.
Regular-limit uniqueness identifies those points, contradicting disjointness.
No timewise-convergence condition at the chosen slice is imposed. This is a
volume-transfer dependency for Bamler III `Lem_tdrrm_h`, not its conclusion.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped NNReal

namespace Bamler.MetricFlow.SmoothConvergence
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A J : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A}

/-- Disjoint compact limit slice images remain disjoint in the actual stage
charts eventually, with their common slice time admitted in both charts. -/
theorem ConvergenceChart.eventually_disjoint_sliceImages_of_isCompact
    {H : ℝ≥0} (hS : Setting P C J H) (Kα Kβ : ConvergenceChart P C J)
    {t : ℝ} (htα : t ∈ interior Kα.lim.times) (htβ : t ∈ interior Kβ.lim.times)
    {Qα : Set Kα.lim.Carrier} {Qβ : Set Kβ.lim.Carrier}
    (hQα : IsCompact Qα) (hQβ : IsCompact Qβ)
    (hdisj : Disjoint
      ((fun p => Kα.lim.toSpaceTime (p, ⟨t, interior_subset htα⟩)) '' Qα)
      ((fun q => Kβ.lim.toSpaceTime (q, ⟨t, interior_subset htβ⟩)) '' Qβ)) :
    ∀ᶠ k in atTop, ∃ (ha : t ∈ (Kα.chart k).times) (hb : t ∈ (Kβ.chart k).times),
      Disjoint
        ((fun p => (Kα.chart k).toSpaceTime (Kα.toCarrier k p, ⟨t, ha⟩)) '' Qα)
        ((fun q => (Kβ.chart k).toSpaceTime (Kβ.toCarrier k q, ⟨t, hb⟩)) '' Qβ) := by
  classical
  by_contra h
  have hbad := not_eventually.mp h
  have hcoll : ∃ᶠ k in atTop,
      ∃ (ha : t ∈ (Kα.chart k).times) (hb : t ∈ (Kβ.chart k).times),
        ∃ p ∈ Qα, ∃ q ∈ Qβ,
          (Kα.chart k).toSpaceTime (Kα.toCarrier k p, ⟨t, ha⟩) =
            (Kβ.chart k).toSpaceTime (Kβ.toCarrier k q, ⟨t, hb⟩) := by
    apply (hbad.and_eventually (Kα.eventually_embedding.and Kβ.eventually_embedding)).mono
    intro k hk
    have ha := hk.2.1.1 (interior_subset htα)
    have hb := hk.2.2.1 (interior_subset htβ)
    have hd := fun hd => hk.1 ⟨ha, hb, hd⟩
    obtain ⟨z, ⟨p, hp, hpz⟩, ⟨q, hq, hqz⟩⟩ := Set.not_disjoint_iff.mp hd
    exact ⟨ha, hb, p, hp, q, hq, hpz.trans hqz.symm⟩
  obtain ⟨κ, hκ, hκcoll⟩ := extraction_of_frequently_atTop hcoll
  choose ha hb p hp q hq heq using hκcoll
  let : SecondCountableTopology Kα.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin Kα.lim.dim)) Kα.lim.Carrier
  let : SecondCountableTopology Kβ.lim.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin Kβ.lim.dim)) Kβ.lim.Carrier
  obtain ⟨⟨pInf, qInf⟩, ⟨hpInf, hqInf⟩, μ, hμ, hconv⟩ :=
    (hQα.prod hQβ).tendsto_subseq (fun k => show (p k, q k) ∈ Qα ×ˢ Qβ from ⟨hp k, hq k⟩)
  let ν := κ ∘ μ
  have hν : StrictMono ν := hκ.comp hμ
  let xs : ∀ k, (P (some (ν k))).flow.SpaceTime := fun k =>
    (Kα.chart (ν k)).toSpaceTime (Kα.toCarrier (ν k) (p (μ k)), ⟨t, ha (μ k)⟩)
  have hα := (Kα.converges_iff ν hν pInf ⟨t, interior_subset htα⟩ xs).2
    ⟨fun k => (p (μ k), t), Eventually.of_forall (fun k =>
      ⟨ha (μ k), interior_subset htα, rfl⟩),
      ((continuous_fst.tendsto (pInf, qInf)).comp hconv).prodMk_nhds tendsto_const_nhds⟩
  have hβ := (Kβ.converges_iff ν hν qInf ⟨t, interior_subset htβ⟩ xs).2
    ⟨fun k => (q (μ k), t), Eventually.of_forall (fun k =>
      ⟨hb (μ k), interior_subset htβ, (heq (μ k)).symm⟩),
      ((continuous_snd.tendsto (pInf, qInf)).comp hconv).prodMk_nhds tendsto_const_nhds⟩
  have hlim := ConvergenceChart.eq_of_pointConvergesWithin (hS.comp_strictMono hν)
    (Kα.comp hν) (Kβ.comp hν) (p := pInf) (q := qInf)
    (t := ⟨t, interior_subset htα⟩) (t' := ⟨t, interior_subset htβ⟩) htα htβ hα hβ
  exact Set.disjoint_left.mp hdisj ⟨pInf, hpInf, rfl⟩ ⟨qInf, hqInf, hlim.symm⟩

end Bamler.MetricFlow.SmoothConvergence
