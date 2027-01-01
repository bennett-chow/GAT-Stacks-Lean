/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalCurvatureRadiusSelection
/-! # An original curvature-radius limit on a countable family and singular points

Bamler III arXiv2009.03243v2, Claim `Cl_tdrrm_Q`, source4818–4833.
This proves the radius-convergence part of(a), zero on every strict-past singular
point(b), and positive-value smoothness(c), for a countable family of strict-past
points. It does not prove clause(g) or the subsequent continuous extension.
The limit is a single function on the original limit space; its unused values
outside the stated union are set to zero. Repetitions in the family are allowed.
Actual original representatives come from the completed Bamler II point theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.PDE.RicciFlow
open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlow.Correspondence
open _root_.Bamler.MetricFlow.SmoothConvergence _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
private local instance {n : ℕ} [NeZero n] : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))
  :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    MeasurableSpace (M k) := borel (M k)
private local instance {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] (k : ℕ) :
    BorelSpace (M k) := ⟨rfl⟩

open RicciFlow.Bamler.Structure

/-- One subsequence gives the actual radius limit on a countable family together
with every strict-past singular point, with singular value zero and positive
value implying actual smooth convergence along that same subsequence. -/
theorem exists_subsequence_curvatureRadius_limit_on_countable_union_singular
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow) (q : ℕ →
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime)
    (hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (hτ₀ : 0 < τ₀)
    (hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k))
    (ht : ∀ j, ((q j).time : ℝ) < T) :
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf)
        | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow
        | some k => F k
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        ∃ R : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime → ℝ≥0∞,
        let Cκ := reindexOriginalSources (MetricFlowPair.ofConjugateHeatFlowSupport νInf) F μ κ C
        let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
        let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
          | none => MetricFlowPair.ofConjugateHeatFlowSupport νInf
          | some k => sources (κ k)
        (∀ z, z ∈ Set.range q ∪ {z | (z.time : ℝ) < T ∧
            z ∉ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart} →
          (∃ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
            Cκ.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ ∧
            Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (R z))) ∧
          (∀ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
            Cκ.PointConvergesWithin
              (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ →
            Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (R z)))) ∧
        (∀ z, (z.time : ℝ) < T →
          z ∉ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart → R z = 0) ∧
        (∀ z, 0 < R z → ∃ C' : Correspondence.{u, v} (fun o => (Pκ o).flow) Iinf,
          HEq C' (Cκ.restrictSourceSupport (fun k => μ (κ k))) ∧
          ∃ (hI : ∀ o, (Pκ o).times.OrdConnected) (hIn : ∀ o, (Pκ o).times.Nontrivial)
            (hcompat : RegularPartsCompatible Pκ), IsSmoothAt C' ∅ hI hIn hcompat z) := by
  classical
  intro F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨d, hd, L, hdata⟩ :=
    exists_subsequence_curvatureRadius_tendsto_on_countable_of_original_compactConvergence
      FInf νInf q hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
      hanchor hincl pInf p hN ht C hdist
  let Cd := reindexOriginalSources Pinf F μ d C
  have hd_all (a b : ℝ) (hab : Icc a b ⊆ Iinf) :
      Tendsto (fun k => (Cd.restrictTime
        (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
        (some k) none (μ (d k)) Pinf.conjugate ∅) atTop (𝓝 0) := by
    exact ((hdist a b hab).comp hd.tendsto_atTop).congr'
      (Eventually.of_forall fun k =>
        (fDistanceWithin_reindexOriginalSources_restrictTime
          Pinf F μ C d k (μ (d k)) Pinf.conjugate ∅ (Icc a b)).symm)
  have hz (z : Pinf.flow.SpaceTime) (hzt : (z.time : ℝ) < T)
      (hzsing : z ∉ Pinf.flow.regularPart)
      (t : ∀ k, (D (d k)).carrier) (x : ∀ k, M (d k))
      (hx : Cd.PointConvergesWithin (fun o => match o with | none => z.time | some k => t k)
        (fun o => match o with | none => z.point | some k => x k) ∅) :
      Tendsto (fun k => curvatureRadius (S (d k)) (x k) (t k)) atTop (𝓝 0) := by
    exact curvatureRadius_tendsto_zero_of_original_pointConverges_not_mem_regularPart
      FInf νInf z hiInf hleftInf hHInf
      (fun k => S (d k)) (fun k => hi (d k)) (fun k => hreg (d k))
      (fun k => hleft (d k)) (fun k => hf (d k)) (fun k => hK (d k))
      hTInf (fun k => hT (d k)) hτ₀ hpoint (hd.tendsto_atTop.eventually hanchor)
      (fun a b hab => hd.tendsto_atTop.eventually (hincl a b hab))
      pInf (fun k => p (d k)) (hd.tendsto_atTop.eventually hN) t x hzt hzsing Cd hd_all hx
  let R : Pinf.flow.SpaceTime → ℝ≥0∞ := fun z =>
    if hq : z ∈ Set.range q then L hq.choose else 0
  have hR (z : Pinf.flow.SpaceTime) (hq : z ∈ Set.range q) : R z = L hq.choose := by
    simp only [R, dite_eq_left hq]
  have hzero (z : Pinf.flow.SpaceTime) (hzt : (z.time : ℝ) < T)
      (hsing : z ∉ Pinf.flow.regularPart) : R z = 0 := by
    by_cases hq : z ∈ Set.range q
    · rw [hR z hq]
      obtain ⟨t, x, hx, hr⟩ := (hdata hq.choose).1
      have hzt' : ((q hq.choose).time : ℝ) < T := by
        simpa only [hq.choose_spec] using hzt
      have hsing' : q hq.choose ∉ Pinf.flow.regularPart := by
        simpa only [hq.choose_spec] using hsing
      exact tendsto_nhds_unique hr (hz (q hq.choose) hzt' hsing' t x hx)
    · simp only [R, dite_eq_right hq]
  refine ⟨d, hd, R, ?_⟩
  dsimp only
  refine ⟨?_, hzero, ?_⟩
  · intro z hmem
    by_cases hq : z ∈ Set.range q
    · rw [hR z hq]
      have he : q hq.choose = z := hq.choose_spec
      generalize hj : hq.choose = j at he ⊢
      have hh := hdata j
      cases he
      exact ⟨hh.1, hh.2.1⟩
    · have hs : (z.time : ℝ) < T ∧ z ∉ Pinf.flow.regularPart := hmem.resolve_left hq
      rw [hzero z hs.1 hs.2]
      have hHall : ∀ k, (F k).IsHConcentrated (bamlerHn n) := by
        intro k
        simpa only [finrank_euclideanSpace_fin] using
          isHConcentrated_metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
      obtain ⟨t, x, hx, _⟩ := exists_original_pointConvergesWithin_of_compactConvergence Pinf
        (fun k => F (d k)) (fun k => μ (d k)) hiInf
        (fun k => ⟨T, (hT (d k)).1⟩) hHInf (fun k => hHall (d k)) Cd
        (fun a b hab => hd.tendsto_atTop.eventually (hincl a b hab)) hd_all z
      exact ⟨⟨t, x, hx, hz z hs.1 hs.2 t x hx⟩, hz z hs.1 hs.2⟩
  · intro z hpos
    have hq : z ∈ Set.range q := by
      by_contra hh
      have he : R z = 0 := by simp only [R, dite_eq_right hh]
      rw [he] at hpos
      exact (lt_irrefl _) hpos
    have hh := (hdata hq.choose).2.2 (by rwa [hR z hq] at hpos)
    have he : q hq.choose = z := hq.choose_spec
    generalize hj : hq.choose = j at he hh
    cases he
    exact hh

end RicciFlow.Bamler.Structure
