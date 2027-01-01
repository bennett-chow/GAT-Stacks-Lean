/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.OriginalSourceReindex
import RicciFlow.Bamler.Structure.OriginalCurvatureRadiusLimits
import RicciFlow.Order.StrictMonoDiagonal

/-! # Original curvature-radius selection at one or countably many points

Bamler III arXiv2009.03243v2, `Cl_rrm_conv_pt_b` and the countable-selection
step toward `Cl_tdrrm_Q`. Original point approximation uses completed II.
Positive limits give actual canonical smooth convergence; the negative branch
controls every further subsequence. The diagonal argument removes shifted
tails using the exact natural-number-shift convergence theorem.

These results retain compact connected positive-dimensional original sources,
the canonical conjugate-support target, fixed-age Nash anchor and strict-past
points. They do not yet extend the radius to all points, prove continuity or
close the corrected parabolic-neighborhood clause or full Section15.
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

private theorem positiveOriginalLimitDeterminesAll
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow) (xInf :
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
    (t : ∀ k, (D k).carrier) (x : ∀ k, M k)
    (ht : (xInf.time : ℝ) < T)
    (L : ℝ≥0∞) (hL : 0 < L)
    (hradius : Tendsto (fun k => curvatureRadius (S k) (x k) (t k)) atTop (𝓝 L)) :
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
    let y : ∀ o, (full o).SpaceTime :=
      fun o => match o with | none => xInf | some k => ⟨t k, x k⟩
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ →
      ∀ (ty : ∀ k, (D k).carrier) (z : ∀ k, M k),
      C.PointConvergesWithin (fun o => match o with | none => xInf.time | some k => ty k)
        (fun o => match o with | none => xInf.point | some k => z k) ∅ →
      Tendsto (fun k => curvatureRadius (S k) (z k) (ty k)) atTop (𝓝 L) := by
  intro F μ sources domains P full y C hdist hy ty z hz
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  have hpos : 0 < liminf (fun k => curvatureRadius (S k) (x k) (t k)) atTop :=
    hradius.liminf_eq.symm ▸ hL
  obtain ⟨C', heC, hI, hIn, hcompat, hSmooth⟩ :=
    isSmoothAt_of_original_compactConvergence_curvatureRadius_liminf_pos
    Pinf xInf hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
    hanchor hincl pInf p hN t x ht hpos C hdist hy
  have hh := curvatureRadius_liminf_limsup_eq_of_original_pointConverges S hreg hi hleft hf hK
    hT p Pinf hTInf subset_rfl hiInf hleftInf hHInf hpoint C hincl hdist C' heC
    hI hIn hcompat xInf hSmooth ht t ty x z hy hz
  exact tendsto_of_liminf_eq_limsup (hh.1.symm.trans hradius.liminf_eq)
    (hh.2.symm.trans hradius.limsup_eq)
/-- Choose one extended radius limit at a strict-past point. It is shared by
every converging original point sequence on every further subsequence; a
representative is constructed, and a positive limit produces actual smoothness. -/
theorem exists_subsequence_curvatureRadius_tendsto_of_original_compactConvergence
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow) (xInf :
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
    (ht : (xInf.time : ℝ) < T) :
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
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ L : ℝ≥0∞,
        let Cκ := reindexOriginalSources (MetricFlowPair.ofConjugateHeatFlowSupport νInf) F μ κ C
        let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
        let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
          | none => MetricFlowPair.ofConjugateHeatFlowSupport νInf
          | some k => sources (κ k)
        (∃ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
          Cκ.PointConvergesWithin (fun o => match o with | none => xInf.time | some k => t k)
            (fun o => match o with | none => xInf.point | some k => x k) ∅ ∧
          Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 L)) ∧
        (∀ (σ : ℕ → ℕ), StrictMono σ →
          ∀ (t : ∀ k, (D (κ (σ k))).carrier) (x : ∀ k, M (κ (σ k))),
          (reindexOriginalSources (MetricFlowPair.ofConjugateHeatFlowSupport νInf) F μ (κ ∘ σ)
            C).PointConvergesWithin
             (fun o => match o with | none => xInf.time | some k => t k)
              (fun o => match o with | none => xInf.point | some k => x k) ∅ →
          Tendsto (fun k => curvatureRadius (S (κ (σ k))) (x k) (t k)) atTop (𝓝 L)) ∧
        (0 < L → ∃ C' : Correspondence.{u, v} (fun o => (Pκ o).flow) Iinf,
          HEq C' (Cκ.restrictSourceSupport (fun k => μ (κ k))) ∧
          ∃ (hI : ∀ o, (Pκ o).times.OrdConnected) (hIn : ∀ o, (Pκ o).times.Nontrivial)
            (hcompat : RegularPartsCompatible Pκ), IsSmoothAt C' ∅ hI hIn hcompat xInf) := by
  classical
  intro F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  have hHall : ∀ k, (F k).IsHConcentrated (bamlerHn n) := by
    intro k
    simpa only [finrank_euclideanSpace_fin] using
      isHConcentrated_metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
  have hd_all (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (a b : ℝ) (hab : Icc a b ⊆ Iinf) :
      Tendsto (fun k => ((reindexOriginalSources Pinf F μ ρ C).restrictTime
        (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
        (some k) none (μ (ρ k)) Pinf.conjugate ∅) atTop (𝓝 0) := by
    exact ((hdist a b hab).comp hρ.tendsto_atTop).congr'
      (Eventually.of_forall fun k =>
        (fDistanceWithin_reindexOriginalSources_restrictTime
          Pinf F μ C ρ k (μ (ρ k)) Pinf.conjugate ∅ (Icc a b)).symm)
  by_cases hpositive : ∃ (κ : ℕ → ℕ), StrictMono κ ∧ ∃ (L : ℝ≥0∞), 0 < L ∧
      ∃ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
      (reindexOriginalSources Pinf F μ κ C).PointConvergesWithin
        (fun o => match o with | none => xInf.time | some k => t k)
        (fun o => match o with | none => xInf.point | some k => x k) ∅ ∧
      Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 L)
  · obtain ⟨κ, hκ, L, hL, t, x, hx, hlim⟩ := hpositive
    refine ⟨κ, hκ, L, ?_⟩
    intro Cκ domainsκ Pκ
    have hrad : 0 < liminf (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop :=
      hlim.liminf_eq.symm ▸ hL
    obtain ⟨C', heC, hI, hIn, hcompat, hSmooth⟩ :=
      isSmoothAt_of_original_compactConvergence_curvatureRadius_liminf_pos
      Pinf xInf hiInf hleftInf hHInf (fun k => S (κ k)) (fun k => hi (κ k))
      (fun k => hreg (κ k)) (fun k => hleft (κ k)) (fun k => hf (κ k)) (fun k => hK (κ k))
      hTInf (fun k => hT (κ k)) hτ₀ hpoint (hκ.tendsto_atTop.eventually hanchor)
      (fun a b hab => hκ.tendsto_atTop.eventually (hincl a b hab)) pInf (fun k => p (κ k))
      (hκ.tendsto_atTop.eventually hN) t x ht hrad Cκ (hd_all κ hκ) hx
    refine ⟨⟨t, x, hx, hlim⟩, ?_, fun _ => ⟨C', heC, hI, hIn, hcompat, hSmooth⟩⟩
    intro σ hσ ty z hz
    have hxσ := pointConvergesWithin_reindexOriginalSources Pinf (fun k => F (κ k)) (fun k => μ
      (κ k))
      hσ Cκ xInf t x hx
    rw [reindexOriginalSources_comp Pinf F μ C κ σ] at hxσ
    exact positiveOriginalLimitDeterminesAll FInf νInf xInf hiInf hleftInf hHInf
      (fun k => S (κ (σ k))) (fun k => hi (κ (σ k))) (fun k => hreg (κ (σ k)))
      (fun k => hleft (κ (σ k))) (fun k => hf (κ (σ k))) (fun k => hK (κ (σ k)))
      hTInf (fun k => hT (κ (σ k))) hτ₀ hpoint ((hκ.comp hσ).tendsto_atTop.eventually hanchor)
      (fun a b hab => (hκ.comp hσ).tendsto_atTop.eventually (hincl a b hab))
      pInf (fun k => p (κ (σ k))) ((hκ.comp hσ).tendsto_atTop.eventually hN)
      (fun k => t (σ k)) (fun k => x (σ k)) ht L hL (hlim.comp hσ.tendsto_atTop)
      (reindexOriginalSources Pinf F μ (κ ∘ σ) C) (hd_all (κ ∘ σ) (hκ.comp hσ)) hxσ ty z hz
  · have hzero (σ : ℕ → ℕ) (hσ : StrictMono σ)
        (t : ∀ k, (D (σ k)).carrier) (x : ∀ k, M (σ k))
        (hx : (reindexOriginalSources Pinf F μ σ C).PointConvergesWithin
          (fun o => match o with | none => xInf.time | some k => t k)
          (fun o => match o with | none => xInf.point | some k => x k) ∅) :
        Tendsto (fun k => curvatureRadius (S (σ k)) (x k) (t k)) atTop (𝓝 0) := by
      apply tendsto_of_le_liminf_of_limsup_le bot_le
      by_contra! hpos
      obtain ⟨ρ, hρ, hlim⟩ := (MapClusterPt.limsup
        (u := fun k => curvatureRadius (S (σ k)) (x k) (t k)) (f := atTop)).tendsto_subseq
      have hxρ := pointConvergesWithin_reindexOriginalSources Pinf (fun k => F (σ k)) (fun k => μ
        (σ k))
        hρ (reindexOriginalSources Pinf F μ σ C) xInf t x hx
      rw [reindexOriginalSources_comp Pinf F μ C σ ρ] at hxρ
      exact hpositive ⟨σ ∘ ρ, hσ.comp hρ, _, hpos,
        (fun k => t (ρ k)), (fun k => x (ρ k)), hxρ, hlim⟩
    refine ⟨id, strictMono_id, 0, ?_⟩
    intro Cκ domainsκ Pκ
    obtain ⟨t, x, hx, _⟩ := exists_original_pointConvergesWithin_of_compactConvergence Pinf F μ
      hiInf
      (fun k => ⟨T, (hT k).1⟩) hHInf hHall C hincl hdist xInf
    have hxid : Cκ.PointConvergesWithin
        (fun o => match o with | none => xInf.time | some k => t k)
        (fun o => match o with | none => xInf.point | some k => x k) ∅ := by
      exact pointConvergesWithin_reindexOriginalSources Pinf F μ strictMono_id C xInf t x hx
    exact ⟨⟨t, x, hxid, hzero id strictMono_id t x hxid⟩,
      hzero, fun h => (lt_irrefl (0 : ℝ≥0∞) h).elim⟩

/-- One original subsequence works at every point of a given countable
strict-past family. All original representatives share the extended limit,
and positive limits produce actual smooth convergence on the full diagonal. -/
theorem exists_subsequence_curvatureRadius_tendsto_on_countable_of_original_compactConvergence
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
      ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ L : ℕ → ℝ≥0∞, ∀ j,
        let Cκ := reindexOriginalSources (MetricFlowPair.ofConjugateHeatFlowSupport νInf) F μ κ C
        let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
        let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
          | none => MetricFlowPair.ofConjugateHeatFlowSupport νInf
          | some k => sources (κ k)
        (∃ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
          Cκ.PointConvergesWithin (fun o => match o with | none => (q j).time | some k => t k)
            (fun o => match o with | none => (q j).point | some k => x k) ∅ ∧
          Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (L j))) ∧
        (∀ (t : ∀ k, (D (κ k)).carrier) (x : ∀ k, M (κ k)),
          Cκ.PointConvergesWithin
            (fun o => match o with | none => (q j).time | some k => t k)
            (fun o => match o with | none => (q j).point | some k => x k) ∅ →
          Tendsto (fun k => curvatureRadius (S (κ k)) (x k) (t k)) atTop (𝓝 (L j))) ∧
        (0 < L j → ∃ C' : Correspondence.{u, v} (fun o => (Pκ o).flow) Iinf,
          HEq C' (Cκ.restrictSourceSupport (fun k => μ (κ k))) ∧
          ∃ (hI : ∀ o, (Pκ o).times.OrdConnected) (hIn : ∀ o, (Pκ o).times.Nontrivial)
            (hcompat : RegularPartsCompatible Pκ), IsSmoothAt C' ∅ hI hIn hcompat (q j)) := by
  classical
  intro F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  have hHall : ∀ k, (F k).IsHConcentrated (bamlerHn n) := by
    intro k
    simpa only [finrank_euclideanSpace_fin] using
      isHConcentrated_metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
  have hd_all (ρ : ℕ → ℕ) (hρ : StrictMono ρ) (a b : ℝ) (hab : Icc a b ⊆ Iinf) :
      Tendsto (fun k => ((reindexOriginalSources Pinf F μ ρ C).restrictTime
        (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
        (some k) none (μ (ρ k)) Pinf.conjugate ∅) atTop (𝓝 0) := by
    exact ((hdist a b hab).comp hρ.tendsto_atTop).congr'
      (Eventually.of_forall fun k =>
        (fDistanceWithin_reindexOriginalSources_restrictTime
          Pinf F μ C ρ k (μ (ρ k)) Pinf.conjugate ∅ (Icc a b)).symm)
  let Q (j : ℕ) (ρ : ℕ → ℕ) (L : ℝ≥0∞) : Prop :=
    ∀ (σ : ℕ → ℕ), StrictMono σ →
      ∀ (t : ∀ k, (D (ρ (σ k))).carrier) (x : ∀ k, M (ρ (σ k))),
        (reindexOriginalSources Pinf F μ (ρ ∘ σ) C).PointConvergesWithin
          (fun o => match o with | none => (q j).time | some k => t k)
          (fun o => match o with | none => (q j).point | some k => x k) ∅ →
        Tendsto (fun k => curvatureRadius (S (ρ (σ k))) (x k) (t k)) atTop (𝓝 L)
  have hstep (j : ℕ) (g : ℕ → ℕ) (hg : StrictMono g) :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L, Q j (g ∘ ψ) L := by
    obtain ⟨ψ, hψ, L, _, hall, _⟩ :=
      exists_subsequence_curvatureRadius_tendsto_of_original_compactConvergence
      FInf νInf (q j) hiInf hleftInf hHInf
      (fun k => S (g k)) (fun k => hi (g k)) (fun k => hreg (g k))
      (fun k => hleft (g k)) (fun k => hf (g k)) (fun k => hK (g k))
      hTInf (fun k => hT (g k)) hτ₀ hpoint (hg.tendsto_atTop.eventually hanchor)
      (fun a b hab => hg.tendsto_atTop.eventually (hincl a b hab))
      pInf (fun k => p (g k)) (hg.tendsto_atTop.eventually hN) (ht j)
      (reindexOriginalSources Pinf F μ g C) (hd_all g hg)
    refine ⟨ψ, hψ, L, ?_⟩
    intro σ hσ t x hx
    apply hall σ hσ t x
    rw [reindexOriginalSources_comp Pinf F μ C g (ψ ∘ σ)]
    exact hx
  have hsub (j : ℕ) (g : ℕ → ℕ) (_hg : StrictMono g) (hQ : ∃ L, Q j g L)
      (ψ : ℕ → ℕ) (hψ : StrictMono ψ) : ∃ L, Q j (g ∘ ψ) L := by
    obtain ⟨L, hL⟩ := hQ
    exact ⟨L, fun σ hσ t x hx => hL (ψ ∘ σ) (hψ.comp hσ) t x hx⟩
  obtain ⟨d, hd, htail⟩ := exists_strictMono_diagonal hstep hsub
  choose L hL using htail
  refine ⟨d, hd, L, ?_⟩
  intro j Cd domainsd Pd
  have hlim (t : ∀ k, (D (d k)).carrier) (x : ∀ k, M (d k))
      (hx : Cd.PointConvergesWithin
        (fun o => match o with | none => (q j).time | some k => t k)
        (fun o => match o with | none => (q j).point | some k => x k) ∅) :
      Tendsto (fun k => curvatureRadius (S (d k)) (x k) (t k)) atTop (𝓝 (L j)) := by
    have hshift : StrictMono (fun k : ℕ => k + j) :=
      fun _ _ hab => Nat.add_lt_add_right hab j
    have hxshift := pointConvergesWithin_reindexOriginalSources Pinf (fun k => F (d k)) (fun k =>
      μ (d k))
      hshift Cd (q j) t x hx
    rw [reindexOriginalSources_comp Pinf F μ C d (fun k => k + j)] at hxshift
    have hh := hL j id strictMono_id (fun k => t (k + j)) (fun k => x (k + j)) hxshift
    exact (tendsto_add_atTop_iff_nat j).mp hh
  obtain ⟨t, x, hx, _⟩ := exists_original_pointConvergesWithin_of_compactConvergence Pinf
    (fun k => F (d k)) (fun k => μ (d k)) hiInf
    (fun k => ⟨T, (hT (d k)).1⟩) hHInf (fun k => hHall (d k)) Cd
    (fun a b hab => hd.tendsto_atTop.eventually (hincl a b hab)) (hd_all d hd) (q j)
  refine ⟨⟨t, x, hx, hlim t x hx⟩, hlim, ?_⟩
  intro hpos
  have hrad : 0 < liminf (fun k => curvatureRadius (S (d k)) (x k) (t k)) atTop :=
    (hlim t x hx).liminf_eq.symm ▸ hpos
  exact isSmoothAt_of_original_compactConvergence_curvatureRadius_liminf_pos Pinf (q j) hiInf
    hleftInf hHInf
    (fun k => S (d k)) (fun k => hi (d k)) (fun k => hreg (d k))
    (fun k => hleft (d k)) (fun k => hf (d k)) (fun k => hK (d k))
    hTInf (fun k => hT (d k)) hτ₀ hpoint (hd.tendsto_atTop.eventually hanchor)
    (fun a b hab => hd.tendsto_atTop.eventually (hincl a b hab))
    pInf (fun k => p (d k)) (hd.tendsto_atTop.eventually hN)
    t x (ht j) hrad Cd (hd_all d hd) hx
end RicciFlow.Bamler.Structure
