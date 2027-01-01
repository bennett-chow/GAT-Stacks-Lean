/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalCurvatureRadiusDenseSet
import RicciFlow.Bamler.Structure.OriginalSequenceParabolicLimit
import RicciFlow.Bamler.MetricFlow.RegularPartSecondCountable
import Mathlib.Data.Set.Countable

/-! # Parabolic limits on the selected countable dense set
One original subsequence and radius function retain the established dense-set and
singular-point convergence. At positive-radius selected points, the full original
ordinary parabolic geometry holds in one canonical support correspondence.
This is the countable-set step toward corrected III Lem_tdrrm(g), not the continuous
extension or complete Lem_tdrrm.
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

/-- Select one dense countable set, one original subsequence and one radius function.
The original convergence/zero/smoothness conclusions persist, and positive-radius
selected points have full parabolic geometry in one canonical support correspondence. -/
theorem exists_dense_countable_subsequence_parabolic_limits
    {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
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
    (hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)) :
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
      ∃ Q : Set (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime, Q.Countable ∧
        Q ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart ∩
          {z | (z.time : ℝ) < T} ∧
        (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart ∩
          {z | (z.time : ℝ) < T} ⊆ closure Q ∧
      ∃ κ : ℕ → ℕ, StrictMono κ ∧
        ∃ R : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime → ℝ≥0∞,
        let Cκ := reindexOriginalSources (MetricFlowPair.ofConjugateHeatFlowSupport νInf) F μ κ C
        let domainsκ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (κ k)).carrier)
        let Pκ : ∀ o, MetricFlowPair.{u} (domainsκ o) := fun o => match o with
          | none => MetricFlowPair.ofConjugateHeatFlowSupport νInf
          | some k => sources (κ k)
        (∀ z, z ∈ Q ∪ {z | (z.time : ℝ) < T ∧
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
            (hcompat : RegularPartsCompatible Pκ), IsSmoothAt C' ∅ hI hIn hcompat z) ∧
        ∃ C0 : Correspondence.{u, v} (fun o => (Pκ o).flow) Iinf,
          HEq C0 (Cκ.restrictSourceSupport (fun k => μ (κ k))) ∧ C0.times = Cκ.times ∧
          ∀ z ∈ Q, 0 < R z →
            ∃ (tm : ∀ o, T ∈ (Pκ o).times)
              (hsub : ∀ o, Subsingleton ((Pκ o).flow.Slice ⟨T, tm o⟩)),
              let C' := C0.insertPoint T subset_rfl hTInf.1 tm hsub
              ∃ (hOI : ∀ o, (Pκ o).times.OrdConnected) (hOIn : ∀ o, (Pκ o).times.Nontrivial)
                (hOC : RegularPartsCompatible Pκ),
                Setting Pκ C' {T} (bamlerHn n) ∧ z ∈ smoothSet C' {T} hOI hOIn hOC ∧
                ∃ h : z ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPart,
                  ∃ Tstar ∈ Ioc 0 (T - z.time), ENNReal.ofReal Tstar ≤ (R z) ^ (2 : ℕ) ∧
                    let S :=
                      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.regularPartSpacetime
                      (hOI none) (hOIn none) (hOC none)
                    Subtype.val '' S.extendedOpenParabolicNbhd ⟨z, h⟩ (R z) Tstar ⊆
                      smoothSet C' {T} hOI hOIn hOC ∧
                    S.IsExtendedOpenUnscathed ⟨z, h⟩ (R z) Tstar ∧
                    S.RmBoundedOn (S.extendedOpenParabolicNbhd ⟨z, h⟩ (R z) Tstar)
                      (((R z) ^ (2 : ℕ))⁻¹).toReal ∧
                    (ENNReal.ofReal Tstar < (R z) ^ (2 : ℕ) → (z.time : ℝ) + Tstar < T →
                      (∀ y ∈ S.extendedOpenParabolicNbhd ⟨z, h⟩ (R z) Tstar,
                        (z.time : ℝ) + Tstar ∉ S.survivalTimes y) ∧
                      ∀ xt : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime,
                        (z.time : ℝ) + Tstar < xt.time →
                        ∀ R' : ℝ, ENNReal.ofReal R' < (R z) →
                          S.SupTendstoZero (S.sliceBall ⟨z, h⟩ R') ((z.time : ℝ) + Tstar)
                            (fun z =>
                              (MetricFlowPair.ofConjugateHeatFlowSupport
                                νInf).flow.regularPartHeatKernel
                                xt z.val)) := by
  classical
  intro F μ sources domains P full C hdist
  let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
  obtain ⟨Q, hQ, hQsub, hQdense, κ, hκ, R, hdata, hzero, hsmooth⟩ :=
    exists_dense_countable_subsequence_curvatureRadius_limit
      FInf νInf hiInf hleftInf hHInf S hi hreg hleft hf hK hTInf hT hτ₀ hpoint
      hanchor hincl pInf p hN C hdist
  let Cκ := reindexOriginalSources Pinf F μ κ C
  have hd_all (a b : ℝ) (hab : Icc a b ⊆ Iinf) :
      Tendsto (fun k => (Cκ.restrictTime
        (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
        (some k) none (μ (κ k)) Pinf.conjugate ∅) atTop (𝓝 0) := by
    exact ((hdist a b hab).comp hκ.tendsto_atTop).congr'
      (Eventually.of_forall fun k =>
        (fDistanceWithin_reindexOriginalSources_restrictTime
          Pinf F μ C κ k (μ (κ k)) Pinf.conjugate ∅ (Icc a b)).symm)
  obtain ⟨C0, heC, htimes, _, _⟩ :=
    exists_restrictSourceSupport_pairConvergence Pinf (fun k => F (κ k))
      (fun k => μ (κ k)) Cκ
  refine ⟨Q, hQ, hQsub, hQdense, κ, hκ, R, hdata, hzero, hsmooth, C0, heC, htimes, ?_⟩
  intro z hz hR
  obtain ⟨t, x, hx, hr⟩ := (hdata z (Or.inl hz)).1
  obtain ⟨C1, heC1, _, hg⟩ := original_sequence_regular_parabolic_limit
    (fun k => S (κ k)) (fun k => hi (κ k)) (fun k => hreg (κ k))
    (fun k => hleft (κ k)) (fun k => hf (κ k)) (fun k => hK (κ k)) hτ₀
    (fun k => hT (κ k)) (fun k => p (κ k)) x t
    (hκ.tendsto_atTop.eventually hanchor) (hκ.tendsto_atTop.eventually hN) hr hR
    Pinf (MetricFlowPair.isFullyDefinedOn_ofConjugateHeatFlowSupport νInf subset_rfl)
    hiInf hleftInf hHInf hTInf hpoint Cκ
    (fun a b hab => hκ.tendsto_atTop.eventually (hincl a b hab)) hd_all z (hQsub hz).2 hx
  have he : C1 = C0 := eq_of_heq (heC1.trans heC.symm)
  subst C1
  exact hg

end RicciFlow.Bamler.Structure
