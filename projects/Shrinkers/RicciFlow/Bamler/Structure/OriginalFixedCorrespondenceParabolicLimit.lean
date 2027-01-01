/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalSequenceParabolicLimit
import RicciFlow.Bamler.MetricFlow.SingletonTerminalReindex
import RicciFlow.Bamler.MetricFlow.SmoothSetOpenness

/-! # Full original parabolic geometry in a fixed support correspondence

The original-sequence supplier constructs the ordinary extended neighborhood and all
endpoint conclusions. Canonical support identity and terminal-insertion point-convergence
equivalence place the entire packet in the caller's fixed smooth locus, with the caller's
structural proof parameters. No radius, subsequence or replacement locus is selected.
-/

set_option autoImplicit false
noncomputable section
universe u v
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume RicciFlow.Bamler.Structure
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal
namespace Bamler.SmoothFlow
open MetricFlow MetricFlow.Correspondence MetricFlow.SmoothConvergence
private local instance {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- The actual full original-family parabolic packet, transported to the fixed canonical
support correspondence and its original retained set, with unchanged geometry and height. -/
theorem original_fixed_correspondence_regular_parabolic_limit
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, (D k).carrier.OrdConnected)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hτ₀ : 0 < τ₀)
    (hT : ∀ k, IsGreatest (D k).carrier T) (pole x : ∀ k, M k)
    (t : ∀ k, (D k).carrier)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hN : ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (Q k).base.metric (K k) (T - τ₀) T (pole k))
    {L : ℝ≥0∞}
    (hrlimit : Tendsto (fun k => curvatureRadius (Q k) (x k) (t k)) atTop (𝓝 L))
    (hL : 0 < L)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : Iinf.OrdConnected)
    (hleftInf : ∀ s ∈ Iinf, ∃ q ∈ Iinf, q < s)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T) :
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (pole k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ (C : Correspondence.{u, v} full Iinf)
      (C0 : Correspondence.{u, v} (fun o => (P o).flow) Iinf),
      HEq C0 (C.restrictSourceSupport μ) →
      ∀ (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
        (hcompat : RegularPartsCompatible P),
      (∀ a b, Icc a b ⊆ Iinf → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier) →
      (∀ a b, Icc a b ⊆ Iinf →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Iinf ∩ Icc a b ⊆
          Iinf)).fDistanceWithin (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      ∀ (xInf : Pinf.flow.SpaceTime) (_htInf : (xInf.time : ℝ) < T),
        C.PointConvergesWithin (fun o => match o with | none => xInf.time | some k => t k)
          (fun o => match o with | none => xInf.point | some k => x k) ∅ →
        C0.times = C.times ∧ xInf ∈ smoothSet C0 ∅ hI hIn hcompat ∧
        ∃ h : xInf ∈ Pinf.flow.regularPart,
          ∃ Tstar ∈ Ioc 0 (T - xInf.time), ENNReal.ofReal Tstar ≤ L ^ (2 : ℕ) ∧
            let S := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
            Subtype.val '' S.extendedOpenParabolicNbhd ⟨xInf, h⟩ L Tstar ⊆
              smoothSet C0 ∅ hI hIn hcompat ∧
            S.IsExtendedOpenUnscathed ⟨xInf, h⟩ L Tstar ∧
            S.RmBoundedOn (S.extendedOpenParabolicNbhd ⟨xInf, h⟩ L Tstar)
              ((L ^ (2 : ℕ))⁻¹).toReal ∧
            (ENNReal.ofReal Tstar < L ^ (2 : ℕ) → (xInf.time : ℝ) + Tstar < T →
              (∀ z ∈ S.extendedOpenParabolicNbhd ⟨xInf, h⟩ L Tstar,
                (xInf.time : ℝ) + Tstar ∉ S.survivalTimes z) ∧
              ∀ xt : Pinf.flow.SpaceTime, (xInf.time : ℝ) + Tstar < xt.time →
                ∀ R' : ℝ, ENNReal.ofReal R' < L →
                  S.SupTendstoZero (S.sliceBall ⟨xInf, h⟩ R') ((xInf.time : ℝ) + Tstar)
                    (fun z => Pinf.flow.regularPartHeatKernel xt z.val)) := by
  classical
  intro F μ sources domains P full C C0 he0 hI hIn hcompat hincl hdist xInf htInf hx
  obtain ⟨C1, he1, htimes, tm, hsub, hOI, hOIn, hOC, _hS, hxsm, hr,
    Tstar, hTs, hTL, hs, hu, hRm, hd⟩ :=
    original_sequence_regular_parabolic_limit Q hi hreg hleft hf hK hτ₀ hT pole x t
      hanchor hN hrlimit hL Pinf hfull hiInf hleftInf hHInf hTInf hsingle
      C hincl hdist xInf htInf hx
  have heq : C1 = C0 := eq_of_heq (he1.trans he0.symm)
  subst C1
  let C' := C0.insertPoint T subset_rfl hTInf.1 tm hsub
  have he (ts : ∀ o, (P o).times) (xs : ∀ o, (P o).flow.Slice (ts o)) :
      C'.PointConvergesWithin ts xs {T} ↔ C0.PointConvergesWithin ts xs ∅ := by
    have hh := C0.pointConvergesWithin_reindex_insertPoint_iff_of_le (J := ∅)
      T hTInf.1 tm hsub id ts xs (hTInf.2 (Pinf.subset (ts none).2))
    simpa only [Correspondence.reindex_id, insert_empty_eq] using hh
  have hsmooth : smoothSet C' {T} hOI hOIn hOC = smoothSet C0 ∅ hI hIn hcompat := by
    change smoothSet C' {T} hI hIn hcompat = smoothSet C0 ∅ hI hIn hcompat
    exact smoothSet_congr_pointConvergence C' C0 hI hIn hcompat he
  refine ⟨htimes, hsmooth ▸ hxsm, hr, Tstar, hTs, hTL, ?_, hu, hRm, hd⟩
  exact hs.trans hsmooth.subset

end Bamler.SmoothFlow
