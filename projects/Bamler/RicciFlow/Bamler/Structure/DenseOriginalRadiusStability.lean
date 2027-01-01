/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalFixedCorrespondenceParabolicLimit
import RicciFlow.Bamler.Structure.OriginalSmoothRadiusSubsequence

/-! # Dense original-radius data determine a stable smooth locus
The actual dense limits supply full ordinary parabolic neighborhoods. Their fixed
locus then captures every further smooth subsequence, preserving the full geometry.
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
/-- Dense original limits give full geometry and stability under every strict subsequence. -/
theorem smoothSet_reindex_stability_and_dense_original_parabolic_limits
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
    (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    (hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (hN : ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (Q k).base.metric (K k) (T - τ₀) T (pole k))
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
      ∀ (E : Set Pinf.flow.SpaceTime) (R : Pinf.flow.SpaceTime → ℝ≥0∞),
        E ⊆ {z | (z.time : ℝ) < T} →
        Pinf.flow.regularPart ∩ {z | (z.time : ℝ) < T} ⊆ closure E →
        (∀ z ∈ E,
          ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
            C0.PointConvergesWithin (fun o => (extend z xs o).time)
              (fun o => (extend z xs o).point) ∅ →
            Tendsto (fun k => curvatureRadius (Q k) (xs k).point.val (xs k).time)
              atTop (𝓝 (R z))) →
        C0.times = C.times ∧
        (∀ q : Pinf.flow.regularPart, q.val ∈ E → 0 < R q.val →
          q.val ∈ smoothSet C0 ∅ hI hIn hcompat ∧
          ∃ Tstar ∈ Ioc 0 (T - q.val.time),
            ENNReal.ofReal Tstar ≤ (R q.val) ^ (2 : ℕ) ∧
            let S := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
            Subtype.val '' S.extendedOpenParabolicNbhd q (R q.val) Tstar ⊆
              smoothSet C0 ∅ hI hIn hcompat ∧
            S.IsExtendedOpenUnscathed q (R q.val) Tstar ∧
            S.RmBoundedOn (S.extendedOpenParabolicNbhd q (R q.val) Tstar)
              (((R q.val) ^ (2 : ℕ))⁻¹).toReal ∧
            (ENNReal.ofReal Tstar < (R q.val) ^ (2 : ℕ) → (q.val.time : ℝ) + Tstar < T →
              (∀ z ∈ S.extendedOpenParabolicNbhd q (R q.val) Tstar,
                (q.val.time : ℝ) + Tstar ∉ S.survivalTimes z) ∧
              ∀ xt : Pinf.flow.SpaceTime, (q.val.time : ℝ) + Tstar < xt.time →
                ∀ R' : ℝ, ENNReal.ofReal R' < R q.val →
                  S.SupTendstoZero (S.sliceBall q R') ((q.val.time : ℝ) + Tstar)
                    (fun z => Pinf.flow.regularPartHeatKernel xt z.val))) ∧
        ∀ κ : ℕ → ℕ, StrictMono κ →
          smoothSet (P := fun o => P (Option.map κ o)) (C0.reindex (Option.map κ)) ∅
            (fun o => hI (Option.map κ o)) (fun o => hIn (Option.map κ o))
            (fun o => hcompat (Option.map κ o)) ∩ {z | (z.time : ℝ) < T} ⊆
              smoothSet C0 ∅ hI hIn hcompat := by
  classical
  intro F μ sources domains P full C C0 heC0 hI hIn hcompat hincl hdist E R hE hDense hlim
  obtain ⟨C1, heC1, htimes, hconv1, hpoints⟩ :=
    exists_restrictSourceSupport_pairConvergence Pinf F μ C
  have heC : C1 = C0 := eq_of_heq (heC1.trans heC0.symm)
  subst C1
  have hconv : MetricFlowPair.ConvergesWithinOnCompacts P C0 ∅ := by
    apply hconv1 ∅
    intro a b hab
    refine ⟨?_, hincl a b hab, ?_⟩
    · rw [sdiff_eq_empty.mpr hab]
      exact measure_empty
    · rw [empty_inter]
      exact hdist a b hab
  obtain ⟨C', hS, hiff⟩ := exists_original_singleton_terminal_setting
    hi hleft hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle C0 hconv
  have hb := hiff id
  rw [Option.map_id] at hb
  have hpacket : ∀ q : Pinf.flow.regularPart, q.val ∈ E → 0 < R q.val →
          q.val ∈ smoothSet C0 ∅ hI hIn hcompat ∧
          ∃ Tstar ∈ Ioc 0 (T - q.val.time),
            ENNReal.ofReal Tstar ≤ (R q.val) ^ (2 : ℕ) ∧
            let S := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
            Subtype.val '' S.extendedOpenParabolicNbhd q (R q.val) Tstar ⊆
              smoothSet C0 ∅ hI hIn hcompat ∧
            S.IsExtendedOpenUnscathed q (R q.val) Tstar ∧
            S.RmBoundedOn (S.extendedOpenParabolicNbhd q (R q.val) Tstar)
              (((R q.val) ^ (2 : ℕ))⁻¹).toReal ∧
            (ENNReal.ofReal Tstar < (R q.val) ^ (2 : ℕ) → (q.val.time : ℝ) + Tstar < T →
              (∀ z ∈ S.extendedOpenParabolicNbhd q (R q.val) Tstar,
                (q.val.time : ℝ) + Tstar ∉ S.survivalTimes z) ∧
              ∀ xt : Pinf.flow.SpaceTime, (q.val.time : ℝ) + Tstar < xt.time →
                ∀ R' : ℝ, ENNReal.ofReal R' < R q.val →
                  S.SupTendstoZero (S.sliceBall q R') ((q.val.time : ℝ) + Tstar)
                    (fun z => Pinf.flow.regularPartHeatKernel xt z.val)) := by
    intro q hq hRq
    let d : ∀ k, (P (some k)).flow.SpaceTime := fun k =>
      ⟨⟨T, (hT k).1⟩, Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)⟩
    obtain ⟨xs, hxs⟩ := hS.exists_pointConvergesWithin_extend q.val d
    have hp := (hb _ _).mp hxs
    let tm : ∀ o, (P o).times := fun o => match o with
      | none => q.val.time | some k => (xs k).time
    let pts : ∀ o, (P o).flow.Slice (tm o) := fun o => match o with
      | none => q.val.point | some k => (xs k).point
    have hc : C0.PointConvergesWithin tm pts ∅ := by
      apply hp.congr_eventually (y := fun o => ⟨tm o, pts o⟩) rfl
      exact Eventually.of_forall fun _ => rfl
    have hpf := (hpoints tm q.val.point (fun k => (xs k).point) ∅).mp hc
    obtain ⟨_htimes, hsm, _hreg, hTs⟩ :=
      original_fixed_correspondence_regular_parabolic_limit Q hi hreg hleft hf hK hτ₀
        hT pole (fun k => (xs k).point.val) (fun k => (xs k).time)
        hanchor hN (hlim q.val hq xs hp) hRq Pinf hfull hiInf hleftInf hHInf hTInf hsingle
        C C0 heC0 hI hIn hcompat hincl hdist q.val (hE hq) hpf
    exact ⟨hsm, hTs⟩
  refine ⟨htimes, hpacket, ?_⟩
  apply smoothSet_reindex_subset_of_dense_original_radius_neighborhoods
    Q hi hleft hreg hf hK hT pole Pinf hfull hiInf hleftInf hHInf hTInf hsingle
    C0 E R hconv hDense hlim hI hIn hcompat (smoothSet C0 ∅ hI hIn hcompat)
  intro q hq hRq
  obtain ⟨_hsm, Tp, hTp, _hTL, hsub, _hu, _hRm, _hd⟩ := hpacket q hq hRq
  exact ⟨Tp, hTp.1, hsub⟩
end Bamler.SmoothFlow
