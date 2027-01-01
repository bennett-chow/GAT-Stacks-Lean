/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalFixedCorrespondenceParabolicLimit

/-!
# Universal original-radius limits and native parabolic geometry

Native smooth witnesses supply actual supported source points. Their universal original
radius limits and canonical support projection feed the fixed-correspondence parabolic
producer. The returned regularity, full neighborhood and guarded endpoint statements
retain the same native locus, radius and caller structural proofs, including infinity.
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

private theorem canonical_support_time_point_convergence
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    {D : ℕ → Set ℝ} (F : ∀ k, MetricFlow.{u} (D k))
    (μ : ∀ k, (F k).ConjugateHeatFlow) {A : Set ℝ} :
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o => match o with
      | none => Pinf | some k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with | none => Pinf.flow | some k => F k
    ∀ (C : Correspondence.{u, v} full A)
      (C0 : Correspondence.{u, v} (fun o => (P o).flow) A),
      HEq C0 (C.restrictSourceSupport μ) →
      C0.times = C.times ∧
      ∀ (xInf : Pinf.flow.SpaceTime)
        (xs : ∀ k, (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.SpaceTime)
        (J : Set ℝ),
        C0.PointConvergesWithin (fun o => (extend (P := P) xInf xs o).time)
          (fun o => (extend (P := P) xInf xs o).point) J ↔
        C.PointConvergesWithin
          (fun o => match o with | none => xInf.time | some k => (xs k).time)
          (fun o => match o with | none => xInf.point | some k => (xs k).point.val) J := by
  intro domains P full C C0 heC0
  obtain ⟨C1, heC1, htimes, _hcompact, hpoints⟩ :=
    exists_restrictSourceSupport_pairConvergence Pinf F μ C
  have heq : C1 = C0 := eq_of_heq (heC1.trans heC0.symm)
  subst C1
  refine ⟨htimes, ?_⟩
  intro xInf xs J
  let tm : ∀ o, (P o).times := fun o => match o with
    | none => xInf.time | some k => (xs k).time
  let pts : ∀ o, (P o).flow.Slice (tm o) := fun o => match o with
    | none => xInf.point | some k => (xs k).point
  have hiff := hpoints tm xInf.point (fun k => (xs k).point) J
  constructor
  · intro hh
    have hs : C0.PointConvergesWithin tm pts J := by
      apply hh.congr_eventually (y := fun o => ⟨tm o, pts o⟩) rfl
      exact Eventually.of_forall fun _ => rfl
    exact hiff.mp hs
  · intro hh
    have hs : C0.PointConvergesWithin tm pts J := hiff.mpr hh
    apply hs.congr_eventually (y := extend (P := P) xInf xs) rfl
    exact Eventually.of_forall fun _ => rfl

/-- The universal original-source radius law gives full parabolic geometry at every
positive strict-past native-smooth center. Regularity and the height are constructed;
the entire neighborhood and both guarded endpoint clauses retain the fixed native locus. -/
theorem original_universal_radius_regular_parabolic_geometry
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
      ∀ R : Pinf.flow.SpaceTime → ℝ≥0∞,
        (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
          ∀ xs : ∀ k, (P (some k)).flow.SpaceTime,
            C0.PointConvergesWithin (fun o => (extend z xs o).time)
              (fun o => (extend z xs o).point) ∅ →
            Tendsto (fun k => curvatureRadius (Q k) (xs k).point.val (xs k).time)
              atTop (𝓝 (R z))) →
        C0.times = C.times ∧
        ∀ xInf : Pinf.flow.SpaceTime,
          xInf ∈ smoothSet C0 ∅ hI hIn hcompat →
          (xInf.time : ℝ) < T → 0 < R xInf →
          ∃ h : xInf ∈ Pinf.flow.regularPart,
            ∃ Tstar ∈ Ioc 0 (T - xInf.time),
              ENNReal.ofReal Tstar ≤ (R xInf) ^ (2 : ℕ) ∧
              let S := Pinf.flow.regularPartSpacetime (hI none) (hIn none) (hcompat none)
              Subtype.val '' S.extendedOpenParabolicNbhd ⟨xInf, h⟩ (R xInf) Tstar ⊆
                smoothSet C0 ∅ hI hIn hcompat ∧
              S.IsExtendedOpenUnscathed ⟨xInf, h⟩ (R xInf) Tstar ∧
              S.RmBoundedOn (S.extendedOpenParabolicNbhd ⟨xInf, h⟩ (R xInf) Tstar)
                (((R xInf) ^ (2 : ℕ))⁻¹).toReal ∧
              (ENNReal.ofReal Tstar < (R xInf) ^ (2 : ℕ) → (xInf.time : ℝ) + Tstar < T →
                (∀ z ∈ S.extendedOpenParabolicNbhd ⟨xInf, h⟩ (R xInf) Tstar,
                  (xInf.time : ℝ) + Tstar ∉ S.survivalTimes z) ∧
                ∀ xt : Pinf.flow.SpaceTime, (xInf.time : ℝ) + Tstar < xt.time →
                  ∀ R' : ℝ, ENNReal.ofReal R' < R xInf →
                    S.SupTendstoZero (S.sliceBall ⟨xInf, h⟩ R') ((xInf.time : ℝ) + Tstar)
                      (fun z => Pinf.flow.regularPartHeatKernel xt z.val)) := by
  intro F μ sources domains P full C C0 heC0 hI hIn hcompat hincl hdist R hlim
  obtain ⟨htimes, hpoints⟩ := canonical_support_time_point_convergence Pinf F μ C C0 heC0
  refine ⟨htimes, ?_⟩
  intro xInf hx ht hRx
  obtain ⟨w⟩ := hx
  have hfullpoint := (hpoints xInf w.point ∅).mp w.converges
  have hrlimit := hlim xInf ht w.point w.converges
  obtain ⟨_htimes, _hsmooth, hregular, hpacket⟩ :=
    original_fixed_correspondence_regular_parabolic_limit Q hi hreg hleft hf hK hτ₀
      hT pole (fun k => (w.point k).point.val) (fun k => (w.point k).time)
      hanchor hN hrlimit hRx Pinf hfull hiInf hleftInf hHInf hTInf hsingle
      C C0 heC0 hI hIn hcompat hincl hdist xInf ht hfullpoint
  exact ⟨hregular, hpacket⟩

end Bamler.SmoothFlow
