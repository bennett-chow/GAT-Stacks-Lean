/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalLocalizedParabolicLimit
import RicciFlow.Bamler.MetricFlow.SourceSupportPairConvergence
import RicciFlow.Bamler.MetricFlow.PointConvergenceCongr
/-! # Full original source sequences and regular parabolic limits
Arbitrary admitted original source times may include finitely many terminal times.
Construct the canonical support correspondence and change only finitely many early
times, preserving the original spatial points and both convergence statements.
The full original regular geometry and all later-pole kernel conclusions retain one height.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal Topology
universe u v
namespace Bamler.SmoothFlow
private theorem originalChartProjection
    {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {I : Set ℝ}
    (hi : I.OrdConnected) (hl : ∀ t ∈ I, ∃ s ∈ I, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g I)
    (hK : IsEvolvingHeatKernelOn g I K) {T : ℝ} (hT : IsGreatest I T)
    (pole x : M) (t : ↥(I ∩ Iio T)) :
    let src := (ricciFlowHeatKernelSupportRegularChart hi hl hf hK hT pole).toSpaceTime (x, t)
    (⟨src.time, src.point.val⟩ : (metricFlowOfRicciFlowOn hi hf hK).SpaceTime) =
      ⟨⟨t, t.2.1⟩, x⟩ := rfl
end Bamler.SmoothFlow
namespace Bamler.MetricFlow.Correspondence
open SmoothConvergence
private theorem supportSpaceTimeConvergence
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
      (∀ (t : ∀ o, (P o).times) (q : Pinf.flow.Slice (t none))
        (x : ∀ k, (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.Slice (t (some k)))
        (J : Set ℝ), C0.PointConvergesWithin t
          (fun o => match o with | none => q | some k => x k) J ↔
          C.PointConvergesWithin t
          (fun o => match o with | none => q | some k => (x k).val) J) →
      ∀ (xInf : Pinf.flow.SpaceTime)
        (src : ∀ k, (MetricFlowPair.ofConjugateHeatFlowSupport (μ k)).flow.SpaceTime) (J : Set ℝ),
        let w : ∀ o, (full o).SpaceTime := fun o => match o with
          | none => xInf | some k => ⟨(src k).time, (src k).point.val⟩
        C.PointConvergesWithin (fun o => (w o).time) (fun o => (w o).point) J →
        C0.PointConvergesWithin (fun o => (extend (P := P) xInf src o).time)
          (fun o => (extend (P := P) xInf src o).point) J := by
  intro domains P full C C0 hp xInf src J w hw
  let t : ∀ o, (P o).times := fun o => (extend (P := P) xInf src o).time
  let a : ∀ o, (P o).flow.Slice (t o) :=
    fun o => match o with | none => xInf.point | some k => (src k).point
  let b : ∀ o, (full o).Slice (t o) :=
    fun o => match o with | none => xInf.point | some k => (src k).point.val
  have hfull : C.PointConvergesWithin t b J := by
    apply hw.congr_eventually (y := fun o => ⟨t o, b o⟩) rfl
    exact Eventually.of_forall fun _ => rfl
  have ha : a = (fun o => (extend (P := P) xInf src o).point) := by
    funext o
    cases o <;> rfl
  have hh : C0.PointConvergesWithin t a J :=
    (hp t xInf.point (fun k => (src k).point) J).mpr hfull
  exact (congrArg (fun pts : ∀ o, (P o).flow.Slice (t o) =>
    C0.PointConvergesWithin t pts J) ha).mp hh
end Bamler.MetricFlow.Correspondence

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
/-- Actual full-source correspondence convergence and an arbitrary admitted point sequence
produce one full original regular parabolic neighborhood with both guarded endpoint conclusions.
The canonical support correspondence, strict-past replacement and localization are constructed. -/
theorem original_sequence_regular_parabolic_limit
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
    ∀ C : Correspondence.{u, v} full Iinf,
      (∀ a b, Icc a b ⊆ Iinf → ∀ᶠ k in atTop, Icc a b ⊆ (D k).carrier) →
      (∀ a b, Icc a b ⊆ Iinf →
        Tendsto (fun k => (C.restrictTime (inter_subset_left : Iinf ∩ Icc a b ⊆
          Iinf)).fDistanceWithin (some k) none (μ k) Pinf.conjugate ∅) atTop (𝓝 0)) →
      ∀ (xInf : Pinf.flow.SpaceTime) (_htInf : (xInf.time : ℝ) < T),
        C.PointConvergesWithin (fun o => match o with | none => xInf.time | some k => t k)
          (fun o => match o with | none => xInf.point | some k => x k) ∅ →
        ∃ C0 : Correspondence.{u, v} (fun o => (P o).flow) Iinf,
          HEq C0 (C.restrictSourceSupport μ) ∧ C0.times = C.times ∧
        ∃ (tm : ∀ o, T ∈ (P o).times)
          (hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, tm o⟩)),
          let C' := C0.insertPoint T subset_rfl hTInf.1 tm hsub
          ∃ (hOI : ∀ o, (P o).times.OrdConnected) (hOIn : ∀ o, (P o).times.Nontrivial)
            (hOC : RegularPartsCompatible P),
            Setting P C' {T} (bamlerHn n) ∧ xInf ∈ smoothSet C' {T} hOI hOIn hOC ∧
            ∃ h : xInf ∈ Pinf.flow.regularPart,
              ∃ Tstar ∈ Ioc 0 (T - xInf.time), ENNReal.ofReal Tstar ≤ L ^ (2 : ℕ) ∧
                let S := Pinf.flow.regularPartSpacetime (hOI none) (hOIn none) (hOC none)
                Subtype.val '' S.extendedOpenParabolicNbhd ⟨xInf, h⟩ L Tstar ⊆
                  smoothSet C' {T} hOI hOIn hOC ∧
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
  intro F μ sources domains P full C hincl hdist xInf htInf hx
  obtain ⟨C0, heC, htimes, hconv0, hpoint⟩ :=
    exists_restrictSourceSupport_pairConvergence Pinf F μ C
  have hcompact : MetricFlowPair.ConvergesWithinOnCompacts P C0 ∅ := by
    as_aux_lemma =>
      apply hconv0 ∅
      intro a b hab
      refine ⟨?_, hincl a b hab, ?_⟩
      · rw [sdiff_eq_empty.mpr hab, measure_empty]
      · simp only [empty_inter]
        convert hdist a b hab using 1
        funext k
        rfl
  choose q hq hqT using fun k => hleft k T (hT k).1
  let tr (k : ℕ) : ↥((D k).carrier ∩ Iio T) :=
    if h : (t k : ℝ) < T then ⟨t k, (t k).2, h⟩ else ⟨q k, hq k, hqT k⟩
  have hlate : ∀ᶠ k in atTop, (t k : ℝ) < T :=
    hx.1.eventually (eventually_lt_nhds htInf)
  have he : ∀ᶠ k in atTop, (tr k : ℝ) = (t k : ℝ) := by
    as_aux_lemma =>
      filter_upwards [hlate] with k hk
      dsimp only [tr]
      rw [dite_eq_left hk]
  let y : ∀ o, (full o).SpaceTime := fun o => match o with
    | none => xInf
    | some k => ⟨t k, x k⟩
  let z : ∀ o, (full o).SpaceTime := fun o => match o with
    | none => xInf
    | some k => ⟨⟨tr k, (tr k).2.1⟩, x k⟩
  have hz : C.PointConvergesWithin (fun o => (z o).time) (fun o => (z o).point) ∅ := by
    as_aux_lemma =>
      have hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ := hx
      apply hy.congr_eventually (y := z) rfl
      filter_upwards [he] with k hk
      change (⟨t k, x k⟩ : (F k).SpaceTime) = ⟨⟨tr k, (tr k).2.1⟩, x k⟩
      exact congrArg (fun s : (D k).carrier => (⟨s, x k⟩ : (F k).SpaceTime))
        (Subtype.ext hk.symm)
  let src : ∀ k, (sources k).flow.SpaceTime := fun k =>
    (ricciFlowHeatKernelSupportRegularChart
      (hi k) (hleft k) (hf k) (hK k) (hT k) (pole k)).toSpaceTime (x k, tr k)
  have hproj (k : ℕ) :
      (⟨(src k).time, (src k).point.val⟩ : (F k).SpaceTime) =
        ⟨⟨tr k, (tr k).2.1⟩, x k⟩ := by
    exact originalChartProjection (hi k) (hleft k) (hf k) (hK k) (hT k)
      (pole k) (x k) (tr k)
  let w : ∀ o, (full o).SpaceTime := fun o => match o with
    | none => xInf
    | some k => ⟨(src k).time, (src k).point.val⟩
  have hw : C.PointConvergesWithin (fun o => (w o).time) (fun o => (w o).point) ∅ := by
    as_aux_lemma =>
      apply hz.congr_eventually (y := w) rfl
      exact Eventually.of_forall fun k => (hproj k).symm
  have hsrc : C0.PointConvergesWithin (fun o => (extend (P := P) xInf src o).time)
      (fun o => (extend (P := P) xInf src o).point) ∅ := by
    exact supportSpaceTimeConvergence Pinf F μ C C0 hpoint xInf src ∅ hw
  have hrlimit' : Tendsto (fun k => curvatureRadius (Q k) (x k) (tr k)) atTop (𝓝 L) := by
    as_aux_lemma =>
      apply hrlimit.congr'
      filter_upwards [he] with k hk
      exact congrArg (fun s => curvatureRadius (Q k) (x k) s) hk.symm
  refine ⟨C0, heC, htimes, ?_⟩
  exact original_localized_regular_parabolic_limit Q hi hreg hleft hf hK hτ₀
    hT pole x tr hanchor hN hrlimit' hL
    Pinf hfull hiInf hleftInf hHInf hTInf hsingle C0 hcompact xInf htInf hsrc
end Bamler.SmoothFlow
