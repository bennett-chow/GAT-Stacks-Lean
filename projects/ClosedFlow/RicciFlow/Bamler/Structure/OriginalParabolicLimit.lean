/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalSupportVolume
import RicciFlow.Bamler.Structure.OriginalCurvatureRadiusSequence
import RicciFlow.Bamler.MetricFlow.OriginalSupportParabolic
import RicciFlow.Bamler.MetricFlow.SmoothSetTimeRestriction
import RicciFlow.Bamler.MetricFlow.ParabolicLimitTheorem924
/-! # Original-data finite-radius parabolic limits
Actual original compact connected Ricci solutions, full kernels, the Nash anchor,
Pstar control and positive limiting curvature radius supply every input of II9.24.
The correspondence is the exact singleton-terminal insertion followed by the
strict-past pair restriction. Spatial radius R and past duration R² are retained
for every finite0<R<L. All future guards and all three vanishing clauses remain.
This is not the full limiting-radius or compatible infinite-exhaustion assertion.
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
/-- Original flows construct the exact inserted Setting and preserve point convergence both ways. -/
theorem original_terminal_support_setting {n : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → Set ℝ} {g : ∀ k, ℝ → SmoothRiemannianMetric (𝓡 n) (M k)}
    {K : ∀ k, KernelFunction (M k)}
    (hi : ∀ k, OrdConnected (D k))
    (hleft : ∀ k, ∀ t ∈ D k, ∃ s ∈ D k, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (g k) (D k))
    (hK : ∀ k, IsEvolvingHeatKernelOn (g k) (D k) (K k))
    {T : ℝ} (hT : ∀ k, IsGreatest (D k) T) (pole : ∀ k, M k)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : OrdConnected Iinf)
    (hleftInf : ∀ t ∈ Iinf, ∃ s ∈ Iinf, s < t)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k) := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf D
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    ∀ C : Correspondence.{u, v} (fun o => (P o).flow) Iinf,
      MetricFlowPair.ConvergesWithinOnCompacts P C ∅ →
      ∃ (tm : ∀ o, T ∈ (P o).times)
        (hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, tm o⟩)),
        let C' := C.insertPoint T subset_rfl hTInf.1 tm hsub
        Setting P C' {T} (bamlerHn n) ∧
        ∀ (t : ∀ o, (P o).times) (x : ∀ o, (P o).flow.Slice (t o)),
          (t none : ℝ) ≤ T →
            (C'.PointConvergesWithin t x {T} ↔ C.PointConvergesWithin t x ∅) := by
  intro sources domains P C hconv
  let tm : ∀ o, T ∈ (P o).times := fun o => match o with
    | none => hfull hTInf.1
    | some k => (hT k).1
  have hsingleSource (k : ℕ) : (sources k).HasSingletonSlice T :=
    MetricFlowPair.hasSingletonSlice_ofConjugateHeatFlowSupport_conjugateHeatKernelOfGreatest
      (F := metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)) (hT k) (pole k)
  have hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, tm o⟩) := by
    intro o
    cases o with
    | none => exact hsingle.choose_spec
    | some k => exact (hsingleSource k).choose_spec
  have hintr (k : ℕ) : (sources k).flow.IsIntrinsic :=
    isIntrinsic_superRicciFlowHeatKernelPair (hi k) _ _ _ (hT k) (pole k)
  let C' := C.insertPoint T subset_rfl hTInf.1 tm hsub
  have hconv' : MetricFlowPair.ConvergesWithinOnCompacts P C' {T} := by
    simpa only [insert_empty_eq] using
      MetricFlowPair.ConvergesWithinOnCompacts.insertPoint P C T hTInf.1 tm hsub hconv
  refine ⟨tm, hsub, ?_, ?_⟩
  · refine {
      ordConnected := by intro o; cases o with | none => exact hiInf | some k => exact hi k
      fullyDefined := by intro o; cases o with | none => exact hfull | some k => exact subset_rfl
      almostAlwaysIntrinsic := fun k => (hintr k).isAlmostAlwaysIntrinsic
      hConcentrated := ?_
      leftOpen := by intro o; cases o with | none => exact hleftInf | some k => exact hleft k
      ambient := rfl
      converges := hconv'
      terminal := ?_ }
    · intro o
      cases o with
      | none => exact hHInf
      | some k =>
        simpa only [finrank_euclideanSpace_fin] using
          (isHConcentrated_metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).restrictSupport
            ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
              (hT k) (pole k))
    · intro s hs
      have heq : s = T := hs.unique hTInf
      subst s
      refine ⟨mem_singleton _, ?_⟩
      intro o ho
      exact @isLengthSpace_of_subsingleton _ _ (hsub o)
  · intro t x ht
    simpa only [insert_empty_eq] using C.pointConvergesWithin_insertPoint_iff_of_le (J := ∅) T
      hTInf.1 tm hsub t x ht

private theorem actualPairPastGeometry
    {n : ℕ} [NeZero n] {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric (𝓡 n) M} {K : KernelFunction M} {D : Set ℝ}
    (hD : D.OrdConnected) (hl : ∀ t ∈ D, ∃ s ∈ D, s < t)
    (hf : RicciFlow.Geometry.Flow.IsRicciFlowOn g D)
    (hK : IsEvolvingHeatKernelOn g D K) {T : ℝ} (hT : IsGreatest D T) (pole : M) :
    let P := MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn hD hf hK).conjugateHeatKernelOfGreatest hT pole)
    let PR := P.restrict (inter_subset_left : D ∩ Iio T ⊆ D)
    ∀ (hI : PR.times.OrdConnected) (hIn : PR.times.Nontrivial)
      (hc : ∀ a b : PR.flow.RegularChart, a.toRegularPartChart.Compatible b.toRegularPartChart)
      (z : PR.flow.SpaceTime) (r Tm Tp C : ℝ), 0 < r →
      (∀ s : ↥(D ∩ Iio T), (s : ℝ) ∈ Ioo ((z.time : ℝ) - Tm) ((z.time : ℝ) + Tp) →
        ∀ y ∈ riemannianBallOf (g z.time) z.point.val r, curvDerivNorm 0 (g s) y ≤ C) →
      let S := PR.flow.regularPartSpacetime hI hIn hc
      ∃ h : z ∈ PR.flow.regularPart,
        S.IsOpenUnscathed ⟨z, h⟩ r Tm Tp ∧
        S.RmBoundedOn (S.openParabolicNbhd ⟨z, h⟩ r Tm Tp) C ∧
        S.sliceVolume z.time (S.sliceBall ⟨z, h⟩ r) =
          riemannianVolumeMeasure (𝓡 n) M (g z.time)
            (riemannianBallOf (g z.time) z.point.val r) := by
  intro P PR
  have hgen : ∀ (L : Set ℝ) (hLD : L ⊆ D), L = D ∩ Iio T →
      ∀ (hI : L.OrdConnected) (hIn : L.Nontrivial)
        (hc : ∀ a b : (P.flow.restrict hLD).RegularChart,
          a.toRegularPartChart.Compatible b.toRegularPartChart)
        (z : (P.flow.restrict hLD).SpaceTime) (r Tm Tp C : ℝ), 0 < r →
        (∀ s : ↥(D ∩ Iio T), (s : ℝ) ∈ Ioo ((z.time : ℝ) - Tm) ((z.time : ℝ) + Tp) →
          ∀ y ∈ riemannianBallOf (g z.time) z.point.val r, curvDerivNorm 0 (g s) y ≤ C) →
        let S := (P.flow.restrict hLD).regularPartSpacetime hI hIn hc
        ∃ h : z ∈ (P.flow.restrict hLD).regularPart,
          S.IsOpenUnscathed ⟨z, h⟩ r Tm Tp ∧
          S.RmBoundedOn (S.openParabolicNbhd ⟨z, h⟩ r Tm Tp) C ∧
          S.sliceVolume z.time (S.sliceBall ⟨z, h⟩ r) =
            riemannianVolumeMeasure (𝓡 n) M (g z.time)
              (riemannianBallOf (g z.time) z.point.val r) := by
    intro L hLD hL
    subst L
    intro hI hIn hc z r Tm Tp C hr hcurv S
    let c := ricciFlowHeatKernelSupportPastRegularChart hD hl hf hK hT pole
    have he : c.toSpaceTime (z.point.val, z.time) = z := by cases z; rfl
    have hreg : z ∈ (P.flow.restrict hLD).regularPart :=
      he ▸ c.isRegularPoint (z.point.val, z.time) self_mem_nhdsWithin
    have he' : c.toRegularPartChart
        (z.point.val, ⟨z.time, z.time.2, self_mem_nhdsWithin⟩) = ⟨z, hreg⟩ :=
      Subtype.ext he
    refine ⟨hreg, ?_, ?_, ?_⟩
    · exact he' ▸ isOpenUnscathed_ricciFlowHeatKernelSupportPast
        hD hl hf hK hT pole hIn hc z.time z.point.val r Tm Tp hr
    · exact he' ▸ rmBoundedOn_openParabolicNbhd_ricciFlowHeatKernelSupportPast
        hD hl hf hK hT pole hIn hc z.time z.point.val r Tm Tp C hcurv
    · exact he' ▸ sliceVolume_ball_ricciFlowHeatKernelSupportPast
        hD hl hf hK hT pole hIn hc z.time z.point.val r
  exact hgen PR.times inter_subset_right (inter_eq_left.mpr inter_subset_left)
/-- Original curvature and entropy inputs imply the full finite-radius II9.24 conclusion. -/
theorem original_support_parabolic_limit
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
    {a T τ₀ R Y : ℝ} (A Tm δ : ℝ≥0) (hδ : 0 < δ) (hR : 0 < R)
    (hT : ∀ k, IsGreatest (D k).carrier T) (pole x : ∀ k, M k)
    (t : ∀ k, ↥((D k).carrier ∩ Iio T))
    (hslab : ∀ᶠ k in atTop, Icc a T ⊆ (D k).carrier)
    (hwait : a ≤ T - Tm - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a ≤ T - τ₀)
    (hN : ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (Q k).base.metric (K k) (T - τ₀) T (pole k))
    (hmem : ∀ᶠ k in atTop, ∃ hb : T - Tm ∈ (D k).carrier,
      (⟨⟨t k, (t k).2.1⟩, x k⟩ : (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).SpaceTime) ∈
        (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).parabolicNeighborhood
          ⟨⟨T, (hT k).1⟩, pole k⟩ A Tm 0 hb)
    {L : ℝ≥0∞}
    (hrlimit : Tendsto (fun k => curvatureRadius (Q k) (x k) (t k)) atTop (𝓝 L))
    (hRL : ENNReal.ofReal R < L)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf)
    (hfull : Pinf.IsFullyDefinedOn Iinf) (hiInf : Iinf.OrdConnected)
    (hleftInf : ∀ s ∈ Iinf, ∃ q ∈ Iinf, q < s)
    (hHInf : Pinf.flow.IsHConcentrated (bamlerHn n))
    (hTInf : IsGreatest Iinf T) (hsingle : Pinf.HasSingletonSlice T) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
      ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
        (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let src : ∀ k, (sources k).flow.SpaceTime := fun k =>
      (ricciFlowHeatKernelSupportRegularChart
      (hi k) (hleft k) (hf k) (hK k) (hT k) (pole k)).toSpaceTime (x k, t k)
    ∀ C : Correspondence.{u, v} (fun o => (P o).flow) Iinf,
      MetricFlowPair.ConvergesWithinOnCompacts P C ∅ →
      ∀ (xInf : Pinf.flow.SpaceTime) (htInf : (xInf.time : ℝ) < T),
        C.PointConvergesWithin (fun o => (extend (P := P) xInf src o).time)
          (fun o => (extend (P := P) xInf src o).point) ∅ →
        ∃ (tm : ∀ o, T ∈ (P o).times)
          (hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, tm o⟩)),
          let C' := C.insertPoint T subset_rfl hTInf.1 tm hsub
          let PR := fun o => (P o).restrict
            (inter_subset_left : domains o ∩ Iio T ⊆ domains o)
          let CR := MetricFlowPair.restrictIndexedCorrespondence P C' (Iio T)
          let x0 : (PR none).flow.SpaceTime :=
            ⟨⟨xInf.time, ⟨Pinf.subset xInf.time.2, htInf⟩, xInf.time.2⟩, xInf.point⟩
          ∃ (hI : ∀ o, (PR o).times.OrdConnected) (hIn : ∀ o, (PR o).times.Nontrivial)
            (hcompat : RegularPartsCompatible PR),
            Setting PR CR ∅ (bamlerHn n) ∧
            x0 ∈ smoothSet CR ∅ hI hIn hcompat ∧
                  ∃ h : x0 ∈ (PR none).flow.regularPart, ∃ Tstar ∈ Ioc 0 (R ^ (2 : ℕ)),
                    Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨x0, h⟩
                      R (R ^ (2 : ℕ))
                      Tstar ⊆ smoothSet CR ∅ hI hIn hcompat ∧
                    (regularSpacetime hI hIn hcompat none).IsOpenUnscathed ⟨x0, h⟩ R (R ^ (2 : ℕ))
                      Tstar ∧
                    (regularSpacetime hI hIn hcompat none).RmBoundedOn
                      ((regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨x0, h⟩ R (R ^ (2 :
                      ℕ)) Tstar) (R ^ (2 : ℕ))⁻¹ ∧
                    (Tstar < (R ^ (2 : ℕ)) → (∃ s ∈ (Iinf ∩ Iio T), (x0.time : ℝ) + Tstar < s) →
                      -- (a) no point of `P°(x_∞; R, -T⁻, T*)` survives until `t(x_∞) + T*`
                      (∀ z ∈ (regularSpacetime hI hIn hcompat none).openParabolicNbhd ⟨x0, h⟩ R (R ^
                      (2 : ℕ)) Tstar,
                        (x0.time : ℝ) + Tstar ∉ (regularSpacetime hI hIn hcompat none).survivalTimes
                      z) ∧
                      -- (b) the three sups over `B(x_∞, R')(t)` tend to `0` as `t ↗ t(x_∞) + T*`
                      ∀ R' < R,
                        (∀ xt : (PR none).flow.SpaceTime, (x0.time : ℝ) + Tstar < (xt.time : ℝ) →
                          (regularSpacetime hI hIn hcompat none).SupTendstoZero
                            ((regularSpacetime hI hIn hcompat none).sliceBall ⟨x0, h⟩ R')
                            ((x0.time : ℝ) + Tstar)
                            (fun z => (PR none).flow.regularPartHeatKernel xt z.1)) ∧
                        (∀ vInf : (PR none).flow.SpaceTime → ℝ,
                          IsChartDensityBefore (PR none).flow ((x0.time : ℝ) + Tstar)
                            ((PR none).conjugate.restrict (PR none).flow inter_subset_left) vInf →
                          (regularSpacetime hI hIn hcompat none).SupTendstoZero
                            ((regularSpacetime hI hIn hcompat none).sliceBall ⟨x0, h⟩ R')
                            ((x0.time : ℝ) + Tstar) (fun z => vInf z.1)) ∧
                        (∀ tstar : ℝ, (x0.time : ℝ) + Tstar < tstar →
                          ∀ (μ : ((PR none).flow.restrict (inter_subset_left :
                              (PR none).times ∩ Iio tstar ⊆ (PR none).times)).ConjugateHeatFlow)
                            (vt : (PR none).flow.SpaceTime → ℝ),
                            IsChartDensityBefore (PR none).flow tstar μ vt →
                            (regularSpacetime hI hIn hcompat none).SupTendstoZero
                              ((regularSpacetime hI hIn hcompat none).sliceBall ⟨x0, h⟩ R')
                              ((x0.time : ℝ) + Tstar) (fun z => vt z.1))) := by
  intro sources domains P src C hcompact xInf htInf hx
  obtain ⟨tm, hsub, hS, hpoints⟩ := original_terminal_support_setting hi hleft hf hK hT pole
    Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hcompact
  refine ⟨tm, hsub, ?_⟩
  intro C' PR CR x0
  have hret : ({T} : Set ℝ) ∩ Iio T = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro s ⟨rfl, hs⟩
    exact (lt_irrefl s) hs
  have hSR : Setting PR CR ∅ (bamlerHn n) := by
    simpa only [hret] using hS.restrictOpenPast T
  have htm : ∀ o, T ∈ domains o := by
    intro o
    cases o with
    | none => exact hTInf.1
    | some k => exact (hT k).1
  have hn : ∀ o, (PR o).times.Nonempty := by
    intro o
    obtain ⟨s, hs, hst⟩ := hS.leftOpen o T (htm o)
    exact ⟨s, ⟨hs, hst⟩, hS.fullyDefined o hs⟩
  let hI := hSR.ordConnected_times
  let hIn := fun o => hSR.nontrivial_times o (hn o)
  let hcompat := hSR.regularPartsCompatible'
  refine ⟨hI, hIn, hcompat, hSR, ?_⟩
  let xs : ∀ k, (PR (some k)).flow.SpaceTime := fun k =>
    ⟨⟨t k, (t k).2, (t k).2.1⟩, (src k).point⟩
  have hconv : CR.PointConvergesWithin
      (fun o => (extend (P := PR) x0 xs o).time)
      (fun o => (extend (P := PR) x0 xs o).point) ∅ := by
    have hh := (hpoints (fun o => (extend (P := P) xInf src o).time)
      (fun o => (extend (P := P) xInf src o).point) htInf.le).mpr hx
    have hg := (MetricFlowPair.restrictCorrespondence_pointConvergesWithin_iff_of_eventually_eq
      P C' T (extend (P := P) xInf src) {T} (extend (P := PR) x0 xs) rfl
      (Eventually.of_forall fun _ => rfl)).mpr hh
    simpa only [hret] using hg
  have htop : ∃ s ∈ Iinf ∩ Iio T, (x0.time : ℝ) < s := by
    obtain ⟨s, hxs, hsT⟩ := exists_between htInf
    exact ⟨s, ⟨hiInf.out (Pinf.subset xInf.time.2) hTInf.1 ⟨hxs.le, hsT.le⟩, hsT⟩, hxs⟩
  have hradius : ∀ᶠ k in atTop, ENNReal.ofReal R < curvatureRadius (Q k) (x k) (t k) :=
    hrlimit.eventually (eventually_gt_nhds hRL)
  let ρ := min (R / (2 * n)) (Real.sqrt δ)
  let B := waitingTransportNashBudget n Y (A / NNReal.sqrt δ) (Tm / δ)
  let α := noncollapseVolumeConstant n * Real.exp (-B) * ρ ^ n
  have hv := uniform_supportPast_ball_volume_of_original_parabolicNeighborhood
    Q hi hreg hleft hf hK A Tm δ hδ hR hT pole x t hslab hwait hτ hpast hN hmem hradius
  have hα : 0 < α := hv.1
  have hP : ∀ᶠ k in atTop, ∃ h : xs k ∈ (PR (some k)).flow.regularPart,
      (regularSpacetime hI hIn hcompat (some k)).IsOpenUnscathed
        ⟨xs k, h⟩ R (R ^ 2) (R ^ 2) ∧
      (regularSpacetime hI hIn hcompat (some k)).RmBoundedOn
        ((regularSpacetime hI hIn hcompat (some k)).openParabolicNbhd
          ⟨xs k, h⟩ R (R ^ 2) (R ^ 2)) (R ^ 2)⁻¹ ∧
      ENNReal.ofReal α ≤ regularBallVolume hI hIn hcompat (some k) (xs k) R := by
    filter_upwards [hv.2, hradius] with k hvk hrk
    have hcurv : ∀ s : ↥((D k).carrier ∩ Iio T),
        (s : ℝ) ∈ Ioo (((xs k).time : ℝ) - R ^ 2) ((xs k).time + R ^ 2) →
        ∀ y ∈ riemannianBallOf ((Q k).base.metric (xs k).time) (xs k).point.val R,
          curvDerivNorm 0 ((Q k).base.metric s) y ≤ (R ^ 2)⁻¹ := by
      intro s hs y hy
      change Real.sqrt (Tensor0SBundle.normSq0S ((Q k).base.metric s) y 4
        ((Q k).base.rm04 s y)) ≤ (R ^ 2)⁻¹
      have hb := isCurvatureRadius_of_lt (Q k) hR hrk
      simpa only [inv_pow] using hb.2 s s.2.1
        (abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) y hy
    obtain ⟨hr, hu, hRm, hevol⟩ := actualPairPastGeometry
      (hi k) (hleft k) (hf k) (hK k) (hT k) (pole k)
      (hI (some k)) (hIn (some k)) (hcompat (some k)) (xs k)
      R (R ^ 2) (R ^ 2) (R ^ 2)⁻¹ hR hcurv
    refine ⟨hr, hu, hRm, ?_⟩
    have hiC : ((D k).carrier ∩ Iio T).Nontrivial := by
      obtain ⟨s, hs, hst⟩ := hleft k T (hT k).1
      obtain ⟨q, hq, hqs⟩ := hleft k s hs
      exact ⟨q, ⟨hq, hqs.trans hst⟩, s, ⟨hs, hst⟩, hqs.ne⟩
    let F := (sources k).flow.restrict
      (inter_subset_left : (D k).carrier ∩ Iio T ⊆ (D k).carrier)
    have hcC : ∀ a b : F.RegularChart,
        a.toRegularPartChart.Compatible b.toRegularPartChart :=
      RegularChart.compatible_toRegularPartChart_of_transitionsTimeIndependent
        (IsHConcentrated.restrict _ (hS.hConcentrated (some k))
          (inter_subset_left : (D k).carrier ∩ Iio T ⊆ (D k).carrier)).transitionsTimeIndependent
    have hvol : ENNReal.ofReal α ≤
        riemannianVolumeMeasure (𝓡 n) (M k) ((Q k).base.metric (t k))
          (riemannianBallOf ((Q k).base.metric (t k)) (x k) R) :=
      (hvk hiC hcC).trans_eq (sliceVolume_ball_ricciFlowHeatKernelSupportPast
        (hi k) (hleft k) (hf k) (hK k) (hT k) (pole k) hiC hcC (t k) (x k) R)
    unfold regularBallVolume
    split_ifs with h
    · exact hvol.trans_eq hevol.symm
    · exact (h hr).elim
  exact thm924 hSR hI hIn hcompat x0 xs hconv htop R (R ^ 2) (R ^ 2) (R ^ 2)⁻¹ α
    hR (sq_pos_of_pos hR) (sq_pos_of_pos hR) hα hP

end Bamler.SmoothFlow

