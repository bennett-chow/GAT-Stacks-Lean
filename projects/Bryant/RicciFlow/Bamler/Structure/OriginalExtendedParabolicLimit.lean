/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.OriginalParabolicLimit
import RicciFlow.Bamler.Spacetime.ParabolicCommonFuture
import RicciFlow.Bamler.Spacetime.ExtendedParabolicCurvature
/-! # Original-data full finite/infinite parabolic limits
One common positive future height retains all finite outputs together. The exact
extended ordinary neighborhood lies in the actual smooth convergence set, is
unscathed, has the limiting curvature bound, and satisfies all three II9.24
vanishing clauses under both endpoint guards. Original source preparation and
the terminal-pole restriction bridge remain separate tasks.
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
/-- Original inputs give the full finite/infinite ordinary parabolic limit,
with all endpoint clauses. -/
theorem original_support_extended_parabolic_limit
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
    {a T τ₀ Y : ℝ} (A Tm δ : ℝ≥0) (hδ : 0 < δ)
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
    (hL : 0 < L)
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
            (hc : RegularPartsCompatible PR),
            Setting P C' {T} (bamlerHn n) ∧ Setting PR CR ∅ (bamlerHn n) ∧
            x0 ∈ smoothSet CR ∅ hI hIn hc ∧
            ∃ h : x0 ∈ (PR none).flow.regularPart,
              ∃ Tstar ∈ Ioc 0 (T - xInf.time), ENNReal.ofReal Tstar ≤ L ^ (2 : ℕ) ∧
                let S := regularSpacetime hI hIn hc none
                Subtype.val '' S.extendedOpenParabolicNbhd ⟨x0, h⟩ L Tstar ⊆
                  smoothSet CR ∅ hI hIn hc ∧
                S.IsExtendedOpenUnscathed ⟨x0, h⟩ L Tstar ∧
                S.RmBoundedOn (S.extendedOpenParabolicNbhd ⟨x0, h⟩ L Tstar)
                  ((L ^ (2 : ℕ))⁻¹).toReal ∧
                (ENNReal.ofReal Tstar < L ^ (2 : ℕ) → (x0.time : ℝ) + Tstar < T →
                  (∀ z ∈ S.extendedOpenParabolicNbhd ⟨x0, h⟩ L Tstar,
                    (x0.time : ℝ) + Tstar ∉ S.survivalTimes z) ∧
                  ∀ R' : ℝ, ENNReal.ofReal R' < L →
                    (∀ xt : (PR none).flow.SpaceTime, (x0.time : ℝ) + Tstar < (xt.time : ℝ) →
                      S.SupTendstoZero
                        (S.sliceBall ⟨x0, h⟩ R')
                        ((x0.time : ℝ) + Tstar)
                        (fun z => (PR none).flow.regularPartHeatKernel xt z.1)) ∧
                    (∀ vInf : (PR none).flow.SpaceTime → ℝ,
                      IsChartDensityBefore (PR none).flow ((x0.time : ℝ) + Tstar)
                        ((PR none).conjugate.restrict (PR none).flow inter_subset_left) vInf →
                      S.SupTendstoZero
                        (S.sliceBall ⟨x0, h⟩ R')
                        ((x0.time : ℝ) + Tstar) (fun z => vInf z.1)) ∧
                    (∀ tstar : ℝ, (x0.time : ℝ) + Tstar < tstar →
                      ∀ (μ : ((PR none).flow.restrict (inter_subset_left :
                          (PR none).times ∩ Iio tstar ⊆ (PR none).times)).ConjugateHeatFlow)
                        (vt : (PR none).flow.SpaceTime → ℝ),
                        IsChartDensityBefore (PR none).flow tstar μ vt →
                        S.SupTendstoZero
                          (S.sliceBall ⟨x0, h⟩ R')
                          ((x0.time : ℝ) + Tstar) (fun z => vt z.1))) := by
  intro sources domains P src C hcompact xInf htInf hx
  obtain ⟨r₀, _, hr₀, hr₀L⟩ := ENNReal.lt_iff_exists_real_btwn.mp hL
  obtain ⟨tm, hsub, hI, hIn, hc, hSR, hxsm, hr, _⟩ :=
    original_support_parabolic_limit Q hi hreg hleft hf hK A Tm δ hδ
      (ENNReal.ofReal_pos.mp hr₀) hT pole x t hslab hwait hτ hpast hN hmem hrlimit hr₀L
      Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hcompact xInf htInf hx
  refine ⟨tm, hsub, ?_⟩
  intro C' PR CR x0
  have hS : Setting P C' {T} (bamlerHn n) := by
    obtain ⟨_, _, hS, _⟩ := original_terminal_support_setting hi hleft hf hK hT pole Pinf
      hfull hiInf hleftInf hHInf hTInf hsingle C hcompact
    exact hS
  refine ⟨hI, hIn, hc, hS, hSR, hxsm, hr, ?_⟩
  let S := regularSpacetime hI hIn hc none
  let R := {r : ℝ // 0 < r ∧ ENNReal.ofReal r < L}
  have hadmit : Ioo (S.time ⟨x0, hr⟩) T ⊆ (PR none).times := by
    intro s hs
    have hsI := hiInf.out (Pinf.subset xInf.time.2) hTInf.1 ⟨hs.1.le, hs.2.le⟩
    exact ⟨⟨hsI, hs.2⟩, hfull hsI⟩
  have later (q : ℝ) (hq : 0 < q) (hqT : S.time ⟨x0, hr⟩ + q < T) :
      ∃ s ∈ Iinf ∩ Iio T, (x0.time : ℝ) + q < s := by
    obtain ⟨s, hqs, hsT⟩ := exists_between hqT
    exact ⟨s, (hadmit ⟨by linarith, hsT⟩).1, hqs⟩
  let Payload (q r : ℝ) : Prop :=
    (∀ z ∈ S.openParabolicNbhd ⟨x0, hr⟩ r (r ^ (2 : ℕ)) q,
      (x0.time : ℝ) + q ∉ S.survivalTimes z) ∧
    ∀ R' < r,
      (∀ xt : (PR none).flow.SpaceTime, (x0.time : ℝ) + q < (xt.time : ℝ) →
        S.SupTendstoZero
          (S.sliceBall ⟨x0, hr⟩ R')
          ((x0.time : ℝ) + q)
          (fun z => (PR none).flow.regularPartHeatKernel xt z.1)) ∧
      (∀ vInf : (PR none).flow.SpaceTime → ℝ,
        IsChartDensityBefore (PR none).flow ((x0.time : ℝ) + q)
          ((PR none).conjugate.restrict (PR none).flow inter_subset_left) vInf →
        S.SupTendstoZero
          (S.sliceBall ⟨x0, hr⟩ R')
          ((x0.time : ℝ) + q) (fun z => vInf z.1)) ∧
      (∀ tstar : ℝ, (x0.time : ℝ) + q < tstar →
        ∀ (μ : ((PR none).flow.restrict (inter_subset_left :
            (PR none).times ∩ Iio tstar ⊆ (PR none).times)).ConjugateHeatFlow)
          (vt : (PR none).flow.SpaceTime → ℝ),
          IsChartDensityBefore (PR none).flow tstar μ vt →
          S.SupTendstoZero
            (S.sliceBall ⟨x0, hr⟩ R')
            ((x0.time : ℝ) + q) (fun z => vt z.1))
  have hall (r : R) : ∃ q ∈ Ioc 0 (r.val ^ 2),
      (Subtype.val '' S.openParabolicNbhd ⟨x0, hr⟩ r.val (r.val ^ 2) q ⊆
        smoothSet CR ∅ hI hIn hc) ∧
      S.IsOpenUnscathed ⟨x0, hr⟩ r.val (r.val ^ 2) q ∧
      S.RmBoundedOn (S.openParabolicNbhd ⟨x0, hr⟩ r.val (r.val ^ 2) q) ((r.val ^ 2)⁻¹) ∧
      (q < r.val ^ 2 → (x0.time : ℝ) + q < T → Payload q r.val) := by
    obtain ⟨_, _, _, _, _, _, _, _, q, hq, hs, hu, hRm, hd⟩ :=
      original_support_parabolic_limit Q hi hreg hleft hf hK A Tm δ hδ r.2.1
        hT pole x t hslab hwait hτ hpast hN hmem hrlimit r.2.2
        Pinf hfull hiInf hleftInf hHInf hTInf hsingle C hcompact xInf htInf hx
    exact ⟨q, hq, hs, hu, hRm, fun hlt hend => hd hlt (later q hq.1 hend)⟩
  choose height hheight hsmooth hunscathed hcurv hdeath using hall
  have hg := RicciFlowSpacetime.common_future_of_guarded_parabolic_limits
    hL htInf (fun _ hs => hs.1.2) hadmit height hheight hunscathed
    (fun r hlt hend => (hdeath r hlt hend).1)
  let Tstar := sSup (range (fun r => min (height r) (T - S.time ⟨x0, hr⟩)))
  have hnorm (r : R) :
      (Subtype.val '' S.openParabolicNbhd ⟨x0, hr⟩ r.val (r.val ^ 2)
        (min (r.val ^ 2) Tstar) ⊆ smoothSet CR ∅ hI hIn hc) ∧
      S.IsOpenUnscathed ⟨x0, hr⟩ r.val (r.val ^ 2) (min (r.val ^ 2) Tstar) ∧
      S.RmBoundedOn (S.openParabolicNbhd ⟨x0, hr⟩ r.val (r.val ^ 2)
        (min (r.val ^ 2) Tstar)) ((r.val ^ 2)⁻¹) := by
    refine ⟨?_, (hg.2.2 r).2.2.1, ?_⟩
    · rw [(hg.2.2 r).2.1]; exact hsmooth r
    · rw [(hg.2.2 r).2.1]; exact hcurv r
  have hstable (r : R) (hlt : Tstar < r.val ^ 2)
      (hend : (x0.time : ℝ) + Tstar < T) : Payload Tstar r.val := by
    have hmin : min (height r) (T - S.time ⟨x0, hr⟩) = Tstar :=
      (hg.2.2 r).1.trans (min_eq_right hlt.le)
    have he : height r = Tstar := by
      rcases le_total (height r) (T - S.time ⟨x0, hr⟩) with h | h
      · simpa only [min_eq_left h] using hmin
      · rw [min_eq_right h] at hmin
        exfalso
        change T - (x0.time : ℝ) = Tstar at hmin
        linarith
    have hh := hdeath r (he.trans_lt hlt) (by simpa only [he] using hend)
    simpa only [he] using hh
  refine ⟨Tstar, hg.1, hg.2.1, ?_⟩
  refine ⟨?_, S.isExtendedOpenUnscathed_of_normalized ⟨x0, hr⟩ hL hg.1.1 hg.2.1
    (fun r hr' hrL => (hnorm ⟨r, hr', hrL⟩).2.1),
    S.rmBoundedOn_extendedOpenParabolicNbhd ⟨x0, hr⟩ hL hg.1.1 hg.2.1
      (fun r hr' hrL => (hnorm ⟨r, hr', hrL⟩).2.2), ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact S.extendedOpenParabolicNbhd_subset_of_normalized ⟨x0, hr⟩ hL hg.1.1 hg.2.1
      (fun r hr' hrL w hw => (hnorm ⟨r, hr', hrL⟩).1 ⟨w, hw, rfl⟩) hz
  · intro hstrict hend
    refine ⟨S.not_survives_of_extendedOpenParabolicNbhd ⟨x0, hr⟩ hL hg.1.1 hstrict
      (fun r hr' hrL hlt => (hstable ⟨r, hr', hrL⟩ hlt hend).1), ?_⟩
    intro R' hR'
    refine ⟨?_, ?_, ?_⟩
    · intro xt hxt
      exact S.supTendstoZero_of_stabilized_radii ⟨x0, hr⟩ hL hstrict
        (fun z => (PR none).flow.regularPartHeatKernel xt z.1)
        (fun r hr' hrL hlt s hs => ((hstable ⟨r, hr', hrL⟩ hlt hend).2 s hs).1 xt hxt) hR'
    · intro vInf hv
      exact S.supTendstoZero_of_stabilized_radii ⟨x0, hr⟩ hL hstrict (fun z => vInf z.1)
        (fun r hr' hrL hlt s hs => ((hstable ⟨r, hr', hrL⟩ hlt hend).2 s hs).2.1 vInf hv) hR'
    · intro tstar htstar μ vt hvt
      exact S.supTendstoZero_of_stabilized_radii ⟨x0, hr⟩ hL hstrict (fun z => vt z.1)
        (fun r hr' hrL hlt s hs =>
          ((hstable ⟨r, hr', hrL⟩ hlt hend).2 s hs).2.2 tstar htstar μ vt hvt) hR'
end Bamler.SmoothFlow
