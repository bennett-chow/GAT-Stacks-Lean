/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PStarSliceVolumeOriginalLimit
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessOriginalLimitLower
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessPStarContainment
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessSlice
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodLocalizedCover
import RicciFlow.Bamler.MetricFlow.ParabolicNeighborhoodSupport
import RicciFlow.Bamler.MetricFlow.TerminalSupportPoint

/-! # Finite covering and compact closure from actual original-flow bounds

The original sequence supplies uniform positive half-radius ball volume and
finite surrounding smooth P-star slice volume. Actual same-radius balls then
cover a prescribed regular slice set finitely. Its supplied larger unscathed
neighborhoods give compact full-radius ball closures in the original slice
topology. Approximation and those neighborhoods are the explicit inputs from
III `Lem_tdrrm_a` and `Lem_tdrrm_g`; no limiting curvature-radius function,
volume floor, finite-volume bound, stage or cover is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open RicciFlow.Geometry
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure

/-- Actual original-flow bounds give a finite radius-R cover and compact
closure in the original slice topology, with approximation and local smooth
unscathed geometry exposed as the inputs from the preceding paper clauses. -/
theorem exists_finite_sliceBall_cover_and_isCompact_closure_of_original_sequence
    {n : ℕ} [NeZero n] {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {D : ℕ → RealTimeInterval} (Q : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, (D k).carrier.OrdConnected)
    (hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hleft : ∀ k, ∀ s ∈ (D k).carrier, ∃ r ∈ (D k).carrier, r < s)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (Q k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (Q k).base.metric (D k).carrier (K k))
    {a₀ T t τ₀ Y : ℝ} (A₀ A₁ m₀ m₁ δ R : ℝ≥0)
    (hδ : 0 < δ) (hR : 0 < R) (hA : A₀ + R / 2 < A₁) (hm : m₀ < m₁)
    (hT : ∀ k, IsGreatest (D k).carrier T) (pole : ∀ k, M k)
    (hslab : ∀ᶠ k in atTop, Icc a₀ T ⊆ (D k).carrier)
    (hwait : a₀ ≤ T - m₁ - 2 * δ) (hτ : (δ : ℝ) ≤ τ₀) (hpast : a₀ ≤ T - τ₀)
    (hN : ∀ᶠ k in atTop,
      -Y ≤ pointedNashEntropy (Q k).base.metric (K k) (T - τ₀) T (pole k))
    (ht : T - m₀ ≤ t) (htt : t < T)
    {Iinf : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf) (hTInf : T ∈ Pinf.times)
    (pInf : Pinf.flow.Slice ⟨T, hTInf⟩) (hbase₁ : T - m₁ ∈ Pinf.times) :
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k))
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with | none => Pinf | some k => sources k
    let x : ∀ o, (P o).flow.SpaceTime := fun o => match o with
      | none => ⟨⟨T, hTInf⟩, pInf⟩
      | some k => ⟨⟨T, (hT k).1⟩,
          Classical.choice ((sources k).nonempty_slice ⟨T, (hT k).1⟩)⟩
    ∀ {J : Set ℝ} {H : ℝ≥0} (C : Correspondence.{u, v} (fun o => (P o).flow) Iinf)
      (hS : Setting P C J H),
      C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅ →
      let hb₀ : T - m₀ ∈ Pinf.times := (hS.ordConnected_times none).out hbase₁ hTInf
        ⟨sub_le_sub_left (by exact_mod_cast hm.le) T, sub_le_self _ m₀.coe_nonneg⟩
      let hI := hS.ordConnected_times
      let hIn := fun o => hS.nontrivial_times o ⟨_, (x o).time.2⟩
      let hc := hS.regularPartsCompatible'
      let 𝓢 := regularSpacetime (P := P) hI hIn hc
      ∀ S : Set Pinf.flow.regularPart,
        S ⊆ (𝓢 none).slice t →
        (∀ q ∈ S, q.val ∈ Pinf.flow.parabolicNeighborhood (x none) A₀ m₀ 0 hb₀) →
        (∀ q ∈ S, ∃ xs : ∀ k, (P (some k)).flow.SpaceTime,
          C.PointConvergesWithin (fun o => (extend q.val xs o).time)
            (fun o => (extend q.val xs o).point) J ∧
          ∀ᶠ k in atTop, ENNReal.ofReal (R : ℝ) <
            curvatureRadius (Q k) (xs k).point.val (xs k).time) →
        (∀ q ∈ S, ∃ τm τp : ℝ, 0 < τm ∧ 0 < τp ∧
          (𝓢 none).IsOpenUnscathed q (2 * (R : ℝ)) τm τp ∧
          Subtype.val '' (𝓢 none).openParabolicNbhd q (2 * (R : ℝ)) τm τp ⊆
            smoothSet C J hI hIn hc) →
        (∃ Z : Set Pinf.flow.regularPart, Z ⊆ S ∧ Z.Finite ∧
          S ⊆ ⋃ q ∈ Z, (𝓢 none).sliceBall q R) ∧
        IsCompact (closure (((↑) : (𝓢 none).slice t → Pinf.flow.regularPart) ⁻¹' S)) := by
  intro sources domains P x J H C hS hx hb₀ hI hIn hc 𝓢 S hSlice hmem happ hgeom
  have hd : (0 : ℝ) < δ := by exact_mod_cast hδ
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hmr : (m₀ : ℝ) < m₁ := by exact_mod_cast hm
  have hat : a₀ ≤ t := by linarith only [hwait, ht, hmr, hd]
  have hbuffer : a₀ ≤ T - ((m₁ : ℝ) + δ) := by linarith only [hwait, hd]
  let U : Set Pinf.flow.regularPart := {q | q.val ∈ smoothSet C J hI hIn hc ∧
    q.val ∈ Pinf.flow.parabolicNeighborhood (x none) (A₀ + R / 2) m₀ 0 hb₀}
  have hU : (𝓢 none).sliceVolume t U ≠ (∞ : ℝ≥0∞) :=
    (sliceVolume_smooth_parabolicNeighborhood_le_of_original_sequence
      Q hi hreg hleft hf hK hT pole hslab hA hm (by norm_num : (0 : ℝ≥0) < 1)
      hd hbuffer hat htt Pinf hTInf pInf hbase₁ C hS hx).2.ne
  obtain ⟨_, hlower⟩ := sliceVolume_ball_ge_uniform_of_original_sequence
    Q hi hreg hleft hf hK A₁ m₁ δ hδ (half_pos hr) hT pole hslab hwait hτ hpast hN
    Pinf (Pinf.subset hTInf)
  obtain ⟨hβ, hfloor⟩ := hlower C J hS hI hIn hc
  have hA01 : A₀ < A₁ := (le_add_of_nonneg_right (by positivity)).trans_lt hA
  have hsourceBase : ∀ᶠ k in atTop, T - m₁ ∈ (D k).carrier := by
    filter_upwards [hslab] with k hsk
    exact hsk ⟨by linarith only [hwait, hd], sub_le_self _ m₁.coe_nonneg⟩
  let β := noncollapseVolumeConstant n *
    Real.exp (-waitingTransportNashBudget n Y (A₁ / NNReal.sqrt δ) (m₁ / δ)) *
    (min (((R : ℝ) / 2 / 8) / (2 * n)) (Real.sqrt δ)) ^ n / (2 : ℝ) ^ ⌊(H : ℝ) / 4⌋₊
  have hmass : ∀ q ∈ S, ENNReal.ofReal β ≤
      (𝓢 none).sliceVolume t ((𝓢 none).sliceBall q ((R : ℝ) / 2)) := by
    intro q hq
    obtain ⟨xs, hconv, hradius⟩ := happ q hq
    have hconv₀ : C.PointConvergesWithin (fun o => (extend q.val xs o).time)
        (fun o => (extend q.val xs o).point) ∅ := by
      refine ⟨hconv.1, fun a b hab => ?_⟩
      exact (hconv.2 a b hab).mono_set (inter_subset_inter_left _ (empty_subset J))
    have hsupp := eventually_mem_parabolicNeighborhood_of_pointConverges_of_eventually_time_le
      (p₁ := 0) hS.converges (hI none) x (extend q.val xs) hx hconv₀ hA01 hm hb₀ hbase₁
      hsourceBase
      (Eventually.of_forall fun k => by
        simpa only [SmoothConvergence.extend, x, NNReal.coe_zero, add_zero] using
          (hT k).2 (xs k).time.2)
      (hmem q hq)
    have horig : ∀ᶠ k in atTop, ∃ hb : T - m₁ ∈ (D k).carrier,
        (⟨(xs k).time, (xs k).point.val⟩ :
          (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).SpaceTime) ∈
        (metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).parabolicNeighborhood
          ⟨⟨T, (hT k).1⟩, pole k⟩ A₁ m₁ 0 hb := by
      filter_upwards [hsupp] with k hk
      obtain ⟨hb, hk⟩ := hk
      refine ⟨hb, ?_⟩
      have hmapped := (MetricFlowPair.mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff
        ((metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (pole k)) (x (some k)) (xs k) A₁ m₁ 0 hb).mp hk
      have hpole : (x (some k)).point.val = pole k :=
        MetricFlowPair.ofConjugateHeatFlowSupport_terminal_val
          (F := metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)) (hT k) (pole k) _
      let G := metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
      exact (congrArg (fun z : M k =>
        (⟨(xs k).time, (xs k).point.val⟩ : G.SpaceTime) ∈
          G.parabolicNeighborhood ⟨⟨T, (hT k).1⟩, z⟩ A₁ m₁ 0 hb) hpole).mp hmapped
    obtain ⟨τm, τp, hmpos, hppos, hu, hsmooth⟩ := hgeom q hq
    have hqtime : (q.val.time : ℝ) = t := hSlice hq
    have htwo : 2 * ((R : ℝ) / 2) = (R : ℝ) := by ring
    have hv := hfloor q.val xs (hqtime ▸ htt) hconv
      (by simpa only [htwo] using hradius) horig q.2 τm τp hmpos hppos
      (hu.mono (by linarith : (R : ℝ) / 2 ≤ 2 * R) le_rfl)
      ((image_mono (RicciFlowSpacetime.openParabolicNbhd_mono
        (by linarith : (R : ℝ) / 2 ≤ 2 * R) le_rfl)).trans hsmooth)
    simpa only [hqtime] using hv
  have hsub : ∀ q ∈ S, (𝓢 none).sliceBall q ((R : ℝ) / 2) ⊆ U := by
    intro q hq z hz
    obtain ⟨τm, τp, hmpos, hppos, _, hsmooth⟩ := hgeom q hq
    have hzbig : z ∈ (𝓢 none).sliceBall q (2 * (R : ℝ)) :=
      (𝓢 none).sliceBall_mono q (by linarith) hz
    have hzt : (𝓢 none).time z = (𝓢 none).time q := hz.1
    have hzP : z ∈ (𝓢 none).openParabolicNbhd q (2 * (R : ℝ)) τm τp := by
      refine ⟨(𝓢 none).mem_parabolicNbhd.mpr
        ⟨z, hzbig, (𝓢 none).time z, ?_, (𝓢 none).survivesTo_self z⟩, ?_⟩
      · rw [hzt]
        exact ⟨sub_le_self _ hmpos.le, le_add_of_nonneg_right hppos.le⟩
      · change (𝓢 none).time z ∈ Ioo ((𝓢 none).time q - τm) ((𝓢 none).time q + τp)
        rw [hzt]
        exact ⟨sub_lt_self _ hmpos, lt_add_of_pos_right _ hppos⟩
    refine ⟨hsmooth (mem_image_of_mem Subtype.val hzP), ?_⟩
    exact Pinf.flow.regularPartSpacetime_sliceBall_subset_parabolicNeighborhood
      (hI none) (hIn none) (hc none) (x none) q A₀ m₀ 0 (R / 2) hb₀ (hmem q hq) hz
  have hcompact : ∀ q ∈ S, IsCompact (closure
      (((↑) : (𝓢 none).slice t → Pinf.flow.regularPart) ⁻¹' (𝓢 none).sliceBall q R)) := by
    intro q hq
    obtain ⟨τm, τp, _, _, hu, _⟩ := hgeom q hq
    have hqtime : (𝓢 none).time q = t := hSlice hq
    exact hqtime ▸ hu.1 R (by linarith : (R : ℝ) < 2 * R)
  exact ⟨(𝓢 none).exists_finite_sliceBall_cover_of_sliceVolume_lower_bound hr
      (ENNReal.ofReal_pos.mpr hβ) hSlice hU hmass hsub,
    (𝓢 none).isCompact_closure_slice_of_sliceVolume_lower_bound hr
      (ENNReal.ofReal_pos.mpr hβ) hSlice hU hmass hsub hcompact⟩

end RicciFlow.Bamler.Structure
