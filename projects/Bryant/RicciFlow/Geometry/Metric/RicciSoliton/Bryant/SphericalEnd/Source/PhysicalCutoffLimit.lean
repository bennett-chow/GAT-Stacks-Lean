/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartCutoff
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalLocalSmoothOverlap
import RicciFlow.Analysis.Calculus.MapConvergence.EventualComposition

/-! # Chartwise smooth convergence of compact functions on the closed source -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence Bamler.MetricFlowPair
open scoped Manifold Topology ContDiff NNReal
namespace BryantBlueprint.PhysicalSourceSlabs
universe u v
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
  {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} (B : PhysicalSourceSlabs R)
  {ρ : ℕ → ℕ} {A J : Set ℝ} {H : ℝ≥0}
  {C : Correspondence.{u, v} (fun o => (B.subsequencePairs ρ o).flow) A}
  (K L : ConvergenceChart (B.subsequencePairs ρ) C J) [Nonempty K.lim.Carrier]

/-- The regular limit function in the whole metric slice, extended by zero off
the chart image just like its finite-stage counterparts. -/
def chartPushforwardLimit {t : ℝ} (ht : t ∈ K.lim.times) (f : K.lim.Carrier → ℝ) :
    (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, K.lim.times_subset ht⟩ → ℝ :=
  (range (K.lim.slice ⟨t, ht⟩)).indicator (f ∘ Function.invFun (K.lim.slice ⟨t, ht⟩))

theorem chartPushforwardLimit_slice {t : ℝ} (ht : t ∈ K.lim.times) (f : K.lim.Carrier → ℝ)
    (q : K.lim.Carrier) :
    B.chartPushforwardLimit K ht f (K.lim.slice ⟨t, ht⟩ q) = f q := by
  rw [chartPushforwardLimit, indicator_of_mem (mem_range_self q)]
  exact congrArg f (Function.leftInverse_invFun (K.lim.injective_slice _) q)

theorem chartPushforwardLimit_zero_of_notMem {t : ℝ} (ht : t ∈ K.lim.times)
    (f : K.lim.Carrier → ℝ)
    {q : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨t, K.lim.times_subset ht⟩}
    (hq : q ∉ K.lim.slice ⟨t, ht⟩ '' tsupport f) : B.chartPushforwardLimit K ht f q = 0 := by
  by_cases hr : q ∈ range (K.lim.slice ⟨t, ht⟩)
  · obtain ⟨p, rfl⟩ := hr
    rw [chartPushforwardLimit_slice]
    exact image_eq_zero_of_notMem_tsupport fun hp => hq (mem_image_of_mem _ hp)
  · exact indicator_of_notMem hr _

/-- Compact smooth chart data pushed to the actual physical manifolds converge
smoothly to their zero-extended limit in local coordinates about *every* marked
regular point, including points outside their original chart. -/
theorem exists_local_chartPushforward_limit (hS : Setting (B.subsequencePairs ρ) C J H)
    {r : ℕ → ℝ} {t : ℝ} (hr : Tendsto r atTop (𝓝 t))
    (hK : t ∈ interior K.lim.times) (hL : t ∈ interior L.lim.times)
    (f : K.lim.Carrier → ℝ) (hf : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f)
    (p : L.lim.Carrier) :
    ∃ (m : ℕ) (a : PartialDiffeomorph (𝓡 m) (𝓡 L.lim.dim) (Euc m) L.lim.Carrier ∞)
      (x : Euc m) (U : Set (Euc m)), IsOpen U ∧ x ∈ U ∧ U ⊆ a.source ∧ a x = p ∧
      let G := fun n => B.chartPushforwardAt K n (r n) f ∘ B.chartPointAt L n (r n) ∘ a
      let g := B.chartPushforwardLimit K (interior_subset hK) f ∘
        L.lim.slice ⟨t, interior_subset hL⟩ ∘ a
      MapCInfConvergenceOnCompacts U G g ∧ ContDiffOn ℝ ∞ g U ∧
        ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (G n) U := by
  classical
  let k := K.lim.slice ⟨t, interior_subset hK⟩
  let l := L.lim.slice ⟨t, interior_subset hL⟩
  by_cases hp : l p ∈ k '' tsupport f
  · obtain ⟨q, _, hq⟩ := hp
    have hpq : L.lim.toSpaceTime (p, ⟨t, interior_subset hL⟩) =
        K.lim.toSpaceTime (q, ⟨t, interior_subset hK⟩) := congrArg (SpaceTime.mk _) hq.symm
    obtain ⟨a, b, x, y, U, τ, hU, hx, hUa, ha, _, _, hm, hd, he, hc, hs⟩ :=
      B.exists_local_smooth_physicalTransition L K hr hL hK hpq
    let b₀ := f ∘ b
    have hbc : ContDiffOn ℝ ∞ b₀ b.source :=
      contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn b.contMDiffOn_toFun)
    have hh := MapCInfConvergenceOnCompacts.comp_fixed_eventually hU b.open_source hc hd hm
      (hs.mono fun n hn => ⟨hn.1, hn.2.1⟩) b₀ hbc
    let φ (n : ℕ) := b.symm ∘ B.physicalTransition L K n (r n) ∘ a
    let G (n : ℕ) := B.chartPushforwardAt K n (r n) f ∘ B.chartPointAt L n (r n) ∘ a
    let g := B.chartPushforwardLimit K (interior_subset hK) f ∘ l ∘ a
    have hev : ∀ᶠ n in atTop, EqOn (G n) (b₀ ∘ φ n) U := by
      filter_upwards [hs, B.eventually_chartPushforwardAt_smooth K hr hK f hf hfc] with n hn hcut
      intro z hz
      change B.chartPushforwardAt K n (r n) f (B.chartPointAt L n (r n) (a z)) = f (b (φ n z))
      rw [← hn.2.2 z hz]
      exact hcut.2.2 _
    have heq : EqOn g (b₀ ∘ τ) U := by
      intro z hz
      have he' := (L.lim.eq_slice_of_toSpaceTime_eq (t := ⟨t, interior_subset hL⟩)
        (y := k (b (τ z))) (he z hz)).2
      change B.chartPushforwardLimit K (interior_subset hK) f (l (a z)) = _
      change l (a z) = k (b (τ z)) at he'
      rw [he']
      exact B.chartPushforwardLimit_slice K _ _ _
    refine ⟨_, a, x, U, hU, hx, hUa, ha, hh.congr_eventually hU hev heq,
      (hbc.comp hd hm).congr heq, ?_⟩
    filter_upwards [hs, hev] with n hn heq'
    exact (hbc.comp hn.1 hn.2.1).congr heq'
  · obtain ⟨W, hW, hpW, he⟩ := B.eventually_chartPushforwardAt_zero_neighborhood K L hS
      hr hK hL f hf hfc p hp
    let a := (extChartAtPartialDiffeomorph (𝓡 L.lim.dim) ∞ p).symm
    let x := a.symm p
    have hpa : p ∈ a.target := mem_extChartAt_source p
    have hx : x ∈ a.source := a.map_target hpa
    have ha : a x = p := a.right_inv hpa
    have hopen := (hfc.image (K.lim.continuous_slice_of_lipschitz ⟨t, interior_subset hK⟩)).isClosed
    let V := W ∩ l ⁻¹' (k '' tsupport f)ᶜ
    have hV : IsOpen V := hW.inter (hopen.isOpen_compl.preimage
      (L.lim.continuous_slice_of_lipschitz ⟨t, interior_subset hL⟩))
    let U := a.source ∩ a ⁻¹' V
    have hU : IsOpen U := a.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage a.open_source hV
    have hstage := he.mono fun n hn z (hz : z ∈ U) => hn hz.2.1
    have hlim (z : Euc L.lim.dim) (hz : z ∈ U) :=
      B.chartPushforwardLimit_zero_of_notMem K (interior_subset hK) f hz.2.2
    refine ⟨_, a, x, U, hU, ⟨hx, by change a x ∈ V; rw [ha]; exact ⟨hpW, hp⟩⟩,
      inter_subset_left, ha, ?_, ?_, ?_⟩
    · exact (mapCInfConvergence_const (0 : Euc L.lim.dim → ℝ)).congr_eventually hU hstage hlim
    · exact contDiffOn_const.congr hlim
    · exact hstage.mono fun n hn => contDiffOn_const.congr hn

end BryantBlueprint.PhysicalSourceSlabs
