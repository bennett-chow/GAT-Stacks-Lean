/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.PhysicalChartSeparation
import RicciFlow.Geometry.Manifold.CompactTestTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.LocalDiffeomorphPartial

/-! # Transporting compact smooth functions to physical chart images -/
noncomputable section
open Set Filter MeasureTheory Topology Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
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
  (K : ConvergenceChart (B.subsequencePairs ρ) C J) [Nonempty K.lim.Carrier]

/-- Push a chart function to the physical slice by zero extension from the
actual chart image. -/
def chartPushforwardAt (n : ℕ) (r : ℝ) (f : K.lim.Carrier → ℝ) : S.Space → ℝ :=
  (range (B.chartPointAt K n r)).indicator (f ∘ Function.invFun (B.chartPointAt K n r))

/-- The compactly supported smooth pushforward is eventually smooth on the
entire closed source, with its support controlled by the original compact support. -/
theorem eventually_chartPushforwardAt_smooth {r : ℕ → ℝ} {t : ℝ} (hr : Tendsto r atTop (𝓝 t))
    (hK : t ∈ interior K.lim.times) (f : K.lim.Carrier → ℝ)
    (hf : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f) (hfc : HasCompactSupport f) :
    ∀ᶠ n in atTop, let P := B.chartPointAt K n (r n)
      let φ := B.chartPushforwardAt K n (r n) f
      ContMDiff (𝓡 4) 𝓘(ℝ) ∞ φ ∧ tsupport φ ⊆ P '' tsupport f ∧ ∀ p, φ (P p) = f p := by
  classical
  filter_upwards [B.eventually_chartPointAt_pullMetric K hK hr (Classical.arbitrary K.lim.Carrier)]
    with n hn
  let P := B.chartPointAt K n (r n)
  let e := partialDiffeomorphOfInjectiveLocalDiffeomorph P hn.2.choose hn.1
  have het : e.target = range P := partialDiffeomorphOfInjectiveLocalDiffeomorph_target ..
  have hfun : B.chartPushforwardAt K n (r n) f = e.target.indicator (fun y => f (e.symm y)) := by
    funext y
    change (range P).indicator _ y = _
    rw [het]
    by_cases h : y ∈ range P
    · obtain ⟨p, rfl⟩ := h
      rw [indicator_of_mem (mem_range_self p), indicator_of_mem (mem_range_self p)]
      change f (Function.invFun P (P p)) = f (e.symm (e p))
      exact congrArg f ((Function.leftInverse_invFun hn.1 p).trans (e.left_inv (mem_univ p)).symm)
    · simp only [indicator_of_notMem h]
  have hh := RicciFlow.Geometry.Manifold.compact_smooth_test_transport e f hf hfc
    (by rw [partialDiffeomorphOfInjectiveLocalDiffeomorph_source]; exact subset_univ _)
  dsimp only
  rw [hfun]
  exact ⟨hh.1, hh.2.2.1, fun p => hh.2.2.2.1 p (mem_univ p)⟩

/-- If a marked point in another chart avoids the limiting support, the entire
physical pushforward vanishes on a fixed neighborhood of that point eventually. -/
theorem eventually_chartPushforwardAt_zero_neighborhood
    (L : ConvergenceChart (B.subsequencePairs ρ) C J) (hS : Setting (B.subsequencePairs ρ) C J H)
    {r : ℕ → ℝ} {t : ℝ} (hr : Tendsto r atTop (𝓝 t))
    (hK : t ∈ interior K.lim.times) (hL : t ∈ interior L.lim.times)
    (f : K.lim.Carrier → ℝ) (hf : ContMDiff (𝓡 K.lim.dim) 𝓘(ℝ) ∞ f)
    (hfc : HasCompactSupport f) (p : L.lim.Carrier)
    (hp : L.lim.slice ⟨t, interior_subset hL⟩ p ∉
      K.lim.slice ⟨t, interior_subset hK⟩ '' tsupport f) :
    ∃ U : Set L.lim.Carrier, IsOpen U ∧ p ∈ U ∧
      ∀ᶠ n in atTop, EqOn ((B.chartPushforwardAt K n (r n) f) ∘ B.chartPointAt L n (r n)) 0 U := by
  let : LocallyCompactSpace L.lim.Carrier :=
    ChartedSpace.locallyCompactSpace (Euc L.lim.dim) L.lim.Carrier
  have hclosed := (hfc.image (K.lim.continuous_slice_of_lipschitz ⟨t, interior_subset hK⟩)).isClosed
  obtain ⟨T, hT, hpT, hdis⟩ := exists_compact_subset
    (hclosed.isOpen_compl.preimage (L.lim.continuous_slice_of_lipschitz ⟨t, interior_subset hL⟩)) hp
  have hsep := B.eventually_disjoint_physical_chart_cores L K hS hr hL hK hT hfc
    (Set.disjoint_left.mpr fun _ ⟨z, hz, heq⟩ hm => hdis hz (heq ▸ hm))
  refine ⟨interior T, isOpen_interior, hpT, ?_⟩
  filter_upwards [hsep, B.eventually_chartPushforwardAt_smooth K hr hK f hf hfc] with n hd hc
  intro z hz
  change B.chartPushforwardAt K n (r n) f (B.chartPointAt L n (r n) z) = 0
  apply image_eq_zero_of_notMem_tsupport
  exact fun h => Set.disjoint_left.mp hd (mem_image_of_mem _ (interior_subset hz)) (hc.2.1 h)

end BryantBlueprint.PhysicalSourceSlabs
