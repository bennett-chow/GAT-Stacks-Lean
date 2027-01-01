/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRebasedIntegerPair
import RicciFlow.VolumeDichotomy.ClosedWindowConvergence
import RicciFlow.VolumeDichotomy.CMZInteriorRescaling

/-! # A closed integer-depth presentation of a fixed based rescaling

Starting with convergence of the true based rows, we choose one increasing
closed-source subsequence. Its k-th member contains the entire k-th
normalized window. The actual source entropy is carried through this same
choice at every pole, with its lower bound independent of the scale.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Present a specified based rescaling by ordinary closed Ricci flows on
the existing integer-depth slabs. There is one entropy floor L for all
scales admitting the same original all-poles bound. -/
theorem exists_rebasedClosedPresentation_of_native_convergence
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hN : P.AllPoleNashLower L) {b : ℝ} (hb : b < h)
    (hmem : ∀ i, b ∈ (closedPoleSlab (P.depth i) h hh).carrier)
    (z : ∀ i, (closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i)
      (P.pole i)).flow.Slice ⟨b, hmem i⟩)
    (c : ℝ≥0) [NeZero c] (T : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    let X := fun i => (closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i)
      (P.pole i)).flow.rescaledPointedPair ⟨b, hmem i⟩ (z i) c
    ∀ {A : Set ℝ} (C : Correspondence.{u,v} (fun o => (varyingFamily X T o).flow) A),
      ConvergesWithinOnCompacts (varyingFamily X T) C ∅ →
        Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L T) := by
  intro X A C hC
  let w := fun k => (closedPoleSlab k 0 (le_refl 0)).carrier
  let clk := fun s : ℝ => b+s/(c:ℝ)^2
  have hc := sq_scale_pos (c := c)
  have hd := (tendsto_natCast_atTop_atTop.comp P.depth_tendsto :
    Tendsto (fun i => (P.depth i : ℝ)) atTop atTop)
  have hevent (k : ℕ) : ∀ᶠ i in atTop, MapsTo clk (w k)
      (closedPoleSlab (P.depth i) h hh).carrier ∧
      ∀ s ∈ (closedPoleSlab (P.depth i) h hh).carrier,
        ∀ t ∈ (closedPoleSlab (P.depth i) h hh).carrier, s < t → ∀ x : N,
          L ≤ pointedNashEntropy (P.metric i)
            (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
              (P.ricciFlow i).locallySmooth)
            s t x := by
    filter_upwards [hN,hd.eventually (eventually_gt_atTop (-(clk (-((k:ℝ)+1)))))] with i hi hdepth
    refine ⟨?_,hi⟩
    intro s hs
    have hlow := div_le_div_of_nonneg_right hs.1 hc.le
    have hhigh := div_nonpos_of_nonpos_of_nonneg hs.2 hc.le
    change -((P.depth i:ℝ)+1) ≤ b+s/(c:ℝ)^2 ∧ b+s/(c:ℝ)^2 ≤ h
    change -(b + -((k : ℝ)+1)/(c : ℝ)^2) < (P.depth i : ℝ) at hdepth
    constructor <;> linarith
  obtain ⟨σ,hσ,hdata⟩ := extraction_forall_of_eventually hevent
  let G := fun k => rescaledMetricFamily (P.metric (σ k)) ((c:ℝ)^2) hc b
  let hG := fun k => closed_rescaled_ricciFlowOn (P.metric (σ k)) (P.ricciFlow (σ k))
    ((c:ℝ)^2) hc b k (hdata k).1
  let pole := fun k => (z (σ k)).val
  let rows := fun k => closedPoleHeatPair (le_refl 0) k (G k) (hG k) (pole k)
  let incl := fun k => rebasedClosed_integerWindow_subset hh (P.depth (σ k)) (P.metric (σ k))
    (P.ricciFlow (σ k)) (P.pole (σ k)) ⟨b, hmem (σ k)⟩ c k (hdata k).1
  let equiv := fun k => rebasedClosed_integerPairIsometry hh (P.depth (σ k)) (P.metric (σ k))
    (P.ricciFlow (σ k)) (P.pole (σ k)) ⟨b, hmem (σ k)⟩ (z (σ k)) c k (hdata k).1 hb
  obtain ⟨D,_,_,_,hD⟩ := exists_closed_window_convergence_of_isometric_rows X T ordConnected_Iic
    C hC σ hσ.tendsto_atTop incl rows equiv eventually_Icc_subset_zero_integer_window
  refine ⟨{
    depth := id
    depth_tendsto := tendsto_id
    metric := G
    ricciFlow := hG
    pole := pole
    comparison := D
    converges := hD
    entropy := Eventually.of_forall (fun k => ?_) }⟩
  simpa only [zero_sub,neg_one_mul] using closed_rescaled_kernel_nash_unit_lower
    (P.metric (σ k)) (P.ricciFlow (σ k)) (hdata k).2 ((c:ℝ)^2) hc b k
    (hdata k).1 (pole k)

end RicciFlow.VolumeDichotomy
