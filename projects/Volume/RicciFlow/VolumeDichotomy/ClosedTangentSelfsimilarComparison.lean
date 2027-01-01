/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarScales
import RicciFlow.VolumeDichotomy.ClosedRebasedNativeConvergence

/-! # Almost-selfsimilar closed rows comparing to the given interior pole

Choose the presenting poles once. The entropy counting argument then selects
a good scale and infinitely many rows at that scale. Restricting the original
comparison to those same rows preserves the based convergence.
-/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal

universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)

/-- The point in the limit determines the source poles before any test or
scale. All later based comparisons and almost-selfsimilarity tests use those
poles, the same original closed metrics, and their genuine heat kernels. -/
theorem exists_interior_selfsimilar_comparison_rows (hN : P.AllPoleNashLower L)
    (hH : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (b : Q.times) (z : Q.flow.Slice b) (hb : (b : ℝ) < h)
    (hmem : ∀ i, (b : ℝ) ∈ (closedPoleSlab (P.depth i) h hh).carrier) :
    let A := fun i => closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i) (P.pole i)
    ∃ x : ∀ i, (A i).flow.Slice ⟨b, hmem i⟩, ∀ {σ : ℝ}, σ ∈ Ioo (0 : ℝ) 1 →
      ∀ (ε : ℕ → ℝ), (∀ n, ε n ∈ Ioo (0 : ℝ) 1) →
      ∃ e : ℕ → ℕ, StrictMono e ∧ ∃ row : ℕ → ℕ → ℕ, (∀ n, StrictMono (row n)) ∧
        (∀ n k, P.rowAlmostSelfsimilar (row n k) b (x (row n k)).val (ε n) (σ ^ e n)) ∧
        ∀ n (c : ℝ≥0) [NeZero c],
          let R := fun k => (A (row n k)).flow.rescaledPointedPair
            ⟨b, hmem (row n k)⟩ (x (row n k)) c
          let T := normalizedPastPair Q b z c
          ∃ C : Correspondence.{u,u} (fun o => (varyingFamily R T o).flow) (Iic 0),
            ConvergesWithinOnCompacts (varyingFamily R T) C ∅ := by
  intro A
  obtain ⟨x, hconv⟩ := exists_rebasedClosed_convergent_poles P hH b z hmem
  refine ⟨x, ?_⟩
  intro σ hσ ε hε
  have hd : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hanch : ∀ᶠ i in atTop, -(-L) ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (P.metric i)
      (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc (P.ricciFlow i).locallySmooth)
      (b - 1) b (x i).val := by
    filter_upwards [hN, hd.eventually (eventually_ge_atTop (-(b : ℝ)))] with i hi hdepth
    have hleft : (b : ℝ)-1 ∈ (closedPoleSlab (P.depth i) h hh).carrier := by
      change -((P.depth i : ℝ)+1) ≤ (b : ℝ)-1 ∧ (b : ℝ)-1 ≤ h
      constructor <;> linarith
    simpa only [neg_neg] using hi _ hleft _ (hmem i) (sub_lt_self _ zero_lt_one) (x i).val
  obtain ⟨e, he, row, hr, hgood⟩ := P.exists_selfsimilar_scale_rows hb.le
    (fun i => (x i).val) hanch hσ hε
  refine ⟨e, he, row, hr, hgood, ?_⟩
  intro n c _ R T
  obtain ⟨C, H⟩ := hconv c
  exact ⟨varyingReindex C (row n), H.varyingSubsequence (hr n).tendsto_atTop⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
