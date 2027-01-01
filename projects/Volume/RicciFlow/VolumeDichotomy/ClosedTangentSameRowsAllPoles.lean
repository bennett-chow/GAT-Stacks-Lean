/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRebasedAllPolePresentation
import RicciFlow.VolumeDichotomy.ClosedTangentUnitSelfsimilarity

/-! # The same all-poles entropy and almost-selfsimilarity on the selected rows -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u v
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- The normalized ordinary closed rows present the prescribed based limit and satisfy
the unit-scale test with their native kernels. The original poles and length scale
are fixed before the choice of integer-depth rows. -/
theorem exists_selfsimilar_closed_presentation_with_all_poles_of_based_rows
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hN : P.AllPoleNashLower L) {b : ℝ} (hb : b < h)
    (hmem : ∀ i, b ∈ (closedPoleSlab (P.depth i) h hh).carrier)
    (z : ∀ i, (closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i)
      (P.pole i)).flow.Slice ⟨b, hmem i⟩)
    {ε r : ℝ} (hr : 0 < r) (hs : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i b (z i).val ε r)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    let c : ℝ≥0 := ⟨r⁻¹, (inv_pos.mpr hr).le⟩
    letI : NeZero c := ⟨fun e => (inv_pos.mpr hr).ne' (congrArg (fun x : ℝ≥0 => (x : ℝ)) e)⟩
    let X := fun i => (closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i)
      (P.pole i)).flow.rescaledPointedPair ⟨b, hmem i⟩ (z i) c
    ∀ {A : Set ℝ} (C : Correspondence.{u,v} (fun o => (varyingFamily X T o).flow) A),
      ConvergesWithinOnCompacts (varyingFamily X T) C ∅ →
        ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L T,
          S.AllPoleNashLower L ∧ ∀ᶠ i in atTop, S.rowAlmostSelfsimilar i 0 (S.pole i) ε 1 := by
  intro c X A C hC
  let : NeZero c := ⟨fun e => (inv_pos.mpr hr).ne' (congrArg (fun x : ℝ≥0 => (x : ℝ)) e)⟩
  obtain ⟨S, hS, σ, hσ, hrows⟩ := exists_rebased_closed_presentation_with_all_poles P hN hb
    hmem z c T C hC
  refine ⟨S, hS, ?_⟩
  have hind := eventually_Icc_subset_zero_integer_window (splittingStart 0 ε 1) 0
    (fun _ ht => ht.2)
  filter_upwards [hσ.tendsto_atTop.eventually hs, hind] with k hgood hwin
  obtain ⟨hw, hd, hm, hp⟩ := hrows k
  have Hu := ClosedNoncollapsedLimitPresentation.rowAlmostSelfsimilar.unit_on_integer_slab
    P (σ k) (z (σ k)).val hgood k hw hwin
  let test (n : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (hg : IsRicciFlowOn g (closedPoleSlab n 0 (le_refl 0)).carrier) (x : N) :=
    let A' : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := 𝓘(ℝ, E)) (M := N)
        (closedPoleSlab n 0 (le_refl 0)) := { base.metric := g }
    IsAlmostSelfsimilar A' (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
      0 ε 1 x
  have transfer {n m : ℕ} {g g' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {x x' : N}
      {hg : IsRicciFlowOn g (closedPoleSlab n 0 (le_refl 0)).carrier}
      {hg' : IsRicciFlowOn g' (closedPoleSlab m 0 (le_refl 0)).carrier}
      (hn : n = m) (hmetric : g = g') (hpole : x = x') :
      test m g' hg' x' → test n g hg x := by
    subst m
    subst g'
    subst x'
    exact id
  exact transfer (hg := S.ricciFlow k) (hg' := closed_rescaled_ricciFlowOn
    (P.metric (σ k)) (P.ricciFlow (σ k)) ((c : ℝ)^2) (sq_scale_pos (c := c)) b k hw) hd hm hp Hu

end RicciFlow.VolumeDichotomy
