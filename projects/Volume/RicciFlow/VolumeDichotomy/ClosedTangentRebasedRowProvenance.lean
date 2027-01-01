/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSameRowsAllPoles

/-! # The original rows and clocks of the same selfsimilar closed presentation

Here c is the length magnification, so the metric multiplier is c² and the
original clock is b+t/c². The all-poles estimate and unit splitting test use
these very rows and their ordinary closed kernels.
-/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Retain the original source subsequence, literal rescaled metrics and poles,
and every clock window while proving the unit test on that same presentation. -/
theorem exists_rebased_selfsimilar_closed_presentation_with_original_rows
    {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)
    (hN : P.AllPoleNashLower L) {b : ℝ} (hb : b < h)
    (hmem : ∀ i, b ∈ (closedPoleSlab (P.depth i) h hh).carrier)
    (z : ∀ i, (closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i)
      (P.pole i)).flow.Slice ⟨b, hmem i⟩)
    (c : ℝ≥0) [NeZero c] {ε : ℝ}
    (hs : ∀ᶠ i in atTop, P.rowAlmostSelfsimilar i b (z i).val ε (c : ℝ)⁻¹)
    (T : MetricFlowPair.{u} (Iic (0 : ℝ))) :
    let X := fun i => (closedPoleHeatPair hh (P.depth i) (P.metric i) (P.ricciFlow i)
      (P.pole i)).flow.rescaledPointedPair ⟨b, hmem i⟩ (z i) c
    ∀ {A : Set ℝ} (C : Correspondence.{u, v} (fun o => (varyingFamily X T o).flow) A),
      ConvergesWithinOnCompacts (varyingFamily X T) C ∅ →
      ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L T,
        S.AllPoleNashLower L ∧ ∃ σ : ℕ → ℕ, StrictMono σ ∧
          (∀ k, MapsTo (fun t : ℝ => b + t / (c : ℝ) ^ 2)
            (closedPoleSlab k 0 (le_refl 0)).carrier
            (closedPoleSlab (P.depth (σ k)) h hh).carrier ∧ S.depth k = k ∧
            S.metric k = rescaledMetricFamily (P.metric (σ k)) ((c : ℝ) ^ 2)
              (sq_scale_pos (c := c)) b ∧ S.pole k = (z (σ k)).val) ∧
          ∀ᶠ i in atTop, S.rowAlmostSelfsimilar i 0 (S.pole i) ε 1 := by
  intro X A C hC
  obtain ⟨S, hS, σ, hσ, hrows⟩ :=
    exists_rebased_closed_presentation_with_all_poles P hN hb hmem z c T C hC
  refine ⟨S, hS, σ, hσ, hrows, ?_⟩
  have hind := eventually_Icc_subset_zero_integer_window (splittingStart 0 ε 1) 0
    (fun _ ht => ht.2)
  filter_upwards [hσ.tendsto_atTop.eventually hs, hind] with k hgood hwin
  obtain ⟨hw, hd, hm, hp⟩ := hrows k
  have hw' : MapsTo (fun t : ℝ => b + t / (((c : ℝ)⁻¹)⁻¹ ^ 2))
      (closedPoleSlab k 0 (le_refl 0)).carrier
      (closedPoleSlab (P.depth (σ k)) h hh).carrier := by
    simpa only [inv_inv] using hw
  have Hu := ClosedNoncollapsedLimitPresentation.rowAlmostSelfsimilar.unit_on_integer_slab
    P (σ k) (z (σ k)).val hgood k hw' hwin
  let test (n : ℕ) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (hg : IsRicciFlowOn g (closedPoleSlab n 0 (le_refl 0)).carrier) (x : N) :=
    IsAlmostSelfsimilar
      ({ base.metric := g } : DifferentialGeometry.PDE.RicciFlow.SolutionOn
        (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab n 0 (le_refl 0)))
      (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth) 0 ε 1 x
  have transfer {n m : ℕ} {g g' : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {x x' : N}
      {hg : IsRicciFlowOn g (closedPoleSlab n 0 (le_refl 0)).carrier}
      {hg' : IsRicciFlowOn g' (closedPoleSlab m 0 (le_refl 0)).carrier}
      (hn : n = m) (hmetric : g = g') (hpole : x = x') :
      test m g' hg' x' → test n g hg x := by
    subst m
    subst g'
    subst x'
    exact id
  have hmetric : S.metric k = rescaledMetricFamily (P.metric (σ k))
      (((c : ℝ)⁻¹)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hgood.radius_pos)) b := by
    rw [hm]
    congr 1
    exact (congrArg (fun r : ℝ => r ^ 2) (inv_inv (c : ℝ))).symm
  exact transfer (hg := S.ricciFlow k) (hg' := closed_rescaled_ricciFlowOn
    (P.metric (σ k)) (P.ricciFlow (σ k)) (((c : ℝ)⁻¹)⁻¹ ^ 2)
    (sq_pos_of_pos (inv_pos.mpr hgood.radius_pos)) b k hw') hd hmetric hp Hu

/-- Exact original age of a normalized time before the based pole. -/
theorem closedTangent_original_age_eq (b t c : ℝ) :
    b - (b + t / c ^ 2) = -t / c ^ 2 := by ring

/-- Both endpoints are transformed by the same parabolic clock. -/
theorem closedTangent_original_time_difference_eq (b s t c : ℝ) :
    (b + s / c ^ 2) - (b + t / c ^ 2) = (s - t) / c ^ 2 := by ring

end RicciFlow.VolumeDichotomy
