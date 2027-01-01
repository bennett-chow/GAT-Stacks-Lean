/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashFullMass
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashMeanTransfer
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashPhysicalVariance
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealization

/-! # The original closed-flow Nash integrals at recentered, moving poles

At almost every earlier time the radius atlas already sees the entire recentered
limit probability. Each timewise subsequence of the original compact approximations
satisfies the entropy liminf without any assumed source entropy floor.
-/
open Set Filter MeasureTheory Topology Bamler ProbabilityTheory
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence Bamler.MetricFlow.SmoothConvergence
open Bamler.SmoothFlow Bamler.MetricFlowPair DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal
noncomputable section
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
    {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩} (D : B.RadiusAtlas p)
local notation "P" => ofConjugateHeatFlowSupport μ

private abbrev retainedPairs (κ : ℕ → ℕ) (o : Option ℕ) := B.subsequencePairs D.index (o.map κ)

private abbrev retainedComparison (κ : ℕ → ℕ) := D.terminalCorrespondence.reindex (Option.map κ)

/-- On almost every negative slice, admitting that time throughout a timewise
subsequence, lower bounds for the intrinsic limit Nash integral pass strictly to all
sufficiently late canonical original closed-flow integrals with moving poles. -/
theorem RadiusAtlas.ae_original_supported_nash_lower (hD : D.HasFullKernelMeasure) :
    ∀ᵐ s : ℝ, ∀ hs : s ∈ (P).times, s < 0 → ∀ (κ : ℕ → ℕ), StrictMono κ →
      ConvergesWithinOnCompacts (retainedPairs D κ) (retainedComparison D κ) ({0} ∪ {s}) →
      (∀ o, s ∈ (retainedComparison D κ).times o) →
      ∀ (x : ∀ o, (retainedPairs D κ o).flow.SpaceTime), ∀ hg : ∀ o, s < (x o).time,
        (retainedComparison D κ).PointConvergesWithin
          (fun o => (x o).time) (fun o => (x o).point) ∅ →
        let u := fun y : (retainedPairs D κ none).flow.Slice ⟨s, hs⟩ =>
          (retainedPairs D κ none).flow.regularPartHeatKernel (x none) ⟨⟨s, hs⟩, y⟩
        Integrable (perelmanPotential 4 (((x none).time : ℝ)-s) u)
          ((retainedPairs D κ none).flow.kernel ⟨s, hs⟩ (x none).time (hg none).le (x none).point) →
        ∀ q < kernelNashIntegral (retainedPairs D κ none).flow 4 ⟨s, hs⟩ (x none).time
          (hg none) (x none).point u,
          ∀ᶠ i in atTop, q < pointedNashEntropy (B.originalSolution (D.index (κ i))).base.metric
            (B.normalizedKernel (D.index (κ i))) s (x (some i)).time (x (some i)).point.val := by
  filter_upwards [D.ae_positive_density_and_chart hD] with s hfull
  intro hs hneg κ hκ htw hcommon x hg hx u hfin q hq
  let Q := retainedPairs D κ
  let C := retainedComparison D κ
  let S₀ : Setting Q C {0} (bamlerHn 4) := D.setting.comp_strictMono hκ
  let Sw : Setting Q C ({0} ∪ {s}) (bamlerHn 4) :=
    { S₀ with converges := htw
              terminal := fun tm htm =>
                ⟨mem_union_left _ (S₀.terminal tm htm).1, (S₀.terminal tm htm).2⟩ }
  let τ (o : Option ℕ) : (Q o).times := ⟨s, C.subset_domain _ (hcommon o)⟩
  let v (o : Option ℕ) (y : (Q o).flow.Slice (τ o)) :=
    (Q o).flow.regularPartHeatKernel (x o) ⟨τ o, y⟩
  let ν (o : Option ℕ) := (Q o).flow.kernelProbability (τ o) (x o).time (hg o).le (x o).point
  let f (o : Option ℕ) := perelmanPotential 4 (((x o).time : ℝ)-s) (v o)
  have hsq (i : ℕ) : MemLp (f (some i)) 2 (ν (some i)).toMeasure :=
    B.memLp_recentered_physical_potential (D.index (κ i)) (x (some i)) _ (hg _)
  have hvar : ∀ᶠ i in atTop, variance (f (some i)) (ν (some i)).toMeasure ≤ 4-4*s := by
    have hw := ((D.strictMono.comp hκ).tendsto_atTop).eventually
      (eventually_subset_physicalWindow (s-1) 0 (fun _ h => h.2))
    filter_upwards [hw] with i hi
    exact B.variance_recentered_physical_potential_le (D.index (κ i)) (x (some i))
      (τ (some i)) (hg _) (hi (left_mem_Icc.mpr (by linarith)))
  have hq' : q+4/2 < ∫ y, f none y ∂ν none := by
    change q < (∫ y, f none y ∂ν none) - 4/2 at hq
    linarith
  have h := eventually_integral_gt_of_variance_transfer (ν none) (fun i => ν (some i))
    (f none) (fun i => f (some i)) hfin hsq hvar (fun G hG hB hGi hGi' => ?_) hq'
  · filter_upwards [h] with i hi
    have hN := B.kernelNashIntegral_eq_physicalEntropy (D.index (κ i)) (x (some i))
      (τ (some i)) (hg _)
    apply lt_of_lt_of_eq _ hN
    change q < (∫ y, f (some i) y ∂ν (some i)) - 4/2
    linarith
  · let K := fun a => (D.chart a).comp hκ
    obtain ⟨b, hb⟩ := hB
    apply eventually_recentered_test_gt_of_retained_slice S₀ x hx 4 hcommon hg Sw K G hG
    · intro o
      cases o with
      | none => exact hGi
      | some i => exact hGi' i
    · exact ⟨b,fun _ y => hb _⟩
    · exact hfull hs hneg (x none) (hg none)

end BryantBlueprint.PhysicalSourceSlabs
