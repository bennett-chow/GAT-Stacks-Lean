/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.VolumeDichotomy.PengLuInteriorCompactness
import RicciFlow.Bamler.Structure.SelfsimilarScaleCount

/-! # Almost-selfsimilar scales on a prescribed closed pole presentation

Bamler III's bad-scale count can be used before choosing a presenting row.
For each requested tolerance one geometric radius works along a strict
subsequence with the original poles and heat kernels.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem frequently_good_column (good : ℕ → ℕ → Prop) (B k : ℕ)
    [∀ i j, Decidable (¬ good i j)]
    (h : ∀ᶠ i in atTop, ((Finset.range (k + B + 1)).filter (fun j => ¬ good i j)).card ≤ B) :
    ∃ j ≥ k, ∃ᶠ i in atTop, good i j := by
  classical
  let cols := Finset.Icc k (k + B)
  have hits : ∀ᶠ i in atTop, ∃ j ∈ cols, good i j := by
    filter_upwards [h] with i hi
    by_contra! hall
    have hsub : cols ⊆ (Finset.range (k + B + 1)).filter (fun j => ¬ good i j) := by
      intro j hj
      have hle := (Finset.mem_Icc.mp hj).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall j hj⟩
    have hcard := (Finset.card_le_card hsub).trans hi
    simp only [cols, Nat.card_Icc] at hcard
    omega
  obtain ⟨j, hj, hf⟩ := cols.frequently_exists.mp hits.frequently
  exact ⟨j, (Finset.mem_Icc.mp hj).1, hf⟩

universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]

namespace ClosedNoncollapsedLimitPresentation
variable {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Almost-selfsimilarity at a prescribed point and pole time in a specified row, measured
with its native evolving heat kernel. -/
def rowAlmostSelfsimilar (i : ℕ) (b : ℝ) (x : N) (ε r : ℝ) : Prop :=
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) (closedPoleSlab (P.depth i) h hh) :=
    { base.metric := P.metric i }
  IsAlmostSelfsimilar S
    (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc (P.ricciFlow i).locallySmooth)
    b ε r x

/-- Arbitrarily small geometric radii are good for arbitrarily late rows.
The exponent is chosen before the row subsequence. -/
theorem exists_frequently_selfsimilar_scale {b Y ε σ : ℝ} (hb : b ≤ h) (x : ℕ → N)
    (hN : ∀ᶠ i in atTop, -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (P.metric i)
      (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc (P.ricciFlow i).locallySmooth)
      (b - 1) b (x i)) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hσ : σ ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    ∃ j ≥ k, ∃ᶠ i in atTop, P.rowAlmostSelfsimilar i b (x i) ε (σ ^ j) := by
  classical
  let B := selfsimilarBadScaleBound (Module.finrank ℝ E) Y ε σ
  apply frequently_good_column _ B k
  have hd : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [hN, hd.eventually (eventually_ge_atTop (-b))] with i hi hdepth
  let J := closedPoleSlab (P.depth i) h hh
  let a := -((P.depth i : ℝ) + 1)
  have ha : a ≤ b - 1 := by dsimp [a]; linarith only [hdepth]
  have halt : a < h := by linarith
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J := { base.metric := P.metric i }
  have hs : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn halt (P.ricciFlow i)
  have hl : a ∈ J.carrier := left_mem_Icc.mpr halt.le
  have hr : h ∈ J.carrier := right_mem_Icc.mpr halt.le
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
    ordConnected_Icc (P.ricciFlow i).locallySmooth a hl h hr halt.le
  have hcount := card_not_selfsimilar_geometric_scales_le (Y := Y) S hs hK
    ((P.ricciFlow i).locallySmooth a hl h hr halt.le) hb
    (show Ioo a b ⊆ J.regular from Ioo_subset_Ioo le_rfl hb)
    (show Icc a b ⊆ J.carrier from Icc_subset_Icc le_rfl hb)
    (r := 1) (by simpa only [one_pow] using ha) hε zero_lt_one hσ (x i)
    (by simpa only [one_pow] using hi) (k + B + 1)
  refine le_trans (le_of_eq ?_) hcount
  apply congrArg Finset.card
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [rowAlmostSelfsimilar, S, J, mul_one]

/-- Choose strictly increasing exponents and a strict sequence of presenting
rows at each scale, for an arbitrary schedule of positive tolerances below one.
Each scale retains enough rows for further compact-interval comparison tests. -/
theorem exists_selfsimilar_scale_rows {b Y σ : ℝ} (hb : b ≤ h) (x : ℕ → N)
    (hN : ∀ᶠ i in atTop, -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (P.metric i)
      (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc (P.ricciFlow i).locallySmooth)
      (b - 1) b (x i)) (hσ : σ ∈ Ioo (0 : ℝ) 1)
    {ε : ℕ → ℝ} (hε : ∀ n, ε n ∈ Ioo (0 : ℝ) 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ row : ℕ → ℕ → ℕ, (∀ n, StrictMono (row n)) ∧
      ∀ n k, P.rowAlmostSelfsimilar (row n k) b (x (row n k)) (ε n) (σ ^ j n) := by
  have hf (n : ℕ) : ∃ᶠ j : ℕ in atTop, ∃ᶠ i in atTop,
      P.rowAlmostSelfsimilar i b (x i) (ε n) (σ ^ j) := by
    apply frequently_atTop'.mpr
    intro k
    obtain ⟨j, hj, hj'⟩ := P.exists_frequently_selfsimilar_scale hb x hN (hε n) hσ (k + 1)
    exact ⟨j, hj, hj'⟩
  obtain ⟨j, hj, hrow⟩ := extraction_forall_of_frequently hf
  choose row hstrict hgood using fun n => extraction_of_frequently_atTop (hrow n)
  exact ⟨j, hj, row, hstrict, hgood⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
