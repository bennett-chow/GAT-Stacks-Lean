/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentSelfsimilarScales

/-! # Good tangent scales from one chosen-pole entropy anchor

The base radius is arbitrary and fixed before the tolerance schedule. In
particular, the original moving-point entropy floor at radius one half
suffices. No all-centers entropy statement is used or concluded.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.SmoothKernel RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open Bamler Bamler.SmoothFlow RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

private theorem frequently_good_base_scale_column (good : ℕ → ℕ → Prop) (B k : ℕ)
    [∀ i j, Decidable (¬ good i j)]
    (h : ∀ᶠ i in atTop,
      ((Finset.range (k + B + 1)).filter (fun j => ¬ good i j)).card ≤ B) :
    ∃ j ≥ k, ∃ᶠ i in atTop, good i j := by
  classical
  let cols := Finset.Icc k (k + B)
  have hits : ∀ᶠ i in atTop, ∃ j ∈ cols, good i j := by
    filter_upwards [h] with i hi
    by_contra! hall
    have hsub : cols ⊆
        (Finset.range (k + B + 1)).filter (fun j => ¬ good i j) := by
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

/-- Arbitrarily small geometric radii are good for frequently many original
rows, using only the entropy anchor at the chosen pole and base radius. -/
theorem exists_frequently_selfsimilar_scale_at_base_radius {b Y ε σ r : ℝ}
    (hb : b ≤ h) (hr : 0 < r) (x : ℕ → N)
    (hN : ∀ᶠ i in atTop, -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (P.metric i)
      (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
        (P.ricciFlow i).locallySmooth) (b - r ^ 2) b (x i))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    ∃ j ≥ k, ∃ᶠ i in atTop,
      P.rowAlmostSelfsimilar i b (x i) ε (σ ^ j * r) := by
  classical
  let B := selfsimilarBadScaleBound (Module.finrank ℝ E) Y ε σ
  apply frequently_good_base_scale_column _ B k
  have hd : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [hN, hd.eventually (eventually_ge_atTop (r ^ 2 - b))]
    with i hi hdepth
  let J := closedPoleSlab (P.depth i) h hh
  let a := -((P.depth i : ℝ) + 1)
  have ha : a ≤ b - r ^ 2 := by dsimp [a]; linarith only [hdepth]
  have halt : a < h := by nlinarith [sq_pos_of_pos hr]
  let S : SolutionOn (I := 𝓘(ℝ, E)) (M := N) J := { base.metric := P.metric i }
  have hs : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn halt (P.ricciFlow i)
  have hl : a ∈ J.carrier := left_mem_Icc.mpr halt.le
  have hu : h ∈ J.carrier := right_mem_Icc.mpr halt.le
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric i)
    ordConnected_Icc (P.ricciFlow i).locallySmooth a hl h hu halt.le
  have hcount := card_not_selfsimilar_geometric_scales_le (Y := Y) S hs hK
    ((P.ricciFlow i).locallySmooth a hl h hu halt.le) hb
    (show Ioo a b ⊆ J.regular from Ioo_subset_Ioo le_rfl hb)
    (show Icc a b ⊆ J.carrier from Icc_subset_Icc le_rfl hb)
    ha hε hr hσ (x i) hi (k + B + 1)
  refine le_trans (le_of_eq ?_) hcount
  apply congrArg Finset.card
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [rowAlmostSelfsimilar, S, J]

/-- Choose strict exponents and strict original rows for every prescribed
tolerance. The same base-radius entropy floor precedes the whole schedule. -/
theorem exists_selfsimilar_scale_rows_at_base_radius {b Y σ r : ℝ}
    (hb : b ≤ h) (hr : 0 < r) (x : ℕ → N)
    (hN : ∀ᶠ i in atTop, -Y ≤ RicciFlow.Bamler.Entropy.pointedNashEntropy (P.metric i)
      (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
        (P.ricciFlow i).locallySmooth) (b - r ^ 2) b (x i))
    (hσ : σ ∈ Ioo (0 : ℝ) 1) {ε : ℕ → ℝ} (hε : ∀ n, ε n ∈ Ioo (0 : ℝ) 1) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ row : ℕ → ℕ → ℕ,
      (∀ n, StrictMono (row n)) ∧ ∀ n k,
        P.rowAlmostSelfsimilar (row n k) b (x (row n k)) (ε n) (σ ^ j n * r) := by
  have hf (n : ℕ) : ∃ᶠ j : ℕ in atTop, ∃ᶠ i in atTop,
      P.rowAlmostSelfsimilar i b (x i) (ε n) (σ ^ j * r) := by
    apply frequently_atTop'.mpr
    intro k
    obtain ⟨j, hj, hj'⟩ := P.exists_frequently_selfsimilar_scale_at_base_radius
      hb hr x hN (hε n) hσ (k + 1)
    exact ⟨j, hj, hj'⟩
  obtain ⟨j, hj, hrow⟩ := extraction_forall_of_frequently hf
  choose row hstrict hgood using fun n => extraction_of_frequently_atTop (hrow n)
  exact ⟨j, hj, row, hstrict, hgood⟩

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
