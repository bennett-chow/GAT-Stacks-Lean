/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentRebasedRowProvenance
import RicciFlow.VolumeDichotomy.ClosedTangentOriginalPoles

/-! # Good dyadic scales retaining their original closed rows

The common source poles and their original geographic convergence are chosen
before this scale selection. This engine retains every original row index,
not only the existence of an unspecified presenting sequence.
-/
noncomputable section
open Set Filter DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L₀ L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L₀ Q)

/-- Choose good scales on the supplied common original poles. On each scale,
retain strict original source indices, literal metric/pole identities and all
clock windows along with the same-S all-poles and almost-selfsimilar tests. -/
theorem exists_dyadic_selfsimilar_original_rows_of_common_poles
    (hN : P.AllPoleNashLower L) (b : Q.times) (z : Q.flow.Slice b) (hb : (b : ℝ) < h)
    (hmem : ∀ i, (b : ℝ) ∈ (closedPoleSlab (P.depth i) h hh).carrier)
    (x : ∀ i, (P.poleRows (some i)).flow.Slice ⟨b, hmem i⟩)
    (hcomp : ∀ (c : ℝ≥0) [NeZero c],
      let X := fun i => (P.poleRows (some i)).flow.rescaledPointedPair
        ⟨b, hmem i⟩ (x i) c
      let T := normalizedPastPair Q b z c
      ∃ C : Correspondence.{u, u} (fun o => (varyingFamily X T o).flow) (Iic 0),
        ConvergesWithinOnCompacts (varyingFamily X T) C ∅)
    (ε : ℕ → ℝ) (hε : ∀ k, ε k ∈ Ioo (0 : ℝ) 1) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∃ index : ℕ → ℕ → ℕ, (∀ k, StrictMono (index k)) ∧
      ∃ S : ∀ k, ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
          (normalizedPastPair Q b z ((2 : ℝ≥0) ^ e k)),
        (∀ k, (S k).AllPoleNashLower L) ∧
        (∀ k, ∀ᶠ j in atTop, (S k).rowAlmostSelfsimilar j 0 ((S k).pole j) (ε k) 1) ∧
        ∀ k j, MapsTo (fun t : ℝ => (b : ℝ) + t / (((2 : ℝ≥0) ^ e k : ℝ≥0) : ℝ) ^ 2)
            (closedPoleSlab j 0 (le_refl 0)).carrier
            (closedPoleSlab (P.depth (index k j)) h hh).carrier ∧ (S k).depth j = j ∧
          (S k).metric j = rescaledMetricFamily (P.metric (index k j))
            ((((2 : ℝ≥0) ^ e k : ℝ≥0) : ℝ) ^ 2)
            (sq_scale_pos (c := (2 : ℝ≥0) ^ e k)) b ∧
          (S k).pole j = (x (index k j)).val := by
  classical
  have hd : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  have hanch : ∀ᶠ i in atTop, -(-L) ≤ pointedNashEntropy (P.metric i)
      (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc
        (P.ricciFlow i).locallySmooth) (b - 1) b (x i).val := by
    filter_upwards [hN, hd.eventually (eventually_ge_atTop (-(b : ℝ)))] with i hi hdepth
    have hleft : (b : ℝ) - 1 ∈ (closedPoleSlab (P.depth i) h hh).carrier := by
      change -((P.depth i : ℝ) + 1) ≤ (b : ℝ) - 1 ∧ (b : ℝ) - 1 ≤ h
      constructor <;> linarith
    simpa only [neg_neg] using hi _ hleft _ (hmem i) (sub_lt_self _ zero_lt_one) (x i).val
  obtain ⟨e, he, row, hrow, good⟩ := P.exists_selfsimilar_scale_rows hb.le
    (fun i => (x i).val) hanch (σ := 1 / 2) (by constructor <;> norm_num) hε
  have packages (k : ℕ) :
      ∃ S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) L
          (normalizedPastPair Q b z ((2 : ℝ≥0) ^ e k)),
        S.AllPoleNashLower L ∧ ∃ index : ℕ → ℕ, StrictMono index ∧
        (∀ j, MapsTo (fun t : ℝ => (b : ℝ) + t / (((2 : ℝ≥0) ^ e k : ℝ≥0) : ℝ) ^ 2)
            (closedPoleSlab j 0 (le_refl 0)).carrier
            (closedPoleSlab (P.depth (index j)) h hh).carrier ∧ S.depth j = j ∧
          S.metric j = rescaledMetricFamily (P.metric (index j))
            ((((2 : ℝ≥0) ^ e k : ℝ≥0) : ℝ) ^ 2)
            (sq_scale_pos (c := (2 : ℝ≥0) ^ e k)) b ∧ S.pole j = (x (index j)).val) ∧
        ∀ᶠ j in atTop, S.rowAlmostSelfsimilar j 0 (S.pole j) (ε k) 1 := by
    let c : ℝ≥0 := (2 : ℝ≥0) ^ e k
    let R := P.subsequence (row k) (hrow k).tendsto_atTop
    have hr : (1 / 2 : ℝ) ^ e k = (c : ℝ)⁻¹ := by
      dsimp only [c]
      rw [NNReal.coe_pow, NNReal.coe_ofNat, ← inv_pow]
      norm_num
    have hs : ∀ᶠ i in atTop,
        R.rowAlmostSelfsimilar i b (x (row k i)).val (ε k) (c : ℝ)⁻¹ := by
      apply Eventually.of_forall
      intro i
      simpa only [R, subsequence, rowAlmostSelfsimilar, ← hr] using good k i
    obtain ⟨C, hC⟩ := hcomp c
    obtain ⟨S, hNS, σ, hσ, hrows, hgood⟩ :=
      exists_rebased_selfsimilar_closed_presentation_with_original_rows R
        ((hrow k).tendsto_atTop.eventually hN) hb (fun i => hmem (row k i))
        (fun i => x (row k i)) c hs (normalizedPastPair Q b z c)
        (varyingReindex C (row k)) (hC.varyingSubsequence (hrow k).tendsto_atTop)
    exact ⟨S, hNS, row k ∘ σ, (hrow k).comp hσ, hrows, hgood⟩
  choose S hS index hindex rows hgood using packages
  exact ⟨e, he, index, hindex, S, hS, hgood, rows⟩

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
