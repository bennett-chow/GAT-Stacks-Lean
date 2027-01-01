/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NashAnchoredSlab
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.FirstBlowupLimitAtlas

/-! # Entropy windows and geometric compactness on the same original first blowup -/
noncomputable section
open Set Function Filter MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.Evolving
open scoped NNReal ENNReal Topology Manifold ContDiff
universe u
namespace BryantBlueprint
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
  {b : P.times} {q : P.flow.Slice b} {t : ℕ → Ico 0 S.endTime}
  {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0} [∀ n, NeZero (l n)] {W : ℝ}

/-- An original closed Ricci flow and its own kernel at the actual marked pole. -/
def ClosedFlowSource.HasMarkedFlatWindow (S : ClosedFlowSource.{u}) (b : Ico 0 S.endTime)
    (y : S.Space) (l d : ℝ≥0) [NeZero d] (k : ℕ) (L : ℝ) : Prop :=
  ∃ (hl : 0 < (l : ℝ)) (K : KernelFunction S.Space),
    IsEvolvingHeatKernel S.solution.family.metric (S.halfTime b) b K ∧
    S.HasFlatNashWindow b (S.coords b y) K (((d:ℝ)*(l:ℝ))^2)
      (sq_pos_of_pos (mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne d)))
        hl)) k L

namespace FirstScaleNashProfile

/-- Reindex all original closed poles and their measured approximations together. -/
def reindex (A : FirstScaleNashProfile S P b q t p l W) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    FirstScaleNashProfile S P b q t p l W where
  index := A.index ∘ σ
  strictMono := A.strictMono.comp hσ
  actual n := A.actual (σ n)
  center n := A.center (σ n)
  pointedPast a ha hK ε hε := hσ.tendsto_atTop.eventually (A.pointedPast a ha hK ε hε)
  depth := A.depth.comp hσ.tendsto_atTop
  kernel := A.kernel ∘ σ
  original n := A.original (σ n)
  lower r hr ε hε := hσ.tendsto_atTop.eventually (A.lower r hr ε hε)

/-- The marked poles can be fixed before *all* the second scale sequences.
For each test, every sufficiently late second scale then passes on a full
tail of the same first approximation. -/
theorem exists_reindexed_flat_windows (A : FirstScaleNashProfile S P b q t p l W) :
    ∃ (U : FirstScaleNashProfile S P b q t p l W) (L : ℝ), ∀ (d : ℕ → ℝ≥0)
      [∀ n, NeZero (d n)], Tendsto (fun n => (d n : ℝ)) atTop (𝓝 0) → ∀ k : ℕ,
      ∀ᶠ j in atTop, ∀ᶠ i in atTop, S.HasMarkedFlatWindow (U.terminal i) (U.sourcePoint i)
        (l (U.index i)) (d j) k L := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (A.depth.eventually_gt_atTop 0)
  let v (n : ℕ) := n+N
  have hv : StrictMono v := fun _ _ h => Nat.add_lt_add_right h N
  let y (n : ℕ) := S.coords (A.terminal (v n)) (A.sourcePoint (v n))
  have hb' (n : ℕ) : 0 < (A.terminal (v n) : ℝ) := by
    have h := hN (v n) (Nat.le_add_left N n)
    change 0 < (l (A.index (v n)) : ℝ)^2 * ((A.terminal (v n) : ℝ)/2) at h
    have hh := pos_of_mul_pos_right h (sq_nonneg _)
    linarith
  obtain ⟨K,σ,L,hσ,hK,hflat⟩ := S.exists_common_flat_entropy_windows
    (fun n => A.terminal (v n)) y (fun n => l (A.index (v n))) hb' (A.depth.comp hv.tendsto_atTop)
  refine ⟨A.reindex (hv.comp hσ),L,?_⟩
  intro d hd hz k
  filter_upwards [hflat d hz k] with j hj
  exact hj.mono fun i hi => ⟨NNReal.coe_pos.mpr (NeZero.pos _),K (σ i),hK (σ i),hi⟩

/-- Transfer any eventual observation of the marked terminal time, pole and first
dilation into an actual radius atlas of the same closed flows. -/
theorem exists_observed_radiusAtlas (A : FirstScaleNashProfile S P b q t p l W)
    (hc : FConvergesOnCompactIntervals
      (fun n => S.flow.rescaledPointedPair (t n) (p n) (l n)) P)
    (hH : P.flow.IsHConcentrated (bamlerHn 4)) (ht : P.flow.IsTimeContinuous)
    (hdom : Iio (0 : ℝ) ⊆ P.times) {a : ℝ} (ha : a < b)
    (O : Ico 0 S.endTime → S.Space → ℝ≥0 → Prop)
    (ho : ∀ᶠ n in atTop, O (A.terminal n) (A.sourcePoint n) (l (A.index n))) :
    ∃ B : FirstBlowupSlab S t p l a b,
      let hW : Ioc a (b : ℝ) ⊆ P.times := fun _ h => hdom (h.2.trans_lt (P.subset b.2))
      let ν := P.closedPointedPastMeasure b q hW B.greatest
      let Q := ofConjugateHeatFlowSupport ν
      Tendsto (fun n => fDistance (B.pair n) Q ∅) atTop (𝓝 0) ∧
      (∀ᶠ n in atTop, O (B.terminal n) (B.physicalPole n) (l (B.index n))) ∧
      ∃ y : Q.flow.Slice ⟨b,B.greatest.1⟩, Nonempty (B.RadiusAtlas ν y) := by
  obtain ⟨B,κ,hκ,hi,hb,hx,_,hlim⟩ := A.exists_anchored_firstBlowupSlab hc hdom ha
  refine ⟨B,?_⟩
  intro hW ν Q
  obtain ⟨D,_,_,hD⟩ := exists_convergesWithin B.pair Q ∅
    (fun _ => empty_subset _) (empty_subset _) hlim
  have hcon := (hH.restrict P.flow hW).restrictSupport ν
  have hf := P.closedPointedPast_isTimeContinuous b q hW B.greatest ht
  obtain ⟨y⟩ := Q.nonempty_slice ⟨b,B.greatest.1⟩
  refine ⟨hlim,?_,y,B.nonempty_radiusAtlas ν hcon (Q.flow.isTimeContinuous_iff_past_future.mp hf).2
    (P.closedPointedPast_hasSingletonSlice b q hW B.greatest) y hD.2⟩
  filter_upwards [hκ.tendsto_atTop.eventually ho] with n hn
  simpa only [hi,hb,hx] using hn

end FirstScaleNashProfile
end BryantBlueprint
