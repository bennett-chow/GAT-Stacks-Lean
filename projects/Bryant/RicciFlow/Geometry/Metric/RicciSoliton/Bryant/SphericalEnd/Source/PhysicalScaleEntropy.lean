/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.WeakPhysicalEntropy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MonotoneEntropySelection

/-! # Monotone entropy profiles at the original second poles

On each strictly interior source slab one positive fundamental solution is
used at all scales. For compact selection the profile is extended constantly
past the physical time depth. Before that depth it is Perelman's actual
pointed Nash entropy in the first rescaling's time units.
-/

noncomputable section
open Set Filter MeasureTheory Bamler Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Bamler.Entropy
open scoped Topology ContDiff Manifold ENNReal NNReal
namespace BryantBlueprint
universe u
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
private local instance (S : ClosedFlowSource) : MeasurableSpace S.Space := borel S.Space
private local instance (S : ClosedFlowSource) : BorelSpace S.Space := ⟨rfl⟩
private local instance : NeZero (Module.finrank ℝ (Euc 4)) := ⟨by simp [Euc]⟩

/-- Midpoint of the source time and the initial face. -/
def ClosedFlowSource.halfTime (S : ClosedFlowSource.{u}) (b : Ico 0 S.endTime) :
    Ico 0 S.endTime :=
  ⟨(b : ℝ)/2, div_nonneg b.2.1 (by norm_num),
    (half_le_self b.2.1).trans_lt b.2.2⟩

/-- Backward waiting time on the closed physical slab, clipped at its left face. -/
def physicalProfileLag (b lengthScale r : ℝ) : ℝ := min (b / 2) (r / lengthScale ^ 2)

/-- The local profile uses the physical fundamental solution and the actual projected pole. -/
def ClosedFlowSource.scaleEntropy (S : ClosedFlowSource.{u}) (b : Ico 0 S.endTime)
    (p : S.flow.Slice b) (K : KernelFunction S.Space) (lengthScale r : ℝ) :=
  pointedNashEntropy S.solution.family.metric K ((b : ℝ) - physicalProfileLag b lengthScale r) b
    ((S.coords b).symm p)

/-- A single uniform entropy interval and monotone bounded profiles at arbitrary
physical poles with positive times and positive first length dilations. -/
theorem ClosedFlowSource.exists_scale_entropy_rows (S : ClosedFlowSource.{u})
    (b : ℕ → Ico 0 S.endTime) (p : ∀ n, S.flow.Slice (b n)) (l : ℕ → ℝ≥0)
    (hb : ∀ n, 0 < (b n : ℝ)) [∀ n, NeZero (l n)] :
    ∃ (Y : ℝ) (K : ℕ → KernelFunction S.Space),
      (∀ n, IsEvolvingHeatKernel S.solution.family.metric (S.halfTime (b n)) (b n) (K n)) ∧
      (∀ n r, 1 ≤ r → S.scaleEntropy (b n) (p n) (K n) (l n) r ∈ Icc (-Y) 0) ∧
      (∀ n, AntitoneOn (S.scaleEntropy (b n) (p n) (K n) (l n)) (Ici 1)) := by
  obtain ⟨B, hB⟩ := S.exists_identified_kernel_uniform_pointedNash_lower
  have ha (n : ℕ) : 0 < (S.halfTime (b n) : ℝ) := half_pos (hb n)
  have hab (n : ℕ) : S.halfTime (b n) < b n := half_lt_self (hb n)
  choose K hK _ hN using fun n => hB (S.halfTime (b n)) (b n) (ha n) (hab n) (p n)
  refine ⟨-B, K, hK, ?_⟩
  have hmem (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
      physicalProfileLag (b n) (l n) r ∈ Ioc 0 ((b n : ℝ) - S.halfTime (b n)) := by
    refine ⟨lt_min (half_pos (hb n))
      (div_pos (zero_lt_one.trans_le hr) MetricFlow.sq_scale_pos), ?_⟩
    have h := min_le_left ((b n : ℝ)/2) (r / (l n : ℝ)^2)
    change min _ _ ≤ (b n : ℝ) - (b n : ℝ)/2
    linarith
  have hg n := S.metricFamilyLocallySmoothOn (ha n) (hab n).le (b n).2.2
  have hreg (n : ℕ) : Ioo (S.halfTime (b n) : ℝ) (b n) ⊆
      (RealTimeInterval.closedOpen 0 S.endTime S.positiveTime).regular :=
    fun _ h => ⟨(ha n).trans h.1,h.2.trans (b n).2.2⟩
  have hdom (n : ℕ) : Icc (S.halfTime (b n) : ℝ) (b n) ⊆
      (RealTimeInterval.closedOpen 0 S.endTime S.positiveTime).carrier :=
    fun _ h => ⟨(ha n).le.trans h.1,h.2.trans_lt (b n).2.2⟩
  constructor
  · intro n r hr
    have h := hmem n hr
    have hlo := (hN n _ _ (le_sub_comm.mp h.2) (sub_lt_self _ h.1) le_rfl
      ((S.coords (b n)).symm (p n))).1
    rw [neg_neg]
    exact ⟨hlo, pointedNashEntropy_nonpos S.solution S.solves (hK n) (hg n) le_rfl
      (hreg n) (hdom n) h _⟩
  · intro n r hr s hs hrs
    exact pointedNashEntropy_antitoneOn_scale S.solution S.solves (hK n) (hg n) le_rfl
      (hreg n) (hdom n) (by simp [Euc]) ((S.coords (b n)).symm (p n)) (hmem n hr) (hmem n hs)
      (min_le_min_left _ (div_le_div_of_nonneg_right hrs (sq_nonneg _)))

end BryantBlueprint
