/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ClosedStrongLimitLine
import RicciFlow.VolumeDichotomy.SlowSplittingDiagonal

/-! # Simultaneous selection of the closed weak maps and source entropy -/
noncomputable section
open Set Filter Bamler Bamler.SmoothFlow
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [SigmaCompactSpace N] [T2Space N] [ConnectedSpace N]

/-- It suffices to construct closed weak maps at each *fixed* tolerance on
all sufficiently late outer and inner rows. The conclusion retains any
prescribed eventually valid additional inner test, the actual center indexed
by the chosen inner row, and a split ancient limit of those very same rows.
No entropy hypothesis or preselected diagonal occurs in the premises. -/
theorem exists_split_closed_diagonal_of_fixed_tolerance
    (B : ClosedBlowupSource (E := E) (N := N)) (hline : ClosedFourDimensionalStrongLimitLine E N)
    {h : ℝ} (hh : 0 < h) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hsmall : ∀ n, h ≤ q n / 2)
    (W : ∀ n, ClosedPoleSlabTail B (2 * scalarSourceDepth n (q n) + 1) 1 zero_le_one)
    (p : ℕ → ℕ → N) (A : ℕ → ℕ → Prop) (hA : ∀ n, ∀ᶠ j in atTop, A n j)
    (hweak : let : CompactSpace N := ⟨B.closed⟩
      ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ᶠ n in atTop, ∀ᶠ j in atTop,
        IsWeaklySplit ((W n).scalarRecanonicalMetric j (hq n)) ((W n).scalarDiagonalKernel j (hq n)
          (hsmall n)) h δ 1 (p n j) 1) :
    let : CompactSpace N := ⟨B.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
    ∃ (j : ℕ → ℕ), (∀ᶠ n in atTop, n ≤ j n ∧ A n (j n)) ∧
      ∃ X : AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
        (fun n => closedPoleHeatPair hh.le n ((W n).scalarRecanonicalMetric (j n) (hq n))
          ((W n).scalarRecanonicalRicciFlowOn (n := n) (j n) (hq n) (hsmall n) le_rfl) (p n (j n))),
        Nonempty (InteriorGaussianSplit X.strictPast) := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  obtain ⟨L,hL⟩ := exists_uniform_scalar_diagonal_nash_lower B
  let S (n j : ℕ) := L ≤ pointedNashEntropy ((W n).scalarRecanonicalMetric j (hq n))
    ((W n).scalarDiagonalKernel j (hq n) (hsmall n)) (h-1) h (p n j)
  have hS (n : ℕ) : ∀ᶠ j in atTop, S n j := by
    filter_upwards [hL n (q n) h (hq n) (hsmall n) (W n)] with j hj
    have hn := Nat.cast_nonneg (α := ℝ) n
    exact hj (h-1) ⟨by linarith,by linarith⟩ h ⟨by linarith,le_rfl⟩ (by linarith) _
  obtain ⟨ε,δ,j,hl,he,hd,hs⟩ := exists_slow_splitting_diagonal h _
    (fun n j => A n j ∧ S n j) hweak (fun n => (hA n).and (hS n))
  refine ⟨j,hs.mono (fun _ hn => ⟨hn.2.1,hn.2.2.1.1⟩),?_⟩
  apply exists_split_scalar_diagonal_of_weak B hline hh q hq hsmall W j (fun n => p n (j n))
    δ ε (Eventually.of_forall fun n => (hd n).1) (Eventually.of_forall he) hl
    (Eventually.of_forall fun n => (hd n).2.2) (hs.mono fun _ hn => hn.1)
    (hs.mono fun _ hn => hn.2.2.2)
  exact ⟨L,hs.mono fun _ hn => hn.2.2.1.2⟩

end RicciFlow.VolumeDichotomy
