/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.InteriorGaussianSplit
import RicciFlow.VolumeDichotomy.ScalarDiagonalEntropy

/-! # The global line in a noncollapsed limit of closed four-dimensional flows

The external implication below specializes Bamler III, Theorem 15.50 and
Corollary 17.2, to one line and unit scale. The time of the pointed pole is
excluded from the product. The same kernels occur in the entropy, splitting,
and pointed-compactness clauses.
-/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Structure
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.VolumeDichotomy
universe u

/-- All slices strictly before the terminal pole, with their actual kernels. -/
def AncientPoleLimit.strictPast {h : ℝ} {hh : 0 ≤ h} {H : ℝ≥0}
    {P : ∀ n, MetricFlowPair.{u} (closedPoleSlab n h hh).carrier}
    (X : AncientPoleLimit hh H P) : MetricFlow.{u} (Iio h) :=
  X.limit.flow.restrict (by rw [X.allTimes]; exact Iio_subset_Iic_self)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [ConnectedSpace N]

/-- The exact external global splitting statement used here. It applies to
any sequence of closed smooth four-dimensional Ricci flows on the indicated
increasing slabs. The input at the pole is strong splitting at one fixed
scale with defects tending to zero and a uniform pointed Nash entropy bound.
The product identifies the full slices and every transition row. -/
def ClosedFourDimensionalStrongLimitLine (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (N : Type u) [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h : ℝ} (hh : 0 ≤ h) (g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (hg : ∀ n, IsRicciFlowOn (g n) (closedPoleSlab n h hh).carrier)
      (p : ℕ → N) (ε : ℕ → ℝ),
      let K (n : ℕ) := heatKernelOverOfLocallySmooth (g n) ordConnected_Icc (hg n).locallySmooth
      (∀ᶠ n in atTop, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      (∀ᶠ n in atTop, IsStronglySplit (g n) (K n) h (ε n) 1 (p n) 1) →
      (∃ L : ℝ, ∀ᶠ n in atTop, L ≤ pointedNashEntropy (g n) (K n) (h-1) h (p n)) →
      ∀ X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
        (fun n => closedPoleHeatPair hh n (g n) (hg n) (p n)),
        Nonempty (InteriorGaussianSplit X.strictPast)



/-- Fix any actual selected inner closed rows. Weak maps of accuracy δ(n)
at the same source poles give the global product once δ is below the native
weak-to-strong threshold for ε(n). The only global limit implication is
explicit in the statement. -/
theorem exists_split_scalar_diagonal_of_weak
    (B : ClosedBlowupSource (E := E) (N := N)) (hline : ClosedFourDimensionalStrongLimitLine E N)
    {h : ℝ} (hh : 0 < h) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hsmall : ∀ n, h ≤ q n / 2)
    (W : ∀ n, ClosedPoleSlabTail B (2 * scalarSourceDepth n (q n) + 1) 1 zero_le_one)
    (j : ℕ → ℕ) (p : ℕ → N) (δ ε : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, 0 < δ n) (he : ∀ᶠ n in atTop, 0 < ε n)
    (hl : Tendsto ε atTop (𝓝 0)) (hth : ∀ᶠ n in atTop, δ n ≤ weakToStrongSplittingThreshold (ε n))
    (hs : ∀ᶠ n : ℕ in atTop, -((n : ℝ) + 1) ≤ splittingStart h (δ n) 1)
    (hweak : let : CompactSpace N := ⟨B.closed⟩
      ∀ᶠ n in atTop, IsWeaklySplit ((W n).scalarRecanonicalMetric (j n) (hq n))
        ((W n).scalarDiagonalKernel (j n) (hq n) (hsmall n)) h (δ n) 1 (p n) 1)
    (hN : let : CompactSpace N := ⟨B.closed⟩
      ∃ L : ℝ, ∀ᶠ n in atTop, L ≤ pointedNashEntropy ((W n).scalarRecanonicalMetric (j n) (hq n))
          ((W n).scalarDiagonalKernel (j n) (hq n) (hsmall n)) (h-1) h (p n)) :
    let : CompactSpace N := ⟨B.closed⟩
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
    ∃ X : AncientPoleLimit hh.le (bamlerHn (Module.finrank ℝ E))
      (fun n => closedPoleHeatPair hh.le n ((W n).scalarRecanonicalMetric (j n) (hq n))
        ((W n).scalarRecanonicalRicciFlowOn (n := n) (j n) (hq n) (hsmall n) le_rfl) (p n)),
        Nonempty (InteriorGaussianSplit X.strictPast) := by
  let : CompactSpace N := ⟨B.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [B.dimension]; norm_num⟩
  obtain ⟨X⟩ := exists_ancientLimit_of_scalar_closed_diagonal B hh q hq hsmall W j p
  apply Exists.intro X
  unfold ClosedFourDimensionalStrongLimitLine at hline
  apply hline B.dimension hh.le _ _ p ε he hl _ hN X
  filter_upwards [hd,he,hth,hs,hweak] with n hδ hε hthr hstart hy
  exact (W n).scalarStronglySplit_of_weak (j n) (hq n) (hsmall n) hh.le
    hδ hε zero_lt_one hstart hthr hy

end RicciFlow.VolumeDichotomy
