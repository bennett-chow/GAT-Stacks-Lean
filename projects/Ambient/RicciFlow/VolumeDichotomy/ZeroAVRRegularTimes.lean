/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ZeroAVRSplitLimit
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.VolumeDichotomy.SplitSingularTimes

/-! # Good times on the actual noncollapsed closed diagonal -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Bamler III, Theorem 2.3 on the strict past of a four-dimensional
noncollapsed limit of closed flows. The singular set is the complement
of the four-dimensional regular spacetime part. -/
def ClosedFourDimensionalSingularDimension (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Type u) [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N] [ConnectedSpace N] : Prop :=
  ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
    ∀ {h : ℝ} (hh : 0 ≤ h) (b : ℝ) (Q : MetricFlowPair.{u} (Iic h))
      (full : Q.times = Iic h),
      Q.flow.IsFutureContinuous → Q.HasSingletonSlice h →
      Nonempty (ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh b Q) →
      let P : MetricFlow (Iio h) := Q.flow.restrict (by rw [full]; exact Iio_subset_Iic_self)
      P.starMinkowskiDim {w | ¬P.HasLocalDimension w 4} ≤ 2

/-- Pointed Nash entropy on the very same row, scale and center as the
metric-flow pair in the original-sequence theorem. -/
def CandidateCanonicalLimitWitness.scalarPoleNash
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n i : ℕ) (z : M) {q h : ℝ} (hq : 0 < q) (hs : h ≤ q / 2) : ℝ := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let V := scalarDiagonalTail W.source n q
  exact pointedNashEntropy (V.scalarRecanonicalMetric i hq) (V.scalarDiagonalKernel i hq hs)
    (h - 1) h (W.scalarClosedCenter n q V z i)

/-- The original closed source supplies one entropy bound, available as an
eventual test separately on every outer row. -/
theorem CandidateCanonicalLimitWitness.exists_scalarPoleNash_floor
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) :
    ∃ b : ℝ, ∀ (n : ℕ) (z : M) (q h : ℝ) (hq : 0 < q) (_hh : 0 ≤ h) (hs : h ≤ q / 2),
      ∀ᶠ i in atTop, b ≤ W.scalarPoleNash n i z hq hs := by
  let : CompactSpace N := ⟨W.source.closed⟩
  obtain ⟨b,hb⟩ := exists_uniform_scalar_diagonal_nash_lower W.source
  refine ⟨b,?_⟩
  intro n z q h hq hh hs
  let V := scalarDiagonalTail W.source n q
  filter_upwards [hb n q h hq hs V] with i hi
  exact hi (h-1) ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],by linarith⟩ h
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) n],le_rfl⟩ (by linarith) _

/-- One noncollapsed presentation on the selected rows proves that almost
every pre-pole time is four-dimensionally regular everywhere. -/
theorem CandidateCanonicalLimitWitness.ae_regular_scalar_diagonal
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    {h b : ℝ} (hh : 0 ≤ h) (q : ℕ → ℝ) (hq : ∀ n, 0 < q n) (hs : ∀ n, h ≤ q n / 2)
    (j : ℕ → ℕ) (p : ℕ → M)
    (hN : ∀ᶠ n in atTop, b ≤ W.scalarPoleNash n (j n) (p n) (hq n) (hs n))
    (X : AncientPoleLimit hh (bamlerHn (Module.finrank ℝ E))
      (fun n => W.scalarClosedPair n (j n) (p n) (hq n) hh (hs n)))
    (L : InteriorGaussianSplit X.strictPast) :
    ∀ᵐ t : ℝ, ∀ ht : t < h, ∀ y : X.strictPast.Slice ⟨t,ht⟩,
      X.strictPast.HasLocalDimension ⟨⟨t,ht⟩,y⟩ 4 := by
  let : CompactSpace N := ⟨W.source.closed⟩
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [W.source.dimension]; norm_num⟩
  let V := fun n => scalarDiagonalTail W.source n (q n)
  let D := X.closedNoncollapsedPresentation hh
    (fun n => (V n).scalarRecanonicalMetric (j n) (hq n))
    (fun n => (V n).scalarRecanonicalRicciFlowOn (n := n) (j n) (hq n) (hs n) le_rfl)
    (fun n => W.scalarClosedCenter n (q n) (V n) (p n) (j n)) b hN
  have hc := hcodim W.source.dimension hh b X.limit X.allTimes X.futureContinuous X.pole ⟨D⟩
  apply L.ae_all_hasLocalDimension
    (Bamler.MetricFlow.IsHConcentrated.restrict _ (X.bounds _ Subset.rfl).concentrated _)
  exact hc.trans_lt (by norm_num)

end RicciFlow.VolumeDichotomy
