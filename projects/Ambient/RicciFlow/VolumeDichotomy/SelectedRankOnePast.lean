/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedForwardScalar
import RicciFlow.VolumeDichotomy.AncientSliceRank
import RicciFlow.VolumeDichotomy.OriginalCurvatureControls

/-! # Rank one on every earlier slice of the selected ancient limit -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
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

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

variable {W : CandidateCanonicalLimitWitness (N := N) g f hn o} {μ : M → ℝ → Measure M}
  {p : ℕ → M} {hp : ∀ n, 0 < metricScalarAt g (p n)}
  {h : ℝ} {hh : 0 < h} {hs : ∀ n, h ≤ metricScalarAt g (p n) / 2} {R : ℝ}
  {extra : ℕ → Set M → ℕ → Prop}

namespace SelectedScalarLimit
variable (Z : SelectedScalarLimit W μ p hp hh hs R extra)


/-- From one rank-one time-zero center, every point at every earlier time
has rank one and strictly positive scalar. The quadratic scalar estimate
excludes a transition from zero on a forward-surviving worldline. -/
theorem every_earlier_slice_rank_one
    (hall : ∀ (t : Iio h) (y : Z.limit.strictPast.Slice t),
      Z.limit.strictPast.HasLocalDimension ⟨t, y⟩ 4)
    (H : Z.split.SmoothFactorGeometry hall Z.intrinsic)
    (hbounds : HasRegularCurvatureEstimates Z.limit.strictPast)
    (x₀ : SliceManifold Z.limit.strictPast 0 4)
    (hrank : ambientRankUpToTwo (SliceManifold.metric Z.limit.strictPast 0 4) x₀ = 1)
    {t : ℝ} (ht : t ≤ 0) (x : SliceManifold Z.limit.strictPast t 4) :
    ambientRankUpToTwo (SliceManifold.metric Z.limit.strictPast t 4) x = 1 ∧
      0 < metricScalarAt (SliceManifold.metric Z.limit.strictPast t 4) x := by
  have hin : (Iio h).Nontrivial :=
    ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩
  have hupper := H.rank_le_between_slices Z.cone Z.strictPast_nonempty hh ht x x₀
  change ambientRankUpToTwo (SliceManifold.metric Z.limit.strictPast t 4) x ≤ _ at hupper
  rw [hrank] at hupper
  obtain ⟨_,C,_,hC,hchart⟩ := hbounds
  have hd := Z.forward_scalar_variation_and_zero_iff hin Z.limit.compatible_charts hall hC.le
    (fun φ r hr y => (hchart φ r hr y).2) (ht.trans_lt hh) hh ht x
  dsimp only at hd
  let Φ := SliceManifold.flowBoxMap ordConnected_Iio hin Z.limit.compatible_charts
    (⊤ : TopologicalSpace.Opens (SliceManifold Z.limit.strictPast t 4)) 0
    (fun z _ => Z.limit.survives_forward Z.intrinsic hall Z.cone (ht.trans_lt hh) hh ht z)
  let y := Φ ⟨x,by trivial⟩
  have hzero : metricScalarAt (SliceManifold.metric Z.limit.strictPast t 4) x ≠ 0 := by
    intro hz
    have hy : metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) y = 0 := hd.2.mp hz
    have h₁ := H.rank_le_between_slices Z.cone Z.strictPast_nonempty hh le_rfl x₀ y
    rw [hrank] at h₁
    simp only [ambientRankUpToTwo,rankUpToTwo,hy,ite_true] at h₁
    omega
  have hr₀ : ambientRankUpToTwo (SliceManifold.metric Z.limit.strictPast t 4) x ≠ 0 := by
    simp only [ambientRankUpToTwo,rankUpToTwo,ite_eq_right hzero]
    split <;> decide
  refine ⟨by omega,lt_of_le_of_ne ?_ hzero.symm⟩
  exact sliceMetric_scalar_nonneg_of_regular_charts Z.limit.strictPast ordConnected_Iio hin t 4
    (fun φ hφ y => metricScalarAt_nonnegative_of_curvatureOperator_nonnegative _ _
      (Z.cone φ t hφ y)) x

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
