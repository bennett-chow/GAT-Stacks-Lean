/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CompactRankOneJets
import RicciFlow.VolumeDichotomy.ReferenceProjectionUniqueness

/-! # The projector estimates for arbitrary local smooth representatives -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology ENNReal NNReal Matrix.Norms.Frobenius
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

omit [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] in
/-- A pointwise bound for one smooth projector germ bounds every representative
in every adapted frame, including orientation-reversing changes of frame. -/
theorem SmallRankOneJets.projector_bound
    {v : ScalarSectionalFrame g f} {J : Finset ℕ} {δ : ℝ} (hs : SmallRankOneJets v J δ)
    (P : Tensor0SField (I := 𝓘(ℝ, E)) (M := M) ∞ 2)
    (hP : IsReferenceTopProjectionGerm g f (metricScalarAt g v.center) v.scalar_pos v.center P) :
    Real.sqrt (normSq0S g v.center 3 (metricNabla0S g P v.center)) /
      Real.sqrt (metricScalarAt g v.center) < δ := by
  have hdim : Module.finrank ℝ E = 4 := by
    change Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) v.center) = 4
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis v.basis
  obtain ⟨_,Q,hQ,hbound⟩ := hs
  rw [IsReferenceTopProjectionGerm.metricNabla_eq g f _ v.scalar_pos v.center hdim hP hQ]
  exact hbound

/-- The normalized projection derivative tends to zero on the full
prescribed matrix sequence for any eventual family of top-projector germs. -/
theorem rank_one_projector_decay_for_every_representative
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (hLu : PengLuConjugateKernelCompactness E M N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hCN : CarrilloNiFourDimensionalStatement.{u})
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hCV : CohnVossenSurfaceStatement.{u})
    (v : ℕ → ScalarSectionalFrame g f) {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Tendsto (fun n => (v n).matrix) atTop (𝓝 A)) (hrank : A.rank = 1)
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0))
    (P : ℕ → Tensor0SField (I := 𝓘(ℝ, E)) (M := M) ∞ 2)
    (hP : ∀ᶠ n in atTop, IsReferenceTopProjectionGerm g f (metricScalarAt g (v n).center)
      (v n).scalar_pos (v n).center (P n)) :
    Tendsto (fun n => Real.sqrt (normSq0S g (v n).center 3
      (metricNabla0S g (P n) (v n).center)) / Real.sqrt (metricScalarAt g (v n).center))
      atTop (𝓝 0) := by
  have hdecay := (rank_one_derivatives_of_zero_avr W hdim hzero κ hcompare hreg hexclude
    hvol hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV v hA hrank hf hq).2.2
  exact hdecay.representative_derivative_tendsto_zero P hP

end RicciFlow.VolumeDichotomy
