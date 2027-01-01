/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Proposition22RankOne

/-! # Uniform smallness near a prescribed rank-one limiting sectional matrix -/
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

/-- Simultaneous pointwise bounds for finitely many normalized curvature
jets and one actual smooth representative of the top-line projection near
this center. Both tensor norms are in the original metric. -/
def SmallRankOneJets (v : ScalarSectionalFrame g f) (J : Finset ℕ) (δ : ℝ) : Prop :=
  (∀ j ∈ J, (metricScalarAt g v.center) ^ (-(1 : ℝ) - (j : ℝ) / 2) *
    curvDerivNorm j g v.center < δ) ∧
  ∃ P : Tensor0SField (I := 𝓘(ℝ, E)) (M := M) ∞ 2,
    IsReferenceTopProjectionGerm g f (metricScalarAt g v.center) v.scalar_pos v.center P ∧
    Real.sqrt (normSq0S g v.center 3 (metricNabla0S g P v.center)) /
      Real.sqrt (metricScalarAt g v.center) < δ

omit [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] in
/-- The sequence statement gives a single neighborhood and cutoff for each
finite collection of derivative orders. No convergence rate is assumed. -/
theorem uniform_rank_one_jets_of_sequence_decay
    {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hdecay : ∀ v : ℕ → ScalarSectionalFrame g f,
      Tendsto (fun n => f (v n).center) atTop atTop →
      Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0) →
      Tendsto (fun n => (v n).matrix) atTop (𝓝 A) → IntrinsicRankOneDerivativeDecay v)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F₀ : ℝ, 0 < F₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ v : ScalarSectionalFrame g f, F₀ ≤ f v.center →
        metricScalarAt g v.center / f v.center ≤ ρ → dist v.matrix A ≤ ρ →
        SmallRankOneJets v J δ := by
  classical
  by_contra! hbad
  have he (n : ℕ) := hbad ((n : ℝ)+1) (by positivity) (1 / ((n : ℝ)+1)) (by positivity)
  choose v hf hq hdist hfail using he
  have hf' : Tendsto (fun n => f (v n).center) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [hf n]) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hs := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hq' : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (v n).scalar_pos.le
      (by linarith [hf n,Nat.cast_nonneg (α := ℝ) n])) hq hs
  have hA' : Tendsto (fun n => (v n).matrix) atTop (𝓝 A) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hdist hs)
  obtain ⟨hcurv,P,hP,hPlim⟩ := hdecay v hf' hq' hA'
  have hsmall : ∀ᶠ n in atTop, ∀ j ∈ J,
      (metricScalarAt g (v n).center) ^ (-(1 : ℝ) - (j : ℝ) / 2) *
        curvDerivNorm j g (v n).center < δ :=
    (eventually_all_finset J).2 fun j hj => (hcurv j (hJ j hj)).eventually (gt_mem_nhds hδ)
  obtain ⟨n,hn⟩ := (hsmall.and (hP.and (hPlim.eventually (gt_mem_nhds hδ)))).exists
  exact hfail n ⟨hn.1,P n,hn.2.1,hn.2.2⟩

/-- Proposition 2.2 in pointwise neighborhood form on the actual model, used
when estimating a finite set of derivative orders near a rank-one matrix. -/
theorem uniform_rank_one_jets_of_zero_avr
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
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hr : A.rank = 1)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F₀ : ℝ, 0 < F₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ v : ScalarSectionalFrame g f, F₀ ≤ f v.center →
        metricScalarAt g v.center / f v.center ≤ ρ → dist v.matrix A ≤ ρ →
        SmallRankOneJets v J δ :=
  uniform_rank_one_jets_of_sequence_decay (fun v hf hq hA =>
    (rank_one_derivatives_of_zero_avr W hdim hzero κ hcompare hreg hexclude hvol
      hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV v hA hr hf hq).2.2)
    J hJ hδ

end RicciFlow.VolumeDichotomy
