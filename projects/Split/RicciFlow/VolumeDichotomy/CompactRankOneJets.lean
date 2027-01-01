/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.UniformRankOneJets

/-! # One uniform estimate near a compact family of rank-one sectional matrices -/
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

/-- A single potential cutoff and scale ratio work in an open neighborhood
of an entire compact family of rank-one matrices. The finite collection of
jet orders and the tolerance are specified before choosing any cutoffs. -/
theorem uniform_rank_one_jets_near_compact_family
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
    (K : Set (Matrix (Fin 3) (Fin 3) ℝ)) (hK : IsCompact K)
    (hrank : ∀ A ∈ K, A.rank = 1)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (Matrix (Fin 3) (Fin 3) ℝ), IsOpen U ∧ K ⊆ U ∧
      ∃ F₀ : ℝ, 0 < F₀ ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ v : ScalarSectionalFrame g f,
        F₀ ≤ f v.center → metricScalarAt g v.center / f v.center ≤ ρ →
          v.matrix ∈ U → SmallRankOneJets v J δ := by
  classical
  have hlocal (A : K) := uniform_rank_one_jets_of_zero_avr W hdim hzero κ hcompare hreg hexclude
    hvol hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV
    (hrank A A.property) J hJ hδ
  choose F hF R hR hb using hlocal
  let B (A : K) := Metric.ball (A : Matrix (Fin 3) (Fin 3) ℝ) (R A)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover B (fun _ => Metric.isOpen_ball) (by
    intro A hA
    exact mem_iUnion.mpr ⟨⟨A,hA⟩,Metric.mem_ball_self (hR ⟨A,hA⟩)⟩)
  have hcuts : ∀ᶠ n : ℕ in atTop, ∀ A ∈ s, F A ≤ (n : ℝ) ∧ 1 / ((n : ℝ)+1) < R A :=
    (eventually_all_finset s).mpr fun A _ =>
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (F A)).and
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (hR A)))
  obtain ⟨n,hn⟩ := hcuts.exists
  refine ⟨⋃ A ∈ s, B A,isOpen_biUnion (fun _ _ => Metric.isOpen_ball),hs,
    (n : ℝ)+1,by positivity,1/((n : ℝ)+1),by positivity,?_⟩
  intro v hf hq hv
  obtain ⟨A, hA⟩ := mem_iUnion.mp hv
  obtain ⟨hAs,hmem⟩ := mem_iUnion.mp hA
  exact hb A v (by linarith [(hn A hAs).1]) (hq.trans (hn A hAs).2.le)
    (Metric.mem_ball.mp hmem).le

end RicciFlow.VolumeDichotomy
