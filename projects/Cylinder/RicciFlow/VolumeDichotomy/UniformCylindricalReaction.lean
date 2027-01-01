/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CylindricalReactionZero

/-! # A uniform strict reaction gap away from the cylindrical locus -/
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

private theorem uniform_gap_of_positive_cluster_values
    {X : Type*} {l : Filter X} {A : X → Matrix (Fin 3) (Fin 3) ℝ}
    {K U : Set (Matrix (Fin 3) (Fin 3) ℝ)} (hK : IsCompact K)
    (hbound : ∀ᶠ x in l, A x ∈ K) (hU : IsOpen U)
    {D : Matrix (Fin 3) (Fin 3) ℝ → ℝ} (hD : Continuous D)
    (hpositive : ∀ B, MapClusterPt B l A → B ∉ U → 0 < D B) :
    ∃ ε > (0 : ℝ), ∀ᶠ x in l, A x ∈ U ∨ ε < D (A x) := by
  let L := {B | MapClusterPt B l A}
  have hc : IsCompact L := hK.of_isClosed_subset isClosed_setOfPred_clusterPt
    (fun _ h => hK.isClosed.mem_of_mapClusterPt h hbound)
  have hlim : Tendsto A l (𝓝ˢ L) :=
    hK.tendsto_nhdsSet_of_mapClusterPt hbound (fun _ _ h => h)
  let C := L ∩ Uᶜ
  have hC : IsCompact C := hc.inter_right hU.isClosed_compl
  have close (ε : ℝ) (hs : ∀ B ∈ L, B ∈ U ∨ ε < D B) :
      ∀ᶠ x in l, A x ∈ U ∨ ε < D (A x) := by
    have ho : IsOpen (U ∪ {B | ε < D B}) := hU.union (isOpen_lt continuous_const hD)
    exact hlim (ho.mem_nhdsSet.mpr hs)
  by_cases hne : C.Nonempty
  · obtain ⟨B,hB,hm⟩ := hC.exists_isMinOn hne hD.continuousOn
    obtain ⟨hb,hout⟩ := hB
    have hpos := hpositive B hb hout
    refine ⟨D B / 2,by positivity,close _ ?_⟩
    intro T hT
    by_cases h : T ∈ U
    · exact Or.inl h
    · exact Or.inr ((half_lt_self hpos).trans_le (isMinOn_iff.mp hm T ⟨hT,h⟩))
  · refine ⟨1,zero_lt_one,close _ ?_⟩
    intro T hT
    exact Or.inl (by_contra (fun h => hne ⟨T,hT,h⟩))


/-- Outside any open neighborhood of the normalized cylindrical orbit, the
sectional reaction defect has a strictly positive uniform lower bound on
the scalar-scale end. All adapted frames share the same bound. -/
theorem uniform_sectional_reaction_gap_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun y t => κ y t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    {U : Set (Matrix (Fin 3) (Fin 3) ℝ)} (hU : IsOpen U)
    (horbit : normalizedCylinderSectionalMatrices ⊆ U) :
    ∃ ε > (0 : ℝ), ∀ᶠ v in scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
      (fun v => metricScalarAt g v.center),
      v.matrix ∈ U ∨ ε < v.matrix.trace ^ 2 - (v.matrix * v.matrix).trace := by
  obtain ⟨C,hC⟩ := horizontal_sectional_uniform_bound_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude
  let K : Set (Matrix (Fin 3) (Fin 3) ℝ) := (Icc (-C) C).matrix
  have hK : IsCompact K := isCompact_Icc.matrix
  refine uniform_gap_of_positive_cluster_values hK ?_ hU
    ((continuous_id.matrix_trace.pow 2).sub
      ((continuous_id.matrix_mul continuous_id).matrix_trace)) ?_
  · filter_upwards [hC] with v hv
    exact fun i j => abs_le.mp (hv i j)
  · intro B hB hout
    obtain ⟨ht,hpos⟩ := horizontalSectionalLimit_trace_and_posSemidef hn hdim hzero κ
      hcompare hreg hexclude hvol hB
    refine lt_of_le_of_ne (cylindricalReaction_nonneg hpos) (fun hz => hout ?_)
    exact horbit (mem_normalizedCylinderSectionalMatrices_of_rank_one hpos
      ((cylindricalReaction_eq_zero_iff_rank_one hpos ht).mp hz.symm) ht)

/-- A small scalar reaction defect forces all prescribed normalized jets
to be small far out on the scalar-scale end, even if the axes rotate. -/
theorem small_rank_one_jets_of_small_sectional_reaction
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
    (J : Finset ℕ) (hJ : ∀ j ∈ J, 1 ≤ j) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ᶠ v in scalarScaleEnd (fun v : ScalarSectionalFrame g f => f v.center)
      (fun v => metricScalarAt g v.center),
      v.matrix.trace ^ 2 - (v.matrix * v.matrix).trace ≤ ε → SmallRankOneJets v J δ := by
  obtain ⟨U,hU,horbit,F,hF,ρ,hρ,hjets⟩ := uniform_jets_near_normalized_cylinder
    W hdim hzero κ hcompare hreg hexclude hvol hLu hmin hline hcodim hsmooth
    hgeometry hcharts hCMZ hCN hex hCV J hJ hδ
  obtain ⟨ε,hε,hgap⟩ := uniform_sectional_reaction_gap_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hvol hU horbit
  let p := fun v : ScalarSectionalFrame g f => f v.center
  let q := fun v : ScalarSectionalFrame g f => metricScalarAt g v.center
  obtain ⟨hf,hr⟩ := (tendsto_scalarScaleEnd_iff (z := id) (f := p) (S := q)).mp tendsto_id
  refine ⟨ε,hε,?_⟩
  filter_upwards [hgap, hf.eventually_ge_atTop F, hr.eventually (gt_mem_nhds hρ)]
    with v hv hp hratio
  intro hsmall
  exact hjets v hp (le_of_lt hratio) (hv.resolve_right (not_lt_of_ge hsmall))

end RicciFlow.VolumeDichotomy
