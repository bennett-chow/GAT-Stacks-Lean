/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.OriginalRoundFlatDiagonal
import RicciFlow.VolumeDichotomy.FullSequenceRankOneJets

/-! # Appendix B, Proposition 2.2 on the entire prescribed rank-one sequence -/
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

/-- Proposition 2.2, normalized derivative conclusions along the entire sequence
whose sectional matrices converge to a rank-one limit. The round-flat diagonal
theorem supplies the geometric assertion for each extraction. -/
theorem rank_one_derivatives_of_zero_avr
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
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0)) :
    A.PosSemidef ∧
      Tendsto (fun n => curvDerivNorm 0 (scaleMetric _ (v n).scalar_pos g) (v n).center)
        atTop (𝓝 1) ∧ IntrinsicRankOneDerivativeDecay v := by
  obtain ⟨m,hm,hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  have hpos := horizontalSectionalLimits_posSemidef hn hdim hzero κ hcompare hreg hexclude hvol
    (mem_sectionalClusterSet_iff.mpr ⟨v,hf,hq,hA⟩)
  have hsub (σ : ℕ → ℕ) (hσ : StrictMono σ) :
      ∃ rn : ℕ → ℕ, StrictMono rn ∧ ∀ j : ℕ, Tendsto (fun n => curvDerivNorm j
        (scaleMetric _ (v (σ (rn n))).scalar_pos g) (v (σ (rn n))).center)
        atTop (𝓝 (if j = 0 then 1 else 0)) := by
    let v' : ℕ → ScalarSectionalFrame g f := fun i => v (σ i)
    obtain ⟨l,hl,h,hh,hs,R,hR,Z,hall,_,_,hpast,hflat,_,_,x,k,hk,hS,hjets⟩ :=
      exists_original_round_flat_diagonal_of_zero_avr W hdim hzero κ hcompare hreg hexclude hvol
        hLu hmin hline hcodim hsmooth hgeometry hcharts hCMZ hCN hex hCV v'
        (hA.comp hσ.tendsto_atTop) hrank (hf.comp hσ.tendsto_atTop) (hq.comp hσ.tendsto_atTop)
    refine ⟨l ∘ k,hl.comp hk,?_⟩
    intro j
    have hval : curvDerivNorm j (SliceManifold.metric Z.limit.strictPast 0 4) x =
        (if j = 0 then 1 else 0) := by
      cases j with
      | zero =>
        have hR₁ := (hpast 0 le_rfl x).1
        have hpos₁ := (hpast 0 le_rfl x).2
        have he : curvDerivNorm 0 (SliceManifold.metric Z.limit.strictPast 0 4) x =
            metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x := by
          by_contra hne
          simp [ambientRankUpToTwo,rankUpToTwo,hpos₁.ne',hne] at hR₁
        exact he.trans hS
      | succ j => exact (hflat 0 le_rfl).curvature_norms_zero j x
    have hlim := hjets j
    rw [hval] at hlim
    simpa only [scalarBlowupMetric,zero_div,scalarCanonicalMetric,
      canonicalMetricFamily_zero,Function.comp_apply,v'] using hlim
  refine ⟨hpos,?_,rank_one_derivative_decay_of_subsequential_jets g f hn v hm
    (fun n => hfloor (v n).center) hdim hq hpos hrank hA hsub⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ρ,_,hρ⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨rn,_,hl⟩ := hsub (ns ∘ ρ) hρ
  exact ⟨ρ ∘ rn,hl 0⟩


end RicciFlow.VolumeDichotomy
