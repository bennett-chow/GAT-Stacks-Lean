/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugatePastSelection

/-! # The normalized rank-one diagonal and the jets it captures -/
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

/-- A selected diagonal from these very frames, with one complete normalized round
ancient factor and the original curvature jets at a scalar-one point of its zero slice.
The zeroth curvature norm is retained explicitly for the full-sequence spectral estimate. -/
def HasNormalizedRoundScalarDiagonal
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (μ : M → ℝ → Measure M) (v : ℕ → ScalarSectionalFrame g f) : Prop :=
  ∃ (l : ℕ → ℕ), StrictMono l ∧ ∃ h : ℝ, ∃ hh : 0 < h,
    ∃ hs : ∀ n, h ≤ metricScalarAt g (v (l n)).center / 2,
    ∃ R : ℝ, 0 < R ∧
    ∃ Z : SelectedScalarLimit W μ (fun n => (v (l n)).center)
      (fun n => (v (l n)).scalar_pos) hh hs R
      (fun n C i => W.retainsScalarCurvatureJets n i C (v (l n)).scalar_pos h),
      (∃ η : ℝ, 0 < η ∧ ∀ hin : (Iio h).Nontrivial, Z.HasNormalizedRoundAncientFactor hin η) ∧
      HasRoundSurfaceFlatPlaneRealization (SliceManifold.metric Z.limit.strictPast 0 4) ∧
      ∃ (x : SliceManifold Z.limit.strictPast 0 4) (k : ℕ → ℕ), StrictMono k ∧
        metricScalarAt (SliceManifold.metric Z.limit.strictPast 0 4) x = 1 ∧
        curvDerivNorm 0 (SliceManifold.metric Z.limit.strictPast 0 4) x = 1 ∧
        ∀ j : ℕ, Tendsto (fun i => curvDerivNorm j
          (scalarBlowupMetric hn (v (l (k i))).scalar_pos 0) (v (l (k i))).center)
          atTop (𝓝 (curvDerivNorm j (SliceManifold.metric Z.limit.strictPast 0 4) x))

/-- A capture provides all jet limits along one subsequence. Norm one at order zero
and the round-flat realization at positive orders refer to the same point. -/
theorem HasNormalizedRoundScalarDiagonal.exists_subsequence_normalized_jets
    {W : CandidateCanonicalLimitWitness (N := N) g f hn o}
    {μ : M → ℝ → Measure M} {v : ℕ → ScalarSectionalFrame g f}
    (D : HasNormalizedRoundScalarDiagonal W μ v) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ j : ℕ,
      Tendsto (fun i => curvDerivNorm j (scaleMetric _ (v (l i)).scalar_pos g) (v (l i)).center)
        atTop (𝓝 (if j = 0 then 1 else 0)) := by
  obtain ⟨l,hl,h,hh,hs,R,hR,Z,_,hflat,x,k,hk,_hS,hnorm,hjets⟩ := D
  refine ⟨l ∘ k, hl.comp hk, ?_⟩
  intro j
  have htarget : curvDerivNorm j (SliceManifold.metric Z.limit.strictPast 0 4) x =
      (if j = 0 then 1 else 0) := by
    cases j with
    | zero => exact hnorm
    | succ j => exact hflat.curvature_norms_zero j x
  have hlim := hjets j
  rw [htarget] at hlim
  simpa only [Function.comp_apply,scalarBlowupMetric,zero_div,scalarCanonicalMetric,
    canonicalMetricFamily_zero] using hlim

/-- The original rows, charts, jets and specified ancient factor survive replacement
of the auxiliary kernel outside its strict past. -/
theorem HasNormalizedRoundScalarDiagonal.congr_past
    {W : CandidateCanonicalLimitWitness (N := N) g f hn o}
    {μ ν : M → ℝ → Measure M} {v : ℕ → ScalarSectionalFrame g f}
    (D : HasNormalizedRoundScalarDiagonal W μ v)
    (heq : ∀ x t, t < 0 → μ x t = ν x t) :
    HasNormalizedRoundScalarDiagonal W ν v := by
  obtain ⟨l,hl,h,hh,hs,R,hR,Z,hfactor,hflat,hjets⟩ := D
  exact ⟨l,hl,h,hh,hs,R,hR,Z.congr_past heq,hfactor,hflat,hjets⟩

end RicciFlow.VolumeDichotomy
