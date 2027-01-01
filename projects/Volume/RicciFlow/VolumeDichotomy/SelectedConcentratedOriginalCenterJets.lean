/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedConcentratedCenterAndNoncollapse
import RicciFlow.VolumeDichotomy.SelectedScalarLimit
import RicciFlow.VolumeDichotomy.PhysicalCurvatureJetRows
import RicciFlow.VolumeDichotomy.MovingCenterCurvatureJets

/-! # The original curvature derivatives at the captured normalized center -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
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

/-- One point of the canonical time-zero slice accounts for the scalar and
every curvature derivative along one subsequence of the original model.
All approximating maps and both reindexings are the ones selected above. -/
theorem original_center_jets_of_concentrated_exhaustion
    (hex : ClosedConcentratedRegularSliceExhaustion E N) (hR : 0 < R)
    (hj : ∀ᶠ n in atTop, W.retainsScalarCurvatureJets n (Z.row n)
      (closure (Z.buffer n)) (hp n) h)
    (y : Z.limit.strictPast.Slice ⟨0, hh⟩)
    (hreg : ∀ z : Z.limit.strictPast.Slice ⟨0, hh⟩, Z.limit.strictPast.HasLocalDimension
      ⟨⟨0, hh⟩,z⟩ 4) :
    let B := goodSliceRealization Z.limit.strictPast ordConnected_Iio
      (show (Iio h).Nontrivial from
        ⟨h-1,by change h-1<h; linarith,h-2,by change h-2<h; linarith,by linarith⟩)
      hh 4 y hreg (Z.intrinsic _)
    ∃ (x : B.model.M) (k : ℕ → ℕ), StrictMono k ∧ metricScalarAt B.model.metric x = 1 ∧
      ∀ j : ℕ, Tendsto (fun i => curvDerivNorm j
        (localSignScaledMetric hn (metricScalarAt g (p (k i))) (hp (k i)) 0) (p (k i))) atTop
          (𝓝 (curvDerivNorm j B.model.metric x)) := by
  intro B
  obtain ⟨c,hc⟩ := Z.center_at_zero_of_concentrated_exhaustion hex hR y hreg
  obtain ⟨u,l,hl,hS,hlim⟩ := c.center_curvature_norms hc
  let k := Z.limit.seq ∘ c.seq ∘ l
  have hk : StrictMono k := Z.limit.seq_strict.comp (c.strict.comp hl)
  refine ⟨u.val,k,hk,hS,?_⟩
  intro j
  have hw : ∀ᶠ i in atTop, (0 : ℝ) ∈ Icc (-((k i : ℝ)+1)) h :=
    Eventually.of_forall fun i => ⟨by linarith [Nat.cast_nonneg (α := ℝ) (k i)],hh.le⟩
  have hdiff := W.physical_curvature_derivative_error_tendsto_zero
    (fun n => metricScalarAt g (p n)) hp h (fun n => closure (Z.buffer n)) Z.row hj k
    hk.tendsto_atTop (fun _ => 0) (fun i => p (k i))
    (fun i => W.scalarPhysicalMap (k i) (Z.row (k i)) (metricScalarAt g (p (k i))) (p (k i)))
    hw (Eventually.of_forall fun i => ⟨subset_closure (Z.domains (k i)).2.2.2.2.1,rfl⟩) j
  have ht := (hlim j).sub hdiff
  simpa only [Function.comp_apply,k,sub_sub_cancel,sub_zero] using ht

end SelectedScalarLimit
end RicciFlow.VolumeDichotomy
