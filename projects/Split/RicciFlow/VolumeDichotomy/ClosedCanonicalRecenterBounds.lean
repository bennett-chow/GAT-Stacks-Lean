/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalCurvatureAtScalarScale
import RicciFlow.VolumeDichotomy.CanonicalChartDerivativeBounds
import RicciFlow.VolumeDichotomy.MinimalConjugateCutoffMassOriginal
import RicciFlow.VolumeDichotomy.MinimalConjugatePastComparison

/-! # Shared canonical derivative constants under arbitrary regular recentering

The contracts below separate the canonical geometric estimate from the
actual comparison maps and from any chosen regular chart. No positive
lower bound on a limiting scalar is part of the recentered contract.
-/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

/-- One set of derivative constants on the canonical low scalar-to-potential
end, with time-independent thresholds on the reference shrinker. -/
def CanonicalDerivativeBoundsOnPotentialEnd
    (hn : normalizedGradientRicciSoliton g f) (C : ℝ) (Cj : ℕ → ℝ) : Prop :=
  ∃ F σ : ℝ, 0 < F ∧ 0 < σ ∧ ∀ (t : ℝ) (x : M), t < 1 →
    F ≤ f (canonicalReferencePoint hn t x) →
    metricScalarAt g (canonicalReferencePoint hn t x) ≤ σ*f (canonicalReferencePoint hn t x) →
    (∀ j : ℕ, scalarScaleRmDerivativeNorm hn j t x ≤
      Cj j*(scalarCanonicalScalar hn t x)^((1 : ℝ)+(j : ℝ)/2)) ∧
    |deriv (fun s => scalarCanonicalScalar hn s x) t| ≤ C*(scalarCanonicalScalar hn t x)^2

/-- Bounds for all derivative orders on arbitrary bounded-time recentered
sequences. The constants precede the scale, points and sequences. Scalar
curvature is only bounded above; its limit is allowed to be zero. -/
def RecenteredScalarDerivativeBounds
    (hn : normalizedGradientRicciSoliton g f) (C : ℝ) (Cj : ℕ → ℝ) : Prop :=
  ∀ (q f₀ s : ℕ → ℝ) (y : ℕ → M) (m L B : ℝ) (hm : 0 < m) (_hL : 0 ≤ L)
    (_hB : 0 ≤ B) (hfloor : ∀ i, m ≤ q i),
    (∀ i, |s i| ≤ L) → (∀ i, s i ≤ m/2) → Tendsto f₀ atTop atTop →
    Tendsto (fun i => q i/f₀ i) atTop (𝓝 0) →
    Tendsto (fun i => scalarCanonicalPotential hn (s i/q i) (y i)/f₀ i) atTop (𝓝 1) →
    let G := fun i => localSignScaledMetric hn (q i) (hm.trans_le (hfloor i))
    (∀ᶠ i in atTop, metricScalarAt (G i (s i)) (y i) ≤ B) →
    ∀ᶠ i in atTop, let S := metricScalarAt (G i (s i)) (y i)
      (∀ j : ℕ, curvDerivNorm j (G i (s i)) (y i) ≤ Cj j*S^((1 : ℝ)+(j : ℝ)/2)) ∧
        |deriv (fun t => metricScalarAt (G i t) (y i)) (s i)| ≤ C*S^2

/-- Exact canonical recentering and parabolic scaling preserve all of the
shared constants. Neither this proof nor the contract divides by the scalar
at a comparison point. -/
theorem recenteredScalarDerivativeBounds_of_canonical_end
    (hn : normalizedGradientRicciSoliton g f) {C : ℝ} {Cj : ℕ → ℝ}
    (H : CanonicalDerivativeBoundsOnPotentialEnd hn C Cj) :
    RecenteredScalarDerivativeBounds hn C Cj := by
  obtain ⟨F,σ,_hF,hσ,hregion⟩ := H
  intro q f₀ s y m L B hm hL hB hfloor hs hforward hf hq hF G hbound
  obtain ⟨hpot,hrat⟩ := localSign_canonical_recenter_sequence hn q f₀ s y hm hL hB hfloor
    (hf.eventually_gt_atTop 0) hs hforward hf hq hF hbound
  filter_upwards [hpot.eventually_ge_atTop F,hpot.eventually_gt_atTop 0,
    hrat.eventually_lt_const hσ] with i hi hfpos hσi
  have hqpos := hm.trans_le (hfloor i)
  have htime : s i < q i := by linarith [hfloor i,hforward i]
  have he : localSignCanonicalPoint hn (s i/q i) (y i) =
      canonicalReferencePoint hn (s i/q i) (y i) := canonicalFlowDiffeomorph_apply ..
  rw [he] at hi hfpos hσi
  have hS := hregion (s i/q i) (y i) ((div_lt_one hqpos).2 htime) hi
    ((div_lt_iff₀ hfpos).mp hσi).le
  exact scaled_curvature_bounds_of_canonical hn hqpos htime (y i) Cj C hS.1 hS.2

section Closed
variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)] {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace CandidateCanonicalLimitWitness

/-- The closed canonical test supplies one set of constants before every
regular recentering. Only the original strict-past minimal kernel is used;
there is no Markov premise at nonnegative times. -/
theorem exists_recentered_scalar_derivative_constants_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M)
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun x t => κ x t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ C : ℝ, ∃ Cj : ℕ → ℝ, 0 < C ∧ (∀ j, 0 < Cj j) ∧
      RecenteredScalarDerivativeBounds hn C Cj := by
  let κ' := fun x => pastDiracKernel (κ x) x
  have : ∀ x, IsMarkovKernel (κ' x) := fun x => W.minimal_pastDiracKernel_isMarkov κ hmin x
  have heq : ∀ x t, t < 0 → κ x t = κ' x t :=
    fun x t ht => (pastDiracKernel_apply_of_neg (κ x) x ht).symm
  obtain ⟨m,F,σ,c,C,Cj,_hm,hF,hσ,_hc,hC,hCj,_hfloor,hregion⟩ :=
    W.curvature_at_scalar_scale_of_closed_regularity hdim hzero κ' (hcompare.congr_past heq)
      h17 (hmin.pastDiracKernel κ) hexclude
  refine ⟨C,Cj,hC,hCj,recenteredScalarDerivativeBounds_of_canonical_end hn ?_⟩
  exact ⟨F,σ,hF,hσ,fun t x ht hfx hsx =>
    ⟨(hregion t x ht hfx hsx).2.2.1,(hregion t x ht hfx hsx).2.2.2⟩⟩

end CandidateCanonicalLimitWitness
end Closed
end RicciFlow.VolumeDichotomy
