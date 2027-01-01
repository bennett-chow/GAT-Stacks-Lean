/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConcentratedClosedCanonicalComparisonJetsTime
import RicciFlow.VolumeDichotomy.MinimalConjugatePastSelection
import RicciFlow.VolumeDichotomy.OriginalCurvatureControls
import RicciFlow.VolumeDichotomy.PositivePoleUniformEstimates
import RicciFlow.VolumeDichotomy.ConcentratedRegularSliceComparison

/-! # Canonical curvature jets on the original selected scalar limit

The selected rows, cores, buffers and limit are never reconstructed. The
past-Dirac extension is used to prove analytic moments; its transported
measure is literally the original one whenever the physical time is below
the pole, including positive physical times. Every cutoff integral is
therefore unchanged. The conclusion is the existing regular-estimate contract.
-/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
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
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Shared comparison constants and proved moments give the exact existing
consumer on the original `Z`. The extra retained jets are a literal test on
its already selected rows. -/
theorem SelectedScalarLimit.hasRegularCurvatureEstimates_of_comparison_concentrated
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) (μ : M → ℝ → Measure M) (Cj : ℕ → ℝ)
    (hCj : ∀ r, 0 < Cj r) (H : PhysicalComparisonCurvatureDerivativeBounds.{_, _, _, u} W μ Cj)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    {m h R₀ : ℝ} (hm : 0 < m) (hsmall : h ≤ m / 2)
    (p : ℕ → M) (hp : ∀ n, 0 < metricScalarAt g (p n))
    (hh : 0 < h) (hs : ∀ n, h ≤ metricScalarAt g (p n) / 2)
    (hfloor : ∀ n, m ≤ metricScalarAt g (p n))
    (hf : Tendsto (fun n => f (p n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (p n) / f (p n)) atTop (𝓝 0))
    {extra : ℕ → Set M → ℕ → Prop}
    (Z : SelectedScalarLimit W μ p hp hh hs R₀ extra)
    (hjets : ∀ᶠ n in atTop, W.retainsScalarCurvatureJets n (Z.row n)
      (closure (Z.buffer n)) (hp n) h)
    (hmom : ∀ t < h, ∃ V : ℝ, ∀ᶠ n in atTop,
      let u := localSignCenteredPotential hn (metricScalarAt g (p n)) (f (p n)) t
      let ν := transportedPoleMeasure hn μ (metricScalarAt g (p n)) h (p n) t
      Integrable (fun x => (u x) ^ 2) ν ∧ (∫ x, (u x) ^ 2 ∂ν) ≤ V) :
    HasRegularCurvatureEstimates Z.limit.strictPast := by
  obtain ⟨hCtime,hbound⟩ :=
    W.regular_chart_derivative_and_time_bounds_on_physical_limit_of_comparison_concentrated
    hdim μ Cj hCj H hsmooth hh hm hsmall (fun n => metricScalarAt g (p n)) hfloor hs p hf hq
    Z.core Z.buffer Z.domains Z.row
    ((Z.retained.and hjets).mono (fun _ hi => ⟨hi.1.1,hi.1.2.1,hi.2⟩)) hmom Z.pole_nash Z.limit
  exact ⟨Cj,closedCanonicalComparisonScalarTimeConstant Cj,hCj,hCtime,hbound⟩

/-- Appendix B curvature controls for the originally selected minimal
kernel and limit. A literal centered chart proves the required moments;
canonical closed regularity supplies all shared derivative constants.
No arbitrary-coordinate approximation, universal regularity, or Markov
assumption on the original kernel is a premise. -/
theorem original_regular_curvature_controls_of_closed_canonical_regularity_concentrated
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M)
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hsmooth : ClosedConcentratedRegularSliceComparison E N)
    {m H r R h R₀ : ℝ} (hm : 0 < m) (hfloor : ∀ y, m ≤ metricScalarAt g y)
    (hH : 0 < H) (hsmall : H < m / 4) (hh : 0 < h) (hdepth : h < H / 2)
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n))))
      x (-H) H (by linarith) r R) :
    let z := fun n => x (c.seq n)
    let pos := fun n => hm.trans_le (hfloor (z n))
    let hs : ∀ n, h ≤ metricScalarAt g (z n)/2 := fun n => by linarith [hfloor (z n)]
    ∀ Z : SelectedScalarLimit W (fun y t => κ y t) z pos hh hs R₀
      (fun n C i => W.retainsScalarCurvatureJets n i C (pos n) h),
      HasRegularCurvatureEstimates Z.limit.strictPast := by
  intro z pos hs Z
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let μ := fun y t => (κ y t : Measure M)
  let κ' := fun y => pastDiracKernel (κ y) y
  have : ∀ y, IsMarkovKernel (κ' y) := fun y => W.minimal_pastDiracKernel_isMarkov κ hmin y
  let ν := fun y t => (κ' y t : Measure M)
  have heq : ∀ y t, t < 0 → μ y t = ν y t :=
    fun y t ht => (pastDiracKernel_apply_of_neg (κ y) y ht).symm
  have hprob (y t) : IsProbabilityMeasure (ν y t) := inferInstanceAs (IsProbabilityMeasure (κ' y t))
  have hmodel := fixedModelKernelInputs_of_positiveSourceComparison hn ν hprob
    (hcompare.congr_past heq) (kernelDefectTimeMeasurability_of_kernel hn ν κ' (fun _ _ _ => rfl))
  obtain ⟨Cj,hCj,Hjets⟩ := W.exists_physical_comparison_derivative_constants_of_closed_regularity
    hdim hzero κ hcompare h17 hmin hexclude
  apply SelectedScalarLimit.hasRegularCurvatureEstimates_of_comparison_concentrated W hdim μ Cj
    hCj Hjets
    hsmooth hm (by linarith) z pos hh hs (fun n => hfloor (z n))
    (hf.comp c.seq_strict.tendsto_atTop) (hq.comp c.seq_strict.tendsto_atTop) Z
    (Z.further.mono (fun _ hi => hi.2))
  intro t ht
  obtain ⟨V,hV⟩ := c.transported_second_moments_on_window hn hdim ν hmodel hm
    (fun n => hfloor (x n)) hH hsmall hf hq ⟨hh.le,hdepth.le⟩ (sub_nonneg.mpr ht.le)
  refine ⟨V,hV.mono ?_⟩
  intro n hrow
  have hqn : h < metricScalarAt g (z n) := (hs n).trans_lt (half_lt_self (pos n))
  have hmeasure := transportedPoleMeasure_congr_past
    (hn := hn) heq hqn ht (z n)
  change Integrable _ (transportedPoleMeasure hn μ _ h (z n) t) ∧ _
  rw [hmeasure]
  exact hrow t ⟨by linarith,ht⟩

end RicciFlow.VolumeDichotomy
