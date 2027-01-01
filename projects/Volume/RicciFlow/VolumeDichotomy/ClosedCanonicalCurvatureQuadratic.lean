import RicciFlow.VolumeDichotomy.ClosedCanonicalSectionalSign
import RicciFlow.VolumeDichotomy.ZeroAVRQuadraticLimits

/-! Canonical Appendix B full quadratic limits, without universal Li–Wang regularity. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Convex
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The canonical scalar charts and horizontal sign give a full nonnegative
operator patch on the same original escaping sequence. -/
theorem CandidateCanonicalLimitWitness.exists_nonnegative_patch_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hdim : Module.finrank ℝ E = 4) {p : M} (hzero : BallVolumeRatioLimit g p 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (x : ℕ → M) (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0)) :
    ∃ m : ℝ, ∃ hm : 0 < m, ∃ hfloor : ∀ y, m ≤ metricScalarAt g y,
    ∃ h r R : ℝ, ∃ hh : 0 < h, h < m / 4 ∧ 0 < r ∧ 0 < R ∧
      ∃ (c : CenteredSmoothFlowChart (fun n => scalarBlowupMetric hn (hm.trans_le (hfloor (x n))))
        x (-h) h (by linarith) r R) (L : CenteredPotentialLine hn c),
        HasNonnegativeThreeFactorPatch hn c L := by
  obtain ⟨m,hm,hfloor,h,r,R,hh,hsmall,hr,hR,⟨c⟩⟩ :=
    W.exists_twoSided_scalar_chart_of_closed_regularity hdim hzero κ hcompare h17 hmin
      hexclude hvol x hf hq
  obtain ⟨L⟩ := centeredPotentialLineExtraction_of_normalizedGradientRicciSoliton hn hdim x m hm
    (fun n => hfloor (x n)) h r R hh hsmall c hf hq
  refine ⟨m,hm,hfloor,h,r,R,hh,hsmall,hr,hR,c,L,?_⟩
  exact L.hasNonnegativeThreeFactorPatch hn hdim x hm (fun n => hfloor (x n)) hh hsmall hf hq c
    (fun _ hA => W.horizontalSectionalLimits_posSemidef_of_closed_regularity_and_noncollapse
      hdim hzero κ hcompare h17 hmin hexclude hvol hA)

/-- For every escaping zero-AVR sequence, a converging evaluation of the
scalar-normalized four-dimensional operator on bounded bivectors has
nonnegative limit. No subsequence, eigenbasis, or convergence of the
moving tangent vectors is required as input. -/
theorem CandidateCanonicalLimitWitness.curvature_quadratic_limit_nonnegative_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (hdim : Module.finrank ℝ E = 4)
    {p₀ : M} (hzero : BallVolumeRatioLimit g p₀ 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcomparison : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (x : ℕ → M) (hx : ∀ n, 0 < metricScalarAt g (x n))
    (hf : Tendsto (fun n => f (x n)) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (x n) / f (x n)) atTop (𝓝 0))
    {d : ℕ} (A : Fin d → ℝ) (v w : (n : ℕ) → Fin d → TangentSpace 𝓘(ℝ, E) (x n))
    {B D : ℝ}
    (hb : ∀ᶠ n in atTop, let G := scaleMetric _ (hx n) g
      ∀ i, G.inner (x n) (v n i) (v n i) ≤ B ∧ G.inner (x n) (w n i) (w n i) ≤ B)
    (hl : Tendsto (fun n => algebraicCurvatureOperatorQuadraticEval
      (metricAlgebraicCurvatureTensorAt (scaleMetric _ (hx n) g) (x n)) A (v n) (w n))
      atTop (𝓝 D)) : 0 ≤ D := by
  obtain ⟨m,hm,hfloor,h,r,R,hh,_,_,_,c,L,hpatch⟩ := W.exists_nonnegative_patch_of_closed_regularity
    hdim hzero κ hcomparison h17 hmin hexclude hvol x hf hq
  apply c.quadratic_limit_nonneg (s := 0) ⟨by linarith,hh.le⟩ hpatch.center_nonnegative A v w
  · simpa only [scalarBlowupMetric,zero_div,scalarCanonicalMetric,
      canonicalMetricFamily_zero] using hb
  · simpa only [scalarBlowupMetric,zero_div,scalarCanonicalMetric,
      canonicalMetricFamily_zero] using hl

end RicciFlow.VolumeDichotomy
