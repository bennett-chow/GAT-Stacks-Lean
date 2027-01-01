import RicciFlow.VolumeDichotomy.ClosedCanonicalCurvatureQuadratic
import RicciFlow.VolumeDichotomy.RecenteredCurvatureSign

/-! Full curvature sign at the same physical recentered points. -/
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

/-- A converging four-dimensional curvature quadratic evaluation on a
recentered bounded-scalar sequence has nonnegative limit, also at scalar
limit zero. There is no assumption that the test vectors, scalar curvatures,
or base points have limits. The potential ratio is the one obtained by
lifting a positive-mass regular chart into the original model. -/
theorem CandidateCanonicalLimitWitness.recentered_curvature_limit_nonnegative_of_closed_regularity
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (hdim : Module.finrank ℝ E = 4)
    {p₀ : M} (hzero : BallVolumeRatioLimit g p₀ 0)
    (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
    (hcomparison : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    (hvol : ∃ η : ℝ, 0 < η ∧ ∀ t < 1, ScalarBallNoncollapse (scalarCanonicalMetric hn t) η)
    (q f₀ s : ℕ → ℝ) (y : ℕ → M) {m L B : ℝ} (hm : 0 < m) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hfloor : ∀ i, m ≤ q i) (hslab : ∀ i, |s i| ≤ L) (hfwd : ∀ i, s i ≤ m / 2)
    (hf : Tendsto f₀ atTop atTop) (hsmall : Tendsto (fun i => q i / f₀ i) atTop (𝓝 0))
    (hratio : Tendsto (fun i => scalarCanonicalPotential hn (s i / q i) (y i) / f₀ i) atTop (𝓝 1))
    {d : ℕ} (A : Fin d → ℝ) (v w : (i : ℕ) → Fin d → TangentSpace 𝓘(ℝ, E) (y i))
    {V D : ℝ}
    (hscalar : ∀ᶠ i in atTop, metricScalarAt
      (localSignScaledMetric hn (q i) (hm.trans_le (hfloor i)) (s i)) (y i) ≤ B)
    (hbound : ∀ᶠ i in atTop, let G := localSignScaledMetric hn (q i) (hm.trans_le (hfloor i)) (s i)
      ∀ j, G.inner (y i) (v i j) (v i j) ≤ V ∧ G.inner (y i) (w i j) (w i j) ≤ V)
    (hlim : Tendsto (fun i => algebraicCurvatureOperatorQuadraticEval
      (metricAlgebraicCurvatureTensorAt
        (localSignScaledMetric hn (q i) (hm.trans_le (hfloor i)) (s i)) (y i))
        A (v i) (w i))
        atTop (𝓝 D)) : 0 ≤ D := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let z := fun i => localSignCanonicalPoint hn (s i / q i) (y i)
  let ψ := fun i => canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1
    (canonicalFlowParameter 1 (s i / q i))
  let G := fun i => localSignScaledMetric hn (q i) (hm.trans_le (hfloor i)) (s i)
  let S := fun i => metricScalarAt (G i) (y i)
  have hz (i : ℕ) : 0 < metricScalarAt g (z i) :=
    scalar_pos_of_zero_avr_cylinder_exclusion hn hexclude
      (ballVolumeRatioLimit_all_centers hn hzero) _
  let g' := fun i => scaleMetric _ (hz i) g
  have hp (i : ℕ) := canonical_scalar_normalized_pullback hn (hm.trans_le (hfloor i))
    (show s i < q i by linarith [hfloor i,hfwd i]) (y i) (hz i)
  choose hS he using hp
  have htest (i : ℕ) := exists_scaled_curvature_probes (G i) (g' i) (ψ i) (ψ i).isLocalDiffeomorph
    (hS i) (he i) (y i) A (v i) (w i)
  choose v' w' hlen hquad using htest
  obtain ⟨hzf,hzq⟩ := localSign_canonical_recenter_sequence hn q f₀ s y hm hL hB hfloor
    (hf.eventually_gt_atTop 0) hslab hfwd hf hsmall hratio hscalar
  apply W.curvature_quadratic_limit_nonnegative_of_closed_regularity
    hdim hzero κ hcomparison h17 hmin hexclude
    hvol z hz hzf hzq A v' w' (B := Real.sqrt B * V)
  · filter_upwards [hbound,hscalar] with i hi hs
    dsimp only
    intro j
    obtain ⟨hv,hw⟩ := hlen i j
    change (g' i).inner ((ψ i) (y i)) (v' i j) (v' i j) ≤ _ ∧
      (g' i).inner ((ψ i) (y i)) (w' i j) (w' i j) ≤ _
    rw [hv,hw]
    exact ⟨mul_le_mul (Real.sqrt_le_sqrt hs) (hi j).1
      (metric_inner_self_nonneg _ _ _) (Real.sqrt_nonneg _),
      mul_le_mul (Real.sqrt_le_sqrt hs) (hi j).2
        (metric_inner_self_nonneg _ _ _) (Real.sqrt_nonneg _)⟩
  · exact hlim.congr (fun i => (hquad i).symm)

end RicciFlow.VolumeDichotomy
