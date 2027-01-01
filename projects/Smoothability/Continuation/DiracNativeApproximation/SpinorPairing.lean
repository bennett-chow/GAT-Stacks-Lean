import Continuation.DiracNativeApproximation.NormalLimit
import Continuation.DiracResidualContinuity.GeneralContinuity
import Continuation.DiracGaussianCutoff.NativeFamily

/-! Approximation against the original continuous spinor Hermitian pairings. -/
noncomputable section
open Bundle Set Filter MeasureTheory IndexTheory.Index TauCeti.Manifold
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {s : TangentSpinLift I M}

private abbrev consumerSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
attribute [local instance] consumerSpinorNorm
private abbrev consumerSpinorRealSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
attribute [local instance] consumerSpinorRealSpace
private local instance consumerSpinorComplexSpace (x : M) : NormedSpace ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ S)
private local instance consumerSpinorTower (x : M) :
    IsScalarTower ℝ ℂ (s.spinorCore.Fiber x) := inferInstanceAs (IsScalarTower ℝ ℂ S)
private local instance consumerSpinorFinite (x : M) : FiniteDimensional ℂ (s.spinorCore.Fiber x) :=
  inferInstanceAs (FiniteDimensional ℂ S)
private local instance consumerSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance consumerSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance consumerSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- The supplied native cutoff Gaussian recovers its original source value against every
continuous original spinor section, in the original Hermitian pairing and metric measure. -/
theorem tendsto_integral_cutoffGaussian_spinor_pairing (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (x : M) (R : ℝ), IsNormalDomain I M x (Metric.ball 0 R) →
    ∀ (η : M → ℝ), η x = 1 → tsupport η ⊆ riemannianExp I M x '' Metric.ball 0 R →
    ∀ (b : ℕ → ∀ y, s.spinorCore.Fiber y) (N : ℕ) (v : s.spinorCore.Fiber x), b 0 x = v →
    (∀ k ∈ Finset.range (N + 1), Continuous (fun y => TotalSpace.mk' S y (η y • b k y))) →
    ∀ (ζ : ∀ y, s.spinorCore.Fiber y), Continuous (fun y => TotalSpace.mk' S y (ζ y)) →
    Tendsto (fun t : ℝ => ∫ y, s.spinorHermitianFiber y (ζ y)
      (η y • bundleGaussianPolynomial 4 (normalPhase (I := I) x (Metric.ball 0 R)) b N t y)
        ∂s.metricVolume) (𝓝[>] 0) (𝓝 (s.spinorHermitianFiber x (ζ x) v)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro x R hn η hηx hηsupp b N v hb0 hb ζ hζ
  let g := fun k y => s.spinorHermitianFiber y (ζ y) (η y • b k y)
  have hg (k : ℕ) (hk : k ∈ Finset.range (N + 1)) : Continuous (g k) :=
    s.continuous_spinorHermitianFiber_totalSpace hζ (hb k hk)
  have hgs (k : ℕ) : tsupport (g k) ⊆ riemannianExp I M x '' Metric.ball 0 R := by
    apply Set.Subset.trans ?_ hηsupp
    apply closure_minimal ?_ (isClosed_tsupport η)
    intro y hy
    apply subset_tsupport η
    intro hzero
    apply hy
    simp only [g, hzero, zero_smul, map_zero]
  have hlim := tendsto_integral_normalPhase_polynomial c x R hn g N hg (fun k _ => hgs k)
  have hg0 : g 0 x = s.spinorHermitianFiber x (ζ x) v := by
    simp only [g, hηx, one_smul, hb0]
  rw [hg0] at hlim
  apply hlim.congr'
  apply Eventually.of_forall
  intro t
  apply integral_congr_ae
  filter_upwards with y
  let l := (s.spinorHermitianFiber y (ζ y)).restrictScalars ℝ
  change _ = l (η y • bundleGaussianPolynomial 4
    (normalPhase (I := I) x (Metric.ball 0 R)) b N t y)
  dsimp only [bundleGaussianPolynomial]
  symm
  rw [smul_comm (η y), map_smul]
  congr 1
  rw [Finset.smul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_comm (η y), map_smul]
  rfl

end Smoothability.SpinSpinCCompatibility
