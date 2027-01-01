import Continuation.DiracNativeApproximation.SpinorPairing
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

/-- The already supplied native parametrix family has the actual approximate-identity pairing.
Its original radius, cutoff, coefficient maps and diagonal identity are retained. -/
theorem tendsto_integral_nativeGaussian_pairing (c : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (ρ : ℝ) (W : Set (M × M)),
    (∀ x : M, IsNormalDomain I M x (Metric.ball 0 (8 * ρ))) →
    (∀ q ∈ W, q.2 ∈ riemannianExp I M q.1 '' Metric.ball 0 (8 * ρ)) →
    ∀ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
    (∀ᶠ q in 𝓝ˢ (diagonal M), η q = 1) → tsupport η ⊆ W →
    ∀ B : ℕ → ∀ q : M × M, s.spinorCore.Fiber q.1 →L[ℂ] s.spinorCore.Fiber q.2,
    (∀ x, B 0 (x, x) = ContinuousLinearMap.id ℂ (s.spinorCore.Fiber x)) →
    (∀ n, Continuous (fun z : TotalSpace S s.spinorCore.Fiber × M =>
      (⟨z.2, η (z.1.proj, z.2) • B n (z.1.proj, z.2) z.1.2⟩ :
        TotalSpace S s.spinorCore.Fiber))) →
    ∀ (N : ℕ) (x : M) (v : s.spinorCore.Fiber x) (ζ : ∀ y, s.spinorCore.Fiber y),
    Continuous (fun y => TotalSpace.mk' S y (ζ y)) →
    Tendsto (fun t : ℝ => ∫ y, s.spinorHermitianFiber y (ζ y)
      (η (x, y) • bundleGaussianPolynomial 4
        (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
        (fun k w => B k (x, w) v) N t y) ∂s.metricVolume)
      (𝓝[>] 0) (𝓝 (s.spinorHermitianFiber x (ζ x) v)) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro ρ W hn hi η hηone hηsupp B hB0 hB N x v ζ hζ
  have hηx : η (x, x) = 1 :=
    (hηone.filter_mono (nhds_le_nhdsSet (show (x, x) ∈ diagonal M from rfl))).self_of_nhds
  have hslice : tsupport (fun y => η (x, y)) ⊆ {y | (x, y) ∈ tsupport η} :=
    closure_minimal (fun y hy => subset_tsupport η hy)
      ((isClosed_tsupport η).preimage (continuous_const.prodMk continuous_id))
  have hsupp : tsupport (fun y => η (x, y)) ⊆
      riemannianExp I M x '' Metric.ball 0 (8 * ρ) :=
    fun y hy => hi (x, y) (hηsupp (hslice hy))
  have hb0 : B 0 (x, x) v = v := by rw [hB0]; rfl
  have hb (k : ℕ) : Continuous (fun y =>
      TotalSpace.mk' S (E := s.spinorCore.Fiber) y (η (x, y) • B k (x, y) v)) :=
    (hB k).comp (continuous_const (y := (⟨x, v⟩ : TotalSpace S s.spinorCore.Fiber))
      |>.prodMk continuous_id)
  exact tendsto_integral_cutoffGaussian_spinor_pairing c x (8 * ρ) (hn x)
    (fun y => η (x, y)) hηx hsupp (fun k w => B k (x, w) v) N v hb0
    (fun k _ => hb k) ζ hζ

end Smoothability.SpinSpinCCompatibility
