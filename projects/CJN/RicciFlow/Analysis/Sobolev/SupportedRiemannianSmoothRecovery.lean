/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.SupportedRiemannianH1Recovery
import RicciFlow.Analysis.Sobolev.SupportedLipschitzApproximation

/-!
# Buffered Dirichlet membership and compact smooth H1 recovery

An actual Riemannian H1 element vanishing almost everywhere off a closed ball
belongs to the compact-smooth-test H1 closure of any larger open ball. Strong
support-preserving Lipschitz recovery and closedness of that actual subspace
prove membership; its definition then supplies compact smooth H1 recovery.
No regularity of the distance sphere or boundary trace theorem is assumed.
-/

noncomputable section
open Set Filter Metric MeasureTheory Bundle Manifold
open scoped Topology ENNReal NNReal Manifold ContDiff BoundedContinuousFunction
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Geometry.Riemannian Integral.Measure
open Analysis.Parabolic.TensorSpectral Integral.L2 Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An H1 scalar supported almost everywhere in a closed ball belongs to the
actual smooth-test Dirichlet closure of any strictly larger open ball. -/
theorem mem_scalarH10_ball_of_ae_zero_off_closedBall
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (o : M) (u : TensorH1Compl g 0 0) {a b : ℝ} (hab : a < b)
    (hsupp : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ closedBall o a → tensorH1ScalarLpNoncompact g u x = 0) :
    u ∈ scalarH10 g (ball o b) := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨f, K, hK, hc, hs, hf, v, hclass, hlim, _⟩ :=
    exists_supported_riemannian_h1_recovery g hmetric o u hac hsupp
  have hmem (n : ℕ) : v n ∈ scalarH10 g (ball o b) := by
    have hLip (x y : M) :
        edist (f n x) (f n y) ≤ (K n : ℝ≥0∞) * riemannianEDistOf g x y := by
      simpa only [hmetric] using hK n x y
    have hzero (x : M) (hx : x ∉ ball o b) : f n x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact fun h => hx (closedBall_subset_ball hcb (hs n h))
    obtain ⟨w, hw⟩ := exists_scalarH10_of_compact_lipschitz_zero_off
      g (ball o b) hLip (hc n) hzero
    have he : tensorH1ScalarLpNoncompact g (w : TensorH1Compl g 0 0) =
        tensorH1ScalarLpNoncompact g (v n) := by
      rw [hclass n]
      exact Lp.ext (hw.trans (hf n).coeFn_toLp.symm)
    have heq : (w : TensorH1Compl g 0 0) = v n :=
      tensorH1ScalarLpNoncompact_injective g he
    exact heq ▸ w.property
  exact isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall hmem)

/-- The support buffer can be retained by actual compact smooth H1 recovery. -/
theorem exists_supported_smooth_riemannian_h1_recovery
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (o : M) (u : TensorH1Compl g 0 0) {a b : ℝ} (hab : a < b)
    (hsupp : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      x ∉ closedBall o a → tensorH1ScalarLpNoncompact g u x = 0) :
    ∃ S : ℕ → SmoothCcTensorH1 g 0 0,
      (∀ n, tsupport (TensorRSField.scalar0 (S n).toCcTensor.toSection) ⊆ ball o b) ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 u) := by
  obtain ⟨_, _, _, S, hs, hlim, _⟩ := scalarH10_exists_supported_weak_gradient g u
    (mem_scalarH10_ball_of_ae_zero_off_closedBall g hmetric o u hab hsupp)
  exact ⟨S, hs, hlim⟩
end RicciFlow.Analysis.Sobolev
