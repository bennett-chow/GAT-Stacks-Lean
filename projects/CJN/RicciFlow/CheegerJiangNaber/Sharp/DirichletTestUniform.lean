/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.DirichletPoincareUniform

/-! Uniform geometric Dirichlet test inequalities from an actual exterior point. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace CheegerJiangNaber
open DifferentialGeometry Integral.Measure Geometry.Operator Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every compact smooth test in a Ricci-controlled ball satisfies the same
explicit dimension-only coefficient times radius squared. The exterior point
excludes a ball equal to the entire compact manifold. -/
theorem uniform_ball_test_energy
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hscale : δ * (3 * R) ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (o y : M) (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f)
    (hfR : Function.support f ⊆ riemannianBallOf g o R) :
    (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤
      (dirichletPoincareConstant (Module.finrank ℝ E) * R ^ 2) *
        ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨z, hz⟩ := exists_riemannian_point_at_distance g hg o y (by positivity) hy
  let A := riemannianBallOf g z (R / 2)
  let B := riemannianBallOf g o (3 * R)
  have hAm : MeasurableSet A :=
    (isOpen_lt (continuous_riemannianEDist g z) continuous_const).measurableSet
  have hA := riemannianBall_volume_ne_zero_ne_top g hg z (by positivity : 0 < R / 2)
  have hA0 : 0 < (riemannianVolumeMeasure I M g).real A := ENNReal.toReal_pos hA.1 hA.2
  have hAB : A ⊆ B := by
    intro x hx
    change riemannianEDistOf g o x < ENNReal.ofReal (3 * R)
    change riemannianEDistOf g z x < ENNReal.ofReal (R / 2) at hx
    calc
      _ ≤ riemannianEDistOf g o z + riemannianEDistOf g z x :=
        riemannianEDistOf_triangle g o z x
      _ ≤ ENNReal.ofReal (2 * R) + ENNReal.ofReal (R / 2) := by
        rw [hz]
        exact add_le_add le_rfl hx.le
      _ = ENNReal.ofReal (2 * R + R / 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hdisj : Disjoint A (riemannianBallOf g o R) := by
    apply disjoint_left.mpr
    intro x hxA hxR
    change riemannianEDistOf g z x < ENNReal.ofReal (R / 2) at hxA
    change riemannianEDistOf g o x < ENNReal.ofReal R at hxR
    have hh : ENNReal.ofReal (2 * R) < ENNReal.ofReal (2 * R) := by
      calc
        _ = riemannianEDistOf g o z := hz.symm
        _ ≤ riemannianEDistOf g o x + riemannianEDistOf g x z :=
          riemannianEDistOf_triangle g o x z
        _ < ENNReal.ofReal R + ENNReal.ofReal (R / 2) :=
          ENNReal.add_lt_add hxR (by rwa [riemannianEDistOf_comm])
        _ = ENNReal.ofReal (R + R / 2) := by
          rw [ENNReal.ofReal_add hR.le (by positivity)]
        _ < _ := (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    exact lt_irrefl _ hh
  have hRicLocal : ricciBoundedBelowOn g (riemannianBallOf g o (3 * (3 * R)))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(δ ^ 2))) := by
    intro x _hx v
    simpa only [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one,
      mul_neg, neg_mul] using hRic x v
  have hfB : Function.support f ⊆ riemannianBallOf g o (3 * R) :=
    hfR.trans (riemannianBallOf_mono g o (by linarith))
  have hfA : EqOn f (fun _ => 0) A := by
    intro x hx
    by_contra hne
    exact Set.disjoint_left.mp hdisj hx (hfR hne)
  have ht := anchored_test_energy_bound g hg hn o hδ (by positivity : 0 < 3 * R)
    hRicLocal A hAm hAB hA0 hf hfc hfB hfA
  have hcoef := anchoredPoincareFactor_le_dirichletConstant g hg hδ hR hscale hRic o z hz
  exact ht.trans (mul_le_mul_of_nonneg_right hcoef
    (integral_nonneg fun x => metric_inner_self_nonneg g x (gradFun g f x)))

/-- The same dimension-only coefficient controls all canonical Dirichlet tests. -/
theorem uniform_ball_dirichlet_test_bound [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) {δ R : ℝ} (hδ : 0 ≤ δ) (hR : 0 < R)
    (hscale : δ * (3 * R) ≤ 1)
    (hRic : RicciBoundedBelow g (-((Module.finrank ℝ E : ℝ) - 1) * δ ^ 2))
    (o y : M) (hy : 2 * R ≤ (riemannianEDistOf g o y).toReal)
    (S : Analysis.Parabolic.TensorSpectral.SmoothCcTensorH1 g 0 0)
    (hS : S ∈ Analysis.Parabolic.TensorSpectral.smoothScalarTestsOn g (riemannianBallOf g o R)) :
    ‖S.toCcTensor‖ ^ 2 ≤ (dirichletPoincareConstant (Module.finrank ℝ E) * R ^ 2) *
      ‖Analysis.Parabolic.TensorSpectral.covGrad g 0 0 S.toCcTensor‖ ^ 2 := by
  exact RicciFlow.Analysis.Elliptic.dirichlet_test_bound_of_scalar_energy g
    (riemannianBallOf g o R) (uniform_ball_test_energy g hg hn hδ hR hscale hRic o y hy) S hS

end CheegerJiangNaber
