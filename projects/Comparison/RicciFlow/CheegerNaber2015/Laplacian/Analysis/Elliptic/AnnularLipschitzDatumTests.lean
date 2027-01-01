/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.CompactLipschitzH1
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularTestClosedBall
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Calculus.SmoothShiftedPositiveProfile
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Sobolev.LpVaryingNormalProfiles

/-! Admissible smooth compositions of genuine annular H1 data. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Nonpositive compact Lipschitz data on both zero regions yield positive
comparison tests with compact support strictly inside the actual open annulus. -/
theorem exists_annular_lipschitz_datum_positive_tests
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (o : M)
    {f : M → ℝ} {L : ℝ≥0}
    (hf : ∀ x y, edist (f x) (f y) ≤ (L : ℝ≥0∞) * riemannianEDistOf g x y)
    (hc : HasCompactSupport f)
    (hi : ∀ x ∈ riemannianClosedBallOf g o 1, f x ≤ 0)
    (ho : ∀ x ∉ riemannianBallOf g o 2, f x ≤ 0)
    (v : TensorH1Compl g 0 0)
    (hv : (tensorH1ScalarLpNoncompact g v : M → ℝ) =ᵐ[riemannianVolumeMeasure I M g] f)
    (u : annularTensorH1Space g o) :
    ∃ (W : ℕ → SmoothCcTensorH1 g 0 0) (C : ℝ),
      (∀ n, ‖smoothToTensorH1Compl g 0 0 (W n)‖ ≤ C) ∧
      (∀ n, tsupport (TensorRSField.scalar0 (W n).toCcTensor.toSection) ⊆
        {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2}) ∧
      (∀ n x, 0 ≤ TensorRSField.scalar0 (W n).toCcTensor.toSection x) ∧
      Tendsto (fun n => tensorH1ScalarLpNoncompact g
        (smoothToTensorH1Compl g 0 0 (W n))) atTop
        (𝓝 ((LipschitzWith.id.max_const (0 : ℝ)).compLp (max_self (0 : ℝ))
          (tensorH1ScalarLpNoncompact g (v + u)))) := by
  classical
  let J := tensorH1ScalarLpNoncompact g
  let ι := smoothToTensorH1Compl g 0 0
  let μ := riemannianVolumeMeasure I M g
  obtain ⟨S, Cs, hSn, hSe, hSlim⟩ :=
    exists_bounded_smooth_tensor_approx_of_compact_lipschitz g hf hc
  obtain ⟨z, hz, hzlim⟩ := mem_closure_iff_seq_limit.mp u.property
  choose T hT hTz using hz
  have hTlim : Tendsto (fun n => ι (T n)) atTop (𝓝 (u : TensorH1Compl g 0 0)) := by
    have heq (n : ℕ) : ι (T n) = z n := hTz n
    simpa only [heq] using hzlim
  obtain ⟨Ct, hCt⟩ := hTlim.cauchySeq.isBounded_range.exists_norm_le
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  let φ (n : ℕ) (t : ℝ) : ℝ := Real.smoothPositiveProfile (ε n)
    (t - 2 / ((n : ℝ) + 1))
  have hφs (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    (Real.smoothPositiveProfile_contDiff (ε n)).comp (contDiff_id.sub contDiff_const)
  have hφ0 (n : ℕ) : φ n 0 = 0 :=
    Real.smoothPositiveProfile_eq_zero (hε n) (by
      have hpos : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
      linarith)
  have hφL (n : ℕ) : LipschitzWith 1 (φ n) := by
    have hs : LipschitzWith 1 (fun t : ℝ => t - 2 / ((n : ℝ) + 1)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp only [dist_sub_right, NNReal.coe_one, one_mul, le_refl]
    simpa only [one_mul, Function.comp_def] using
      (Real.smoothPositiveProfile_lipschitz (ε n)).comp hs
  let W (n : ℕ) := scalarTensorSmoothComp g (φ n) (hφs n) (hφ0 n) (S n + T n)
  have hWscalar (n : ℕ) : TensorRSField.scalar0 (W n).toCcTensor.toSection = fun x =>
      φ n (TensorRSField.scalar0 (S n).toCcTensor.toSection x +
        TensorRSField.scalar0 (T n).toCcTensor.toSection x) := by
    rw [scalarTensorSmoothComp_scalar, SmoothCcTensorH1.toCcTensor_add,
      SmoothCcTensor.toSection_add, TensorRSField.scalar0_add]
    rfl
  have hWnorm (n : ℕ) : ‖ι (W n)‖ ≤ Cs + Ct := by
    have hh := scalarTensorSmoothComp_norm_le g (φ n) (hφs n) (hφ0 n) (hφL n)
      (S n + T n)
    simp only [NNReal.coe_one, one_mul, map_add] at hh
    exact hh.trans ((norm_add_le _ _).trans (add_le_add (hSn n)
      (hCt _ (mem_range_self n))))
  have hWsupport (n : ℕ) : tsupport (TensorRSField.scalar0 (W n).toCcTensor.toSection) ⊆
      {x | (riemannianEDistOf g o x).toReal ∈ Ioo 1 2} := by
    let a : M → ℝ := fun x => TensorRSField.scalar0 (S n).toCcTensor.toSection x +
      TensorRSField.scalar0 (T n).toCcTensor.toSection x
    have hac : Continuous a :=
      (TensorRSField.scalar0_smooth (S n).toCcTensor.toSection).continuous.add
        (TensorRSField.scalar0_smooth (T n).toCcTensor.toSection).continuous
    have hsupp : tsupport (TensorRSField.scalar0 (W n).toCcTensor.toSection) ⊆
        {x | 2 / ((n : ℝ) + 1) ≤ a x} := by
      apply closure_minimal _ (isClosed_le continuous_const hac)
      intro x hx
      by_contra hxa
      apply hx
      rw [hWscalar]
      exact Real.smoothPositiveProfile_eq_zero (hε n) (by
        change a x - 2 / ((n : ℝ) + 1) ≤ 0
        exact sub_nonpos.mpr (le_of_not_ge hxa))
    intro x hx
    have hax : 2 / ((n : ℝ) + 1) ≤ a x := hsupp hx
    have hse : TensorRSField.scalar0 (S n).toCcTensor.toSection x < f x + ε n := by
      have hh := (abs_lt.mp (hSe n x)).2
      change _ < _ + 1 / ((n : ℝ) + 1)
      linarith
    have hnotinner : x ∉ riemannianClosedBallOf g o 1 := by
      intro hxi
      have htzero := annular_tensor_test_zero_inner_closed_ball g hg o (hT n) hxi
      dsimp only [a] at hax
      rw [htzero, add_zero] at hax
      have hfx := hi x hxi
      have he := hε n
      dsimp only [ε] at hse he
      rw [show 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) by ring] at hax
      linarith
    have houter : x ∈ riemannianBallOf g o 2 := by
      by_contra hxo
      have htzero : TensorRSField.scalar0 (T n).toCcTensor.toSection x = 0 := by
        by_contra hnz
        exact hxo ((hT n).1 hnz)
      dsimp only [a] at hax
      rw [htzero, add_zero] at hax
      have hfx := ho x hxo
      have he := hε n
      dsimp only [ε] at hse he
      rw [show 2 / ((n : ℝ) + 1) = 2 * (1 / ((n : ℝ) + 1)) by ring] at hax
      linarith
    refine ⟨?_, ENNReal.toReal_lt_of_lt_ofReal houter⟩
    apply lt_of_not_ge
    intro hle
    exact hnotinner ((ENNReal.le_ofReal_iff_toReal_le (riemannianEDistOf_ne_top g o x)
      (by norm_num)).mpr hle)
  have hWnonneg (n : ℕ) (x : M) : 0 ≤ TensorRSField.scalar0 (W n).toCcTensor.toSection x := by
    rw [hWscalar]
    exact (Real.smoothPositiveProfile_bounds (hε n) _).1
  have hJS : Tendsto (fun n => J (ι (S n))) atTop (𝓝 (J v)) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mpr
    refine hSlim.congr' (Eventually.of_forall fun n => ?_)
    apply eLpNorm_congr_ae
    have ha : (J (ι (S n)) : M → ℝ) =ᵐ[μ]
        TensorRSField.scalar0 (S n).toCcTensor.toSection := by
      dsimp only [J, ι]
      rw [tensorH1ScalarLpNoncompact_smooth]
      exact MemLp.coeFn_toLp (SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2)
    filter_upwards [ha, hv] with x hx hy
    change J v x = f x at hy
    simp only [Pi.sub_apply, hx, hy]
  have hsum : Tendsto (fun n => J (ι (S n + T n))) atTop (𝓝 (J (v + u))) := by
    simpa only [map_add, Function.comp_def] using
      hJS.add (J.continuous.continuousAt.tendsto.comp hTlim)
  have hcomp := tendsto_compLp_of_normal_profiles_and_inputs hφL hφ0
    (LipschitzWith.id.max_const (0 : ℝ)) (max_self (0 : ℝ))
    Real.smoothPositiveProfile_shifted_tendsto hsum
  refine ⟨W, Cs + Ct, hWnorm, hWsupport, hWnonneg, ?_⟩
  have heq (n : ℕ) : tensorH1ScalarLpNoncompact g
      (smoothToTensorH1Compl g 0 0 (W n)) =
      (hφL n).compLp (hφ0 n) (J (ι (S n + T n))) :=
    scalarTensorSmoothComp_scalarLp g (φ n) (hφs n) (hφ0 n) (hφL n) (S n + T n)
  simpa only [heq] using hcomp
end DifferentialGeometry
