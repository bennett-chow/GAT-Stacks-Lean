/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RiemannianCheegerEnergy
import RicciFlow.Analysis.Estimates.MetricTestRecovery
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Elliptic.AnnularSmoothContraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence


/-! The full finite Cheeger-energy domain on a proper smooth Riemannian member.
Expanding compact Lipschitz cutoffs lift every scalar L2 Lipschitz function
with finite actual gradient energy into the canonical H1 completion. A bounded
Hilbert graph limit then lifts the finite tail of the actual Cheeger recovery
sequence. The exact energy identification uses the canonical scalar map.

No finite total volume, positive dimension, curvature bound, or boundedness of
the Lipschitz input is required. Properness supplies compact cutoff supports.
This is a fixed-member result, not convergence between different spaces. -/

noncomputable section
open Set Metric Filter Bundle Manifold MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology BoundedContinuousFunction
  RealInnerProductSpace InnerProductSpace
namespace RicciFlow.Analysis.Sobolev
open DifferentialGeometry Geometry.Operator Geometry.Riemannian Integral.Measure
open Analysis.Parabolic.TensorSpectral Integral.L2 Tensor0SBundle
open Analysis.Sobolev.IntrinsicLp Analysis.Sobolev.Chart
open RicciFlow.Analysis.Estimates
section RiemannianMembers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem normGradSq_mul_cutoff_le
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f χ : M → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hχ : LipschitzWith 1 χ) (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      normGradSqFun g (fun y => χ y * f y) x ≤
        2 * normGradSqFun g f x + 2 * f x ^ 2 := by
  have hLf : ∀ x y, edist (f x) (f y) ≤ (K : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [← hmetric] using hf x y
  have hLχ : ∀ x y, edist (χ x) (χ y) ≤ (1 : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [← hmetric, ENNReal.coe_one] using hχ x y
  filter_upwards [ae_mdiff_of_lip g hLf, ae_mdiff_of_lip g hLχ] with x hfx hχx
  have hmul : gradFun g (fun y => χ y * f y) x =
      χ x • gradFun g f x + f x • gradFun g χ x := gradientFun_mul g hχx hfx
  have hgrad : normGradSqFun g χ x ≤ 1 := by
    have h := grad_norm_le_lip_all g hLχ (x := x)
    change Real.sqrt (normGradSqFun g χ x) ≤ (1 : ℝ) at h
    nlinarith [Real.sq_sqrt (normGradSqFun_nonneg g χ x),
      Real.sqrt_nonneg (normGradSqFun g χ x)]
  have hpos := metric_inner_self_nonneg g x
    (χ x • gradFun g f x - f x • gradFun g χ x)
  simp only [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul] at hpos
  rw [g.symm x (gradFun g χ x) (gradFun g f x)] at hpos
  dsimp only [normGradSqFun]
  rw [hmul]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [g.symm x (gradFun g χ x) (gradFun g f x)]
  have hχsq : χ x ^ 2 ≤ 1 := by nlinarith [(hχ01 x).1, (hχ01 x).2]
  have h1 := mul_nonneg (sub_nonneg.mpr hχsq) (normGradSqFun_nonneg g f x)
  have h2 := mul_nonneg (sub_nonneg.mpr hgrad) (sq_nonneg (f x))
  dsimp only [normGradSqFun] at h1 h2
  nlinarith only [hpos, h1, h2]

private theorem norm_toLp_sq_eq_integral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp hf] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem tendsto_toLp_cutoff
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} (hf : MemLp f 2 μ)
    {χ : ℕ → X → ℝ} (hχ01 : ∀ n x, χ n x ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ x, ∀ᶠ n in atTop, χ n x = 1)
    (hm : ∀ n, MemLp (fun x => χ n x * f x) 2 μ) :
    Tendsto (fun n => (hm n).toLp (fun x => χ n x * f x)) atTop (𝓝 (hf.toLp f)) := by
  let F : ℕ → X → ℝ := fun n x => (χ n x * f x - f x) ^ 2
  have hF : ∀ n, AEStronglyMeasurable (F n) μ := fun n =>
    ((hm n).aestronglyMeasurable.sub hf.aestronglyMeasurable).pow 2
  have hbound (n : ℕ) : ∀ᵐ x ∂μ, ‖F n x‖ ≤ f x ^ 2 := by
    apply Eventually.of_forall
    intro x
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hχsq : (χ n x - 1) ^ 2 ≤ 1 := by nlinarith [(hχ01 n x).1, (hχ01 n x).2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hχsq) (sq_nonneg (f x))]
  have hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (0 : ℝ)) := by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    filter_upwards [hχone x] with n hn
    simp only [F, hn, one_mul, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hInt : Tendsto (fun n => ∫ x, F n x ∂μ) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun x => f x ^ 2) hF hf.integrable_sq hbound hpoint
  have he (n : ℕ) :
      ‖(hm n).toLp (fun x => χ n x * f x) - hf.toLp f‖ ^ 2 = ∫ x, F n x ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hm n).toLp (fun x => χ n x * f x)) (hf.toLp f),
      MemLp.coeFn_toLp (hm n), MemLp.coeFn_toLp hf] with x hx hn hx'
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, hx]
    simp only [Pi.sub_apply, hn, hx', F]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := Real.continuous_sqrt.tendsto 0 |>.comp hInt
  change Tendsto (fun n => Real.sqrt (∫ x, F n x ∂μ)) atTop (𝓝 (Real.sqrt 0)) at hs
  simpa only [← he, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using hs

private theorem exists_tensorH1_of_lipschitz_at_basepoint [ProperSpace M]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (o : M) (f : M → ℝ) {K : ℝ≥0} (hLip : LipschitzWith K f)
    (hf : MemLp f 2 (riemannianVolumeMeasure I M g))
    (hgi : Integrable (normGradSqFun g f) (riemannianVolumeMeasure I M g)) :
    ∃ u : TensorH1Compl g 0 0, tensorH1ScalarLpNoncompact g u = hf.toLp f := by
  let μ := riemannianVolumeMeasure I M g
  let A := tensorH1ScalarLpNoncompact g
  let : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hc (n : ℕ) := exists_lipschitz_radial_cutoff o
    (show (n : ℝ) < (n : ℝ) + 1 by linarith) (isCompact_closedBall o ((n : ℝ) + 1))
  choose χ hχ hχc hχsupp hχ01 hχone using hc
  have hχLip (n : ℕ) : LipschitzWith 1 (χ n) := by
    simpa only [add_sub_cancel_left, div_one, Real.toNNReal_one] using hχ n
  let F : ℕ → M → ℝ := fun n x => χ n x * f x
  have hnorm (n : ℕ) (x : M) : ‖F n x‖ ≤ ‖f x‖ := by
    dsimp only [F]
    rw [norm_mul, Real.norm_of_nonneg (hχ01 n x).1]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ01 n x).2 (norm_nonneg (f x))
  have hm (n : ℕ) : MemLp (F n) 2 μ := hf.mono
    ((hχLip n).continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (Eventually.of_forall (hnorm n))
  have hevent (x : M) : ∀ᶠ n in atTop, χ n x = 1 := by
    obtain ⟨N, hN⟩ := exists_nat_ge (dist x o)
    filter_upwards [eventually_ge_atTop N] with n hn
    apply hχone n x
    change dist x o ≤ (n : ℝ)
    exact hN.trans (by exact_mod_cast hn)
  have hscalar := tendsto_toLp_cutoff hf hχ01 hevent hm
  let C (n : ℕ) : ℝ≥0 := ‖f o‖₊ + K * (n + 1)
  have hsupport (n : ℕ) (x : M) (hx : x ∈ tsupport (χ n)) : ‖f x‖ ≤ C n := by
    have hdist : dist x o ≤ (n : ℝ) + 1 := hχsupp n hx
    have hnorm' : ‖f x‖ ≤ ‖f x - f o‖ + ‖f o‖ := by
      calc
        ‖f x‖ = ‖(f x - f o) + f o‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    have hd := hLip.dist_le_mul x o
    rw [dist_eq_norm] at hd
    have ht := mul_le_mul_of_nonneg_left hdist K.coe_nonneg
    dsimp only [C]
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
      coe_nnnorm]
    linarith
  have hFLip (n : ℕ) : LipschitzWith (C n + K) (F n) := by
    have h := lipschitzWith_mul_of_support_bound (A := 1) (B := C n)
      (hχLip n) hLip (fun x => by
        simpa only [Real.norm_of_nonneg (hχ01 n x).1, NNReal.coe_one] using (hχ01 n x).2)
      (hsupport n)
    simpa only [one_mul, mul_one] using h
  have hFi (n : ℕ) : ∀ x y, edist (F n x) (F n y) ≤
      ((C n + K : ℝ≥0) : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [← hmetric] using hFLip n x y
  have hFc (n : ℕ) : HasCompactSupport (F n) := (hχc n).mul_right
  choose u hu using fun n => exists_tensorH1_of_compact_lipschitz g (hFi n) (hFc n)
  have hAu (n : ℕ) : A (u n) = (hm n).toLp (F n) := by
    apply Lp.ext
    exact (hu n).trans (MemLp.coeFn_toLp (hm n)).symm
  have hAnorm (n : ℕ) : ‖A (u n)‖ ≤ ‖hf.toLp f‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu n, MemLp.coeFn_toLp hf] with x hx hy
    rw [show A (u n) x = F n x from hx, hy]
    exact hnorm n x
  have hD (n : ℕ) : ‖tensorCovGradL2Compl g 0 0 (u n)‖ ^ 2 ≤
      2 * (∫ x, normGradSqFun g f x ∂μ) + 2 * ‖hf.toLp f‖ ^ 2 := by
    rw [tensorH1_compact_lipschitz_self_energy g (hFi n) (hFc n) (u n) (hu n)]
    have hp := normGradSq_mul_cutoff_le g hmetric hLip (hχLip n) (hχ01 n)
    have hi := integrable_normGradSq_compact_lipschitz g (hFi n) (hFc n)
    have hsum := (hgi.const_mul 2).add (hf.integrable_sq.const_mul 2)
    have h := integral_mono_ae hi hsum hp
    simp only [Pi.add_apply] at h
    rw [integral_add (hgi.const_mul 2) (hf.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul, ← norm_toLp_sq_eq_integral_sq hf] at h
    exact h
  have hU (n : ℕ) : ‖u n‖ ≤ 3 * ‖hf.toLp f‖ ^ 2 +
      2 * (∫ x, normGradSqFun g f x ∂μ) + 1 := by
    have he := tensorH1_scalar_derivative_norm_sq g (u n)
    have hA := hAnorm n
    have hd := hD n
    have h0 : 0 ≤ ∫ x, normGradSqFun g f x ∂μ :=
      integral_nonneg (normGradSqFun_nonneg g f)
    change ‖u n‖ ^ 2 = ‖A (u n)‖ ^ 2 + _ at he
    nlinarith [norm_nonneg (A (u n)), norm_nonneg (hf.toLp f),
      sq_nonneg (‖u n‖ - 1 / 2)]
  have hAlim : Tendsto (fun n => A (u n)) atTop (𝓝 (hf.toLp f)) := by
    simpa only [hAu] using hscalar
  obtain ⟨v, hv, _, _⟩ := Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit
    A (0 : TensorH1Compl g 0 0 →L[ℝ] ℝ) u hU hAlim
    (tendsto_const_nhds (x := (0 : ℝ))) (fun _ => by simp)
  exact ⟨v, hv⟩

private theorem exists_tensorH1_of_lipschitz_of_proper [ProperSpace M]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (f : M → ℝ) {K : ℝ≥0} (hLip : LipschitzWith K f)
    (hf : MemLp f 2 (riemannianVolumeMeasure I M g))
    (hgi : Integrable (normGradSqFun g f) (riemannianVolumeMeasure I M g)) :
    ∃ u : TensorH1Compl g 0 0, tensorH1ScalarLpNoncompact g u = hf.toLp f := by
  cases isEmpty_or_nonempty M with
  | inl hM =>
    let : IsEmpty M := hM
    refine ⟨0, ?_⟩
    apply Lp.ext
    exact Eventually.of_forall fun x => isEmptyElim x
  | inr hM =>
    exact exists_tensorH1_of_lipschitz_at_basepoint g hmetric
      (Classical.choice hM) f hLip hf hgi

private theorem exists_tensorH1_of_cheegerEnergy_ne_top_of_proper [ProperSpace M]
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hu : cheegerEnergy (riemannianVolumeMeasure I M g) u ≠ (∞ : ℝ≥0∞)) :
    ∃ v : TensorH1Compl g 0 0, tensorH1ScalarLpNoncompact g v = u := by
  let μ := riemannianVolumeMeasure I M g
  let A := tensorH1ScalarLpNoncompact g
  obtain ⟨f, K, hLip, hf, hlim, hE⟩ := exists_cheegerEnergy_recovery u hu
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hE.eventually (Iio_mem_nhds (lt_top_iff_ne_top.mpr hu)))
  have hfinite (n : ℕ) : lipschitzPreEnergy μ (f (n + N)) ≠ (∞ : ℝ≥0∞) :=
    (hN (n + N) (Nat.le_add_left N n)).ne
  have hgrad (n : ℕ) : Integrable (normGradSqFun g (f (n + N))) μ := by
    have hLf : ∀ x y, edist (f (n + N) x) (f (n + N) y) ≤
        (K (n + N) : ℝ≥0∞) * riemannianEDistOf g x y := by
      intro x y
      simpa only [← hmetric] using hLip (n + N) x y
    have hsfin : (∫⁻ x, Metric.asymptoticLipschitz (f (n + N)) x ^ 2 ∂μ) ≠ (∞ : ℝ≥0∞) := by
      intro h
      have ht := hfinite n
      simp [lipschitzPreEnergy, h] at ht
    apply (lintegral_ofReal_ne_top_iff_integrable
      (normGradSqFun_aestronglyMeasurable_noncompact g (ae_mdiff_of_lip g hLf))
      (Eventually.of_forall (normGradSqFun_nonneg g _))).mp
    exact ne_top_of_le_ne_top hsfin
      (lintegral_normGradSq_le_lintegral_asymptoticLipschitz_sq g hmetric _ μ)
  choose v hv using fun n => exists_tensorH1_of_lipschitz_of_proper
    g hmetric (f (n + N)) (hLip (n + N)) (hf (n + N)) (hgrad n)
  have hAlim : Tendsto (fun n => A (v n)) atTop (𝓝 u) := by
    apply (hlim.comp (tendsto_add_atTop_nat N)).congr'
    exact Eventually.of_forall fun n => (hv n).symm
  have hElim : Tendsto (fun n => (lipschitzPreEnergy μ (f (n + N))).toReal)
      atTop (𝓝 (cheegerEnergy μ u).toReal) :=
    (ENNReal.tendsto_toReal hu).comp (hE.comp (tendsto_add_atTop_nat N))
  obtain ⟨C, hC⟩ := hAlim.cauchySeq.isBounded_range.exists_norm_le
  obtain ⟨B, hB⟩ := hElim.cauchySeq.isBounded_range.exists_norm_le
  have hCB (n : ℕ) : ‖A (v n)‖ ≤ C := hC _ (mem_range_self n)
  have hEB (n : ℕ) : (lipschitzPreEnergy μ (f (n + N))).toReal ≤ B :=
    (le_abs_self _).trans (hB _ (mem_range_self n))
  have hD (n : ℕ) : ‖tensorCovGradL2Compl g 0 0 (v n)‖ ^ 2 ≤ 2 * B := by
    have h := cheegerEnergy_le_lipschitzPreEnergy (f (n + N)) (hLip (n + N)) (hf (n + N))
    rw [← hv n, cheegerEnergy_tensorH1ScalarLp_eq g hmetric] at h
    have ht := ENNReal.toReal_mono (hfinite n) h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (sq_nonneg _)] at ht
    linarith [hEB n]
  have hV (n : ℕ) : ‖v n‖ ≤ C ^ 2 + 2 * B + 1 := by
    have he := tensorH1_scalar_derivative_norm_sq g (v n)
    change ‖v n‖ ^ 2 = ‖A (v n)‖ ^ 2 + _ at he
    have hA := hCB n
    have hd := hD n
    nlinarith [norm_nonneg (A (v n)), sq_nonneg (‖v n‖ - 1 / 2)]
  obtain ⟨w, hw, _, _⟩ := Analysis.InnerProductSpace.exists_preimage_of_bounded_graph_limit
    A (0 : TensorH1Compl g 0 0 →L[ℝ] ℝ) v hV hAlim
    (tendsto_const_nhds (x := (0 : ℝ))) (fun _ => by simp)
  exact ⟨w, hw⟩

private theorem tensorH1_lipschitz_energy_eq
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f)
    (hf : MemLp f 2 (riemannianVolumeMeasure I M g))
    (hgi : Integrable (normGradSqFun g f) (riemannianVolumeMeasure I M g))
    (v : TensorH1Compl g 0 0) (hv : tensorH1ScalarLpNoncompact g v = hf.toLp f) :
    ‖tensorCovGradL2Compl g 0 0 v‖ ^ 2 =
      ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
  have hLf : ∀ x y, edist (f x) (f y) ≤ (K : ℝ≥0∞) * riemannianEDistOf g x y := by
    intro x y
    simpa only [← hmetric] using hLip x y
  obtain ⟨G, hG, hGn, hE⟩ := tensorH1_exists_weak_gradient_energy_noncompact g v
  have hGf : HasWeakRiemannianGradLp g f G := by
    refine ⟨hG.1, fun X hX => ?_⟩
    rw [hG.pairing_eq X hX, hv]
    congr 1
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hf] with x hx
    rw [hx]
  have hfn : MemLp (fun x => Real.sqrt (g.inner x (gradFun g f x) (gradFun g f x))) 2
      (riemannianVolumeMeasure I M g) := by
    have hm := normGradSqFun_aestronglyMeasurable_noncompact g (ae_mdiff_of_lip g hLf)
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hm)).mpr
    simpa only [Function.comp_apply, Real.sq_sqrt (normGradSqFun_nonneg g f _)] using hgi
  have heq := hGf.ae_eq_noncompact (weak_grad_of_lip_noncompact g hLf) hf hGn hfn
  rw [hE]
  apply integral_congr_ae
  filter_upwards [heq] with x hx
  rw [hx]
  rfl

end RiemannianMembers

section ProperMembers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A Lipschitz function with finite scalar and gradient L2 norms has an actual
canonical H1 representative, retaining its exact classical gradient energy. -/
theorem exists_tensorH1_of_lipschitz_of_integrable_gradient
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f)
    (hf : MemLp f 2 (riemannianVolumeMeasure I M g))
    (hgi : Integrable (normGradSqFun g f) (riemannianVolumeMeasure I M g)) :
    ∃ v : TensorH1Compl g 0 0, tensorH1ScalarLpNoncompact g v = hf.toLp f ∧
      ‖tensorCovGradL2Compl g 0 0 v‖ ^ 2 =
        ∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨v, hv⟩ := exists_tensorH1_of_lipschitz_of_proper g hmetric f hLip hf hgi
  exact ⟨v, hv, tensorH1_lipschitz_energy_eq g hmetric hLip hf hgi v hv⟩

/-- On a proper smooth Riemannian member, the full finite Cheeger-energy domain
is the image of the canonical scalar H1 completion in the actual L2 space. -/
theorem cheegerEnergy_lt_top_iff_mem_range_tensorH1ScalarLp
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    (u : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    cheegerEnergy (riemannianVolumeMeasure I M g) u < (∞ : ℝ≥0∞) ↔
      u ∈ Set.range (tensorH1ScalarLpNoncompact g) := by
  constructor
  · intro hu
    exact exists_tensorH1_of_cheegerEnergy_ne_top_of_proper g hmetric u hu.ne
  · rintro ⟨v, rfl⟩
    rw [cheegerEnergy_tensorH1ScalarLp_eq g hmetric]
    exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top

/-- The relaxed energy of a finite-energy Lipschitz function is its classical
half-gradient energy, without a boundedness or compact-support restriction. -/
theorem cheegerEnergy_eq_half_gradientEnergy_of_lipschitz
    (g : SmoothRiemannianMetric I M)
    (hmetric : ∀ x y : M, edist x y = riemannianEDistOf g x y)
    {f : M → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f)
    (hf : MemLp f 2 (riemannianVolumeMeasure I M g))
    (hgi : Integrable (normGradSqFun g f) (riemannianVolumeMeasure I M g)) :
    cheegerEnergy (riemannianVolumeMeasure I M g) (hf.toLp f) =
      (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) := by
  obtain ⟨v, hv, he⟩ := exists_tensorH1_of_lipschitz_of_integrable_gradient g hmetric hLip hf hgi
  rw [← hv, cheegerEnergy_tensorH1ScalarLp_eq g hmetric, he]

end ProperMembers
end RicciFlow.Analysis.Sobolev
