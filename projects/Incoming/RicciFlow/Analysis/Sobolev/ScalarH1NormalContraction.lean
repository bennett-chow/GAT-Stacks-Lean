/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Real.SmoothNormalApproximation
import RicciFlow.Analysis.Sobolev.ScalarH1MarkovLocality
import RicciFlow.Analysis.Sobolev.ScalarH1WeakCompactness
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Normal contractions on the native scalar H¹ completion

Smooth normal contractions are produced by compact convolution. Strong scalar
L² convergence, native weak compactness and the sharp physical energy identity
then construct the canonical nonlinear map, including the existing relative domains.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma eLpNorm_tendsto_of_integral_sq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hlim : Tendsto (fun n => ∫ x, f n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hnorm : Tendsto (fun n => ‖(hf n).toLp (f n)‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, ← raw_norm_sq (hf _), Real.sqrt_sq_eq_abs,
      abs_norm, Real.sqrt_zero] using h
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hnorm
  simpa only [Function.comp_def, Lp.norm_toLp,
    ENNReal.ofReal_toReal (hf _).eLpNorm_ne_top, ENNReal.ofReal_zero] using h

private lemma dominated_l2_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ} {N : X → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hN : MemLp N 2 μ) (hNpos : ∀ x, 0 ≤ N x)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ N x)
    (hpoint : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    (∀ n, MemLp (f n) 2 μ) ∧ Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have hm n : MemLp (f n) 2 μ := hN.mono' (hf n) (hbound n)
  refine ⟨hm, eLpNorm_tendsto_of_integral_sq hm ?_⟩
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => f n x ^ 2) (f := fun _ => (0 : ℝ)) (fun x => N x ^ 2)
    (fun n => (hf n).pow 2) hN.integrable_sq (fun n => ?_) ?_
  · simpa only [integral_zero] using h
  · filter_upwards [hbound n] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    rw [Real.norm_eq_abs] at hx
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (hNpos x)).mpr hx
  · filter_upwards [hpoint] with x hx
    simpa only [zero_pow (by decide : 2 ≠ 0)] using hx.pow 2

private lemma normal_abs_le (F : ℝ → ℝ) (hF : LipschitzWith 1 F) (h0 : F 0 = 0)
    (t : ℝ) : |F t| ≤ |t| := by
  simpa only [h0, NNReal.coe_one, one_mul, dist_zero_right, Real.norm_eq_abs] using
    hF.dist_le_mul t 0

private lemma normal_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : MemLp u 2 μ) (F : ℝ → ℝ) (hF : LipschitzWith 1 F)
    (h0 : F 0 = 0) : MemLp (fun x => F (u x)) 2 μ := by
  apply hu.norm.mono' (hF.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using normal_abs_le F hF h0 (u x)

private lemma normal_scalar_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ} (hu : MemLp u 2 μ) (F : ℝ → ℝ) (hF : LipschitzWith 1 F)
    (h0 : F 0 = 0) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, LipschitzWith 1 (f n)) (hf0 : ∀ n, f n 0 = 0)
    (herr : ∀ n t, |f n t - F t| ≤ 2 / ((n : ℝ) + 1)) :
    Tendsto (fun n => eLpNorm (fun x => f n (u x) - F (u x)) 2 μ) atTop (𝓝 0) := by
  apply (dominated_l2_zero (N := fun x => 2 * ‖u x‖)
    (fun n => ((normal_memLp hu (f n) (hf n) (hf0 n)).sub
      (normal_memLp hu F hF h0)).aestronglyMeasurable)
    (hu.norm.const_mul 2) (fun x => mul_nonneg (by norm_num) (norm_nonneg _)) ?_ ?_).2
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by
      linarith [normal_abs_le (f n) (hf n) (hf0 n) (u x), normal_abs_le F hF h0 (u x)])
  · filter_upwards with x
    refine squeeze_zero_norm (f := fun n : ℕ => f n (u x) - F (u x))
      (a := fun n => 2 / ((n : ℝ) + 1)) (fun n => ?_) ?_
    · simpa only [Real.norm_eq_abs] using herr n (u x)
    · have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2 : ℝ)
      simpa only [mul_one_div, mul_zero] using h

private lemma smooth_normal_native (g : SmoothRiemannianMetric I M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (h0 : F 0 = 0)
    (hd : ∀ t, |deriv F t| ≤ 1) (a : TensorH1Compl g 0 0) :
    ∃ (hp : MemLp (fun x => F (scalarH1ToL2 g a x)) 2
        (riemannianVolumeMeasure I M g)) (b : TensorH1Compl g 0 0),
      scalarH1ToL2 g b = hp.toLp (fun x => F (scalarH1ToL2 g a x)) ∧
      ‖b‖ ≤ ‖a‖ ∧
      (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)
        ∂riemannianVolumeMeasure I M g) ≤
        ∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
          ∂riemannianVolumeMeasure I M g ∧
      ∀ U : Set M, a ∈ scalarRelativeFormDomain g U → b ∈ scalarRelativeFormDomain g U := by
  obtain ⟨hp, b, hb, _, hg, hW, _, hE, _, hN, _, _⟩ :=
    exists_scalarH1_smooth_comp g F hF h0 1 hd a
  refine ⟨hp, b, hb, ?_, ?_, ?_⟩
  · have h : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2 := by simpa only [NNReal.coe_one, one_pow, one_mul] using hN
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  · rw [hE]
    have hi : Integrable (fun x => (deriv F (scalarH1ToL2 g a x)) ^ 2 *
        g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
        (riemannianVolumeMeasure I M g) := by
      convert hW using 1
      ext x
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    apply integral_mono hi (scalarGlobalGradient_energy g a).1
    intro x
    have hd2 : (deriv F (scalarH1ToL2 g a x)) ^ 2 ≤ 1 := by
      have h := (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mpr
        (hd (scalarH1ToL2 g a x))
      simpa only [sq_abs, one_pow] using h
    exact mul_le_of_le_one_left (metric_inner_self_nonneg g x _) hd2
  · intro U ha
    obtain ⟨hp', b', hb', _, _, hmem, _⟩ :=
      exists_scalarH1_relative_smooth_comp g U F hF h0 1 hd a ha
    have he : b = b' := scalarH1ToL2_injective g (hb.trans hb'.symm)
    exact he ▸ hmem

private lemma weak_closed_mem {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (D : Submodule ℝ V)
    (hD : IsClosed (D : Set V)) (s : ℕ → V) (b : V) (hs : ∀ n, s n ∈ D)
    (hw : ∀ l : V →L[ℝ] ℝ, Tendsto (fun n => l (s n)) atTop (𝓝 (l b))) : b ∈ D := by
  have he : Dᗮᗮ = D := D.orthogonal_orthogonal_eq_closure.trans hD.submodule_topologicalClosure_eq
  rw [← he]
  apply (Dᗮ.mem_orthogonal b).mpr
  intro v hv
  have hz (n : ℕ) : ⟪v, s n⟫_ℝ = 0 := D.inner_left_of_mem_orthogonal (hs n) hv
  have ht : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 ⟪v, b⟫_ℝ) := by
    simpa only [innerSL_apply_apply, hz] using hw (innerSL ℝ v)
  exact tendsto_nhds_unique ht tendsto_const_nhds

private lemma exists_normal_native (g : SmoothRiemannianMetric I M)
    (F : ℝ → ℝ) (hF : LipschitzWith 1 F) (h0 : F 0 = 0) (a : TensorH1Compl g 0 0) :
    ∃ (hp : MemLp (fun x => F (scalarH1ToL2 g a x)) 2
        (riemannianVolumeMeasure I M g)) (b : TensorH1Compl g 0 0),
      scalarH1ToL2 g b = hp.toLp (fun x => F (scalarH1ToL2 g a x)) ∧
      ‖b‖ ≤ ‖a‖ ∧
      (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)
        ∂riemannianVolumeMeasure I M g) ≤
        ∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
          ∂riemannianVolumeMeasure I M g ∧
      ∀ U : Set M, a ∈ scalarRelativeFormDomain g U → b ∈ scalarRelativeFormDomain g U := by
  let μ := riemannianVolumeMeasure I M g
  let u := scalarH1ToL2 g a
  let hp := normal_memLp (Lp.memLp u) F hF h0
  obtain ⟨f, hf⟩ := Real.exists_smooth_normal_approximation F hF h0
  choose hBn B hclass hnorm henergy hrelative using
    fun n => smooth_normal_native g (f n) (hf n).1 (hf n).2.1 (hf n).2.2.2.2.2 a
  have hscalar : Tendsto (fun n => scalarH1ToL2 g (B n)) atTop
      (𝓝 (hp.toLp (fun x => F (u x)))) := by
    simp_rw [hclass]
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hBn _ hp).mpr
    exact normal_scalar_tendsto (Lp.memLp u) F hF h0 f
      (fun n => (hf n).2.2.1) (fun n => (hf n).2.1) (fun n => (hf n).2.2.2.1)
  obtain ⟨b, φ, _, hb, _, hw, hbnorm, _, hdef⟩ :=
    scalarH1_weak_subsequence_of_tendsto_L2 g B (hp.toLp (fun x => F (u x)))
      ⟨‖a‖, norm_nonneg _⟩ hnorm hscalar
  refine ⟨hp, b, hb, hbnorm, ?_, ?_⟩
  · have hd (n : ℕ) : ‖B n‖ ^ 2 - ‖scalarH1ToL2 g (B n)‖ ^ 2 =
        ∫ x, g.inner x (scalarGlobalGradient g (B n) x) (scalarGlobalGradient g (B n) x)
          ∂μ := by
      have he := (scalarGlobalGradient_energy g (B n)).2.2
      dsimp only [μ]
      linarith
    have hlo : IsBoundedUnder (· ≥ ·) atTop
        (fun n => ‖B n‖ ^ 2 - ‖scalarH1ToL2 g (B n)‖ ^ 2) := by
      apply isBoundedUnder_of_eventually_ge (a := (0 : ℝ))
      exact Eventually.of_forall fun n => by
        rw [hd n]
        exact integral_nonneg fun x => metric_inner_self_nonneg g x _
    have hup := liminf_le_of_frequently_le
      (Eventually.of_forall (fun n => (hd n).trans_le (henergy n))).frequently hlo
    have he := (scalarGlobalGradient_energy g b).2.2
    rw [hb] at he
    linarith [hdef.trans hup]
  · intro U ha
    exact weak_closed_mem (scalarRelativeFormDomain g U) (isClosed_scalarRelativeFormDomain g U)
      (fun n => B (φ n)) b (fun n => hrelative (φ n) U ha) hw

/-- The canonical native H¹ realization of a real normal contraction. -/
def scalarH1NormalContraction (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ)
    (hF : LipschitzWith 1 F) (h0 : F 0 = 0) (a : TensorH1Compl g 0 0) :
    TensorH1Compl g 0 0 :=
  (exists_normal_native g F hF h0 a).choose_spec.choose

/-- The normal contraction has the prescribed scalar quotient, contracts actual
physical energy and both norms, and preserves the existing relative closure. -/
theorem scalarH1NormalContraction_spec (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ)
    (hF : LipschitzWith 1 F) (h0 : F 0 = 0) (a : TensorH1Compl g 0 0) :
    let μ := riemannianVolumeMeasure I M g
    let b := scalarH1NormalContraction g F hF h0 a
    ∃ hp : MemLp (fun x => F (scalarH1ToL2 g a x)) 2 μ,
      scalarH1ToL2 g b = hp.toLp (fun x => F (scalarH1ToL2 g a x)) ∧
      (∀ c : TensorH1Compl g 0 0,
        (fun x => scalarH1ToL2 g c x) =ᵐ[μ] (fun x => F (scalarH1ToL2 g a x)) → c = b) ∧
      Integrable (fun x => g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) μ ∧
      Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)) μ ∧
      (∫ x, g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ∂μ) ≤
        ∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x) ∂μ ∧
      ‖scalarH1ToL2 g b‖ ≤ ‖scalarH1ToL2 g a‖ ∧ ‖b‖ ≤ ‖a‖ ∧
      ∀ U : Set M, a ∈ scalarRelativeFormDomain g U → b ∈ scalarRelativeFormDomain g U := by
  let hp := (exists_normal_native g F hF h0 a).choose
  obtain ⟨hc, hn, he, hr⟩ := (exists_normal_native g F hF h0 a).choose_spec.choose_spec
  refine ⟨hp, hc, ?_, (scalarGlobalGradient_energy g _).1,
    (scalarGlobalGradient_energy g a).1, he, ?_, hn, hr⟩
  · intro c hh
    apply scalarH1ToL2_injective g
    exact (Lp.ext (hh.trans hp.coeFn_toLp.symm)).trans hc.symm
  · change ‖scalarH1ToL2 g (exists_normal_native g F hF h0 a).choose_spec.choose‖ ≤ _
    rw [hc]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hp.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, Real.norm_eq_abs]
    exact normal_abs_le F hF h0 _

/-- For a smooth normal contraction the canonical map agrees with the existing
smooth composition producer and its actual physical gradient chain rule. -/
theorem scalarH1NormalContraction_smooth (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ)
    (hF : LipschitzWith 1 F) (h0 : F 0 = 0) (hs : ContDiff ℝ ∞ F)
    (a : TensorH1Compl g 0 0) :
    let μ := riemannianVolumeMeasure I M g
    ∃ (hp : MemLp (fun x => F (scalarH1ToL2 g a x)) 2 μ) (b : TensorH1Compl g 0 0),
      scalarH1ToL2 g b = hp.toLp (fun x => F (scalarH1ToL2 g a x)) ∧
      scalarH1NormalContraction g F hF h0 a = b ∧
      (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[μ]
        (fun x => (deriv F (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  have hd (t : ℝ) : |deriv F t| ≤ (1 : ℝ) := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one] using norm_deriv_le_of_lipschitz (x₀ := t) hF
  obtain ⟨hp, b, hc, _, hg, _⟩ := exists_scalarH1_smooth_comp g F hs h0 1 hd a
  refine ⟨hp, b, hc, ?_, hg⟩
  obtain ⟨_, _, hu, _⟩ := scalarH1NormalContraction_spec g F hF h0 a
  exact (hu b (by rw [hc]; exact hp.coeFn_toLp)).symm

/-- The canonical normal contraction for absolute value is the native absolute
value producer, with its actual sign-gradient formula. -/
theorem scalarH1NormalContraction_abs (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    let μ := riemannianVolumeMeasure I M g
    ∃ (hp : MemLp (fun x => |scalarH1ToL2 g a x|) 2 μ) (b : TensorH1Compl g 0 0),
      scalarH1ToL2 g b = hp.toLp (fun x => |scalarH1ToL2 g a x|) ∧
      scalarH1NormalContraction g (fun t => |t|)
        (by apply LipschitzWith.of_dist_le_mul; intro x y
            simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
              abs_abs_sub_abs_le_abs_sub x y) abs_zero a = b ∧
      (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[μ]
        (fun x => (Real.sign (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  have hAbs : LipschitzWith 1 (fun t : ℝ => |t|) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  obtain ⟨hp, b, _, _, hc, _, hg, _⟩ := (exists_scalarH1_abs g a).2
  refine ⟨hp, b, hc, ?_, hg⟩
  obtain ⟨_, _, hu, _⟩ := scalarH1NormalContraction_spec g (fun t => |t|) hAbs abs_zero a
  exact (hu b (by rw [hc]; exact hp.coeFn_toLp)).symm

/-- The unit clamp is literally the existing positive-part/truncation map. -/
theorem scalarH1NormalContraction_unitClamp (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) :
    scalarH1NormalContraction g (fun t => min 1 (max 0 t))
      ((LipschitzWith.id.const_max 0).const_min 1) (by norm_num) a = scalarH1Markov g a := by
  obtain ⟨_, _, hu, _⟩ := scalarH1NormalContraction_spec g (fun t => min 1 (max 0 t))
    ((LipschitzWith.id.const_max 0).const_min 1) (by norm_num) a
  exact (hu (scalarH1Markov g a) (scalarH1Markov_scalar g a)).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
