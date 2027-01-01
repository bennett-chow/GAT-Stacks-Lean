/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1BoundedProduct
import RicciFlow.Analysis.Sobolev.ScalarH1Truncation

/-!
# Native H¹ coefficients acting as continuous multipliers

A bounded native scalar coefficient with bounded physical gradient multiplies every
native H¹ element. Actual bounded truncations construct the operator in the existing
completion, and scalar injectivity makes the construction canonical.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Actual scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel by definition. -/
private local instance : BorelSpace M := ⟨rfl⟩

private lemma product_memLp (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (B : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ)) :
    MemLp (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x) 2
      (riemannianVolumeMeasure I M g) := by
  have ht := memLp_top_of_bound (Lp.aestronglyMeasurable (scalarH1ToL2 g b)) B
    (by simpa only [Real.norm_eq_abs] using hb)
  simpa only [mul_comm] using ht.fun_mul (Lp.memLp (scalarH1ToL2 g a))

private lemma coefficient_gradient_sq (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) (C : ℝ≥0)
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x) ≤ (C : ℝ) ^ 2 := by
  filter_upwards [hC] with x hx
  have hs := Real.sq_sqrt (metric_inner_self_nonneg g x (scalarGlobalGradient g b x))
  nlinarith [Real.sqrt_nonneg
    (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x))]

private lemma product_energy_terms (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ)) :
    Integrable (fun x => (scalarH1ToL2 g b x) ^ 2 *
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => (scalarH1ToL2 g a x) ^ 2 *
      g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x))
      (riemannianVolumeMeasure I M g) := by
  constructor
  · apply (scalarGlobalGradient_energy g a).1.bdd_mul (c := (B : ℝ) ^ 2)
      ((Lp.aestronglyMeasurable (scalarH1ToL2 g b)).pow 2)
    filter_upwards [hb] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs, Pi.pow_apply] using (sq_le_sq₀ (abs_nonneg _) B.coe_nonneg).mpr hx
  · apply (Lp.memLp (scalarH1ToL2 g a)).integrable_sq.mul_bdd (c := (C : ℝ) ^ 2)
      (scalarGlobalGradient_energy g b).1.aestronglyMeasurable
    filter_upwards [coefficient_gradient_sq g b C hC] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (metric_inner_self_nonneg g x _)]
    exact hx

private lemma raw_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma scalar_norm_sq (g : SmoothRiemannianMetric I M) (a : TensorH1Compl g 0 0) :
    ‖scalarH1ToL2 g a‖ ^ 2 = ∫ x, (scalarH1ToL2 g a x) ^ 2
      ∂riemannianVolumeMeasure I M g := by
  rw [← raw_norm_sq (Lp.memLp (scalarH1ToL2 g a)), Lp.toLp_coeFn]

private lemma product_norm_bound (g : SmoothRiemannianMetric I M)
    (a b w : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ))
    (hw : (fun x => scalarH1ToL2 g w x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x))
    (hg : (fun x => (scalarGlobalGradient g w x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarH1ToL2 g b x • scalarGlobalGradient g a x +
        scalarH1ToL2 g a x • scalarGlobalGradient g b x : E))) :
    ‖w‖ ^ 2 ≤ 2 * ((B : ℝ) ^ 2 + (C : ℝ) ^ 2) * ‖a‖ ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let u := scalarH1ToL2 g a
  let v := scalarH1ToL2 g b
  let qa := fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
  let qw := fun x => g.inner x (scalarGlobalGradient g w x) (scalarGlobalGradient g w x)
  have ha := scalarGlobalGradient_energy g a
  have hwE := scalarGlobalGradient_energy g w
  have hs : ‖scalarH1ToL2 g w‖ ≤ (B : ℝ) * ‖u‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hw, hb] with x hx hy
    rw [hx, norm_mul, Real.norm_eq_abs (scalarH1ToL2 g b x)]
    exact (mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hpoint : ∀ᵐ x ∂μ, qw x ≤ 2 * (B : ℝ) ^ 2 * qa x +
      2 * (C : ℝ) ^ 2 * u x ^ 2 := by
    filter_upwards [hg, hb, coefficient_gradient_sq g b C hC] with x hx hv hq
    have hnon := metric_inner_self_nonneg g x
      (v x • scalarGlobalGradient g a x - u x • scalarGlobalGradient g b x)
    have hv2 : (v x) ^ 2 ≤ (B : ℝ) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) B.coe_nonneg).mpr hv
    have hm := mul_le_mul_of_nonneg_right hv2
      (metric_inner_self_nonneg g x (scalarGlobalGradient g a x))
    have hm' := mul_le_mul_of_nonneg_left hq (sq_nonneg (u x))
    dsimp only [qw, qa]
    rw [hx]
    change g.inner x (v x • scalarGlobalGradient g a x + u x • scalarGlobalGradient g b x)
      (v x • scalarGlobalGradient g a x + u x • scalarGlobalGradient g b x) ≤ _
    simp only [map_add, add_apply, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul]
      at hnon ⊢
    nlinarith
  have hu := (Lp.memLp u).integrable_sq
  have hi : (∫ x, qw x ∂μ) ≤ 2 * (B : ℝ) ^ 2 * (∫ x, qa x ∂μ) +
      2 * (C : ℝ) ^ 2 * ‖u‖ ^ 2 := by
    rw [scalar_norm_sq g a, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (ha.1.const_mul (2 * (B : ℝ) ^ 2))
        (hu.const_mul (2 * (C : ℝ) ^ 2))]
    exact integral_mono_ae hwE.1
      ((ha.1.const_mul (2 * (B : ℝ) ^ 2)).add (hu.const_mul (2 * (C : ℝ) ^ 2))) hpoint
  have hs2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg B.coe_nonneg (norm_nonneg u))).mpr hs
  rw [mul_pow] at hs2
  rw [hwE.2.2, ha.2.2]
  change ‖scalarH1ToL2 g w‖ ^ 2 + ∫ x, qw x ∂μ ≤
    2 * ((B : ℝ) ^ 2 + (C : ℝ) ^ 2) * (‖u‖ ^ 2 + ∫ x, qa x ∂μ)
  have hi0 : 0 ≤ ∫ x, qa x ∂μ := integral_nonneg (fun x => metric_inner_self_nonneg g x _)
  nlinarith [sq_nonneg (B : ℝ), sq_nonneg (C : ℝ), sq_nonneg ‖u‖]

private lemma gradient_sub (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (a - b) x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarGlobalGradient g a x - scalarGlobalGradient g b x : E)) := by
  filter_upwards [scalarGlobalGradient_add g a (-b), scalarGlobalGradient_smul g (-1) b]
    with x ha hb
  simp only [neg_one_smul] at hb
  simpa only [sub_eq_add_neg, hb] using ha

private lemma product_difference (g : SmoothRiemannianMetric I M)
    (a a' b w w' : TensorH1Compl g 0 0)
    (hw : (fun x => scalarH1ToL2 g w x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x))
    (hw' : (fun x => scalarH1ToL2 g w' x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g a' x * scalarH1ToL2 g b x))
    (hg : (fun x => (scalarGlobalGradient g w x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarH1ToL2 g b x • scalarGlobalGradient g a x +
        scalarH1ToL2 g a x • scalarGlobalGradient g b x : E)))
    (hg' : (fun x => (scalarGlobalGradient g w' x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarH1ToL2 g b x • scalarGlobalGradient g a' x +
        scalarH1ToL2 g a' x • scalarGlobalGradient g b x : E))) :
    (fun x => scalarH1ToL2 g (w - w') x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g (a - a') x * scalarH1ToL2 g b x) ∧
    (fun x => (scalarGlobalGradient g (w - w') x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarH1ToL2 g b x • scalarGlobalGradient g (a - a') x +
        scalarH1ToL2 g (a - a') x • scalarGlobalGradient g b x : E)) := by
  have hua := Lp.coeFn_sub (scalarH1ToL2 g a) (scalarH1ToL2 g a')
  have huw := Lp.coeFn_sub (scalarH1ToL2 g w) (scalarH1ToL2 g w')
  rw [← map_sub] at hua huw
  constructor
  · filter_upwards [hw, hw', hua, huw] with x hx hx' ha hs
    simp only [hs, ha, Pi.sub_apply, hx, hx', sub_mul]
  · filter_upwards [hg, hg', gradient_sub g w w', gradient_sub g a a', hua]
      with x hx hx' hws has ha
    change scalarGlobalGradient g (w - w') x = _
    rw [hws, hx, hx', has, ha, Pi.sub_apply]
    module

private lemma scalar_product_tendsto (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (B : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (A P : ℕ → TensorH1Compl g 0 0) (hA : Tendsto A atTop (𝓝 a))
    (hP : ∀ n, (fun x => scalarH1ToL2 g (P n) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g (A n) x * scalarH1ToL2 g b x)) :
    Tendsto (fun n => scalarH1ToL2 g (P n)) atTop
      (𝓝 ((product_memLp g a b B hb).toLp
        (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x))) := by
  let U := (product_memLp g a b B hb).toLp
    (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun n => (B : ℝ) *
      ‖scalarH1ToL2 g (A n) - scalarH1ToL2 g a‖) atTop (𝓝 0) := by
    have h := (((scalarH1ToL2 g).continuous.tendsto a).comp hA).sub_const (scalarH1ToL2 g a)
    simpa only [Function.comp_def, sub_self, norm_zero, mul_zero] using h.norm.const_mul (B : ℝ)
  apply squeeze_zero (fun n => norm_nonneg _) _ hlim
  intro n
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [hP n, hb, (product_memLp g a b B hb).coeFn_toLp,
    Lp.coeFn_sub (scalarH1ToL2 g (P n)) U,
    Lp.coeFn_sub (scalarH1ToL2 g (A n)) (scalarH1ToL2 g a)] with x hx hv hu hp hd
  rw [hp, hd, Pi.sub_apply, Pi.sub_apply, hx, hu, ← sub_mul, norm_mul,
    Real.norm_eq_abs (scalarH1ToL2 g b x)]
  exact (mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans_eq (mul_comm _ _)

private lemma cauchy_of_square_bound (g : SmoothRiemannianMetric I M)
    (A P : ℕ → TensorH1Compl g 0 0) (K : ℝ) (hK : 0 ≤ K)
    (hA : CauchySeq A) (hP : ∀ n m, ‖P n - P m‖ ^ 2 ≤ K * ‖A n - A m‖ ^ 2) :
    CauchySeq P := by
  have hp n m : ‖P n - P m‖ ≤ (Real.sqrt K + 1) * ‖A n - A m‖ := by
    have hs : ‖P n - P m‖ ≤ Real.sqrt K * ‖A n - A m‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt hK]
      exact hP n m
    exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  rw [Metric.cauchySeq_iff] at hA ⊢
  intro ε hε
  have hk : 0 < Real.sqrt K + 1 := by positivity
  obtain ⟨N, hN⟩ := hA (ε / (Real.sqrt K + 1)) (div_pos hε hk)
  refine ⟨N, ?_⟩
  intro n hn m hm
  rw [dist_eq_norm]
  have h := hN n hn m hm
  rw [dist_eq_norm] at h
  exact (hp n m).trans_lt ((mul_lt_mul_of_pos_left h hk).trans_eq
    (mul_div_cancel₀ ε hk.ne'))

private def truncationRadius (n : ℕ) : {R : ℝ // 0 < R} := ⟨(n : ℝ) + 1, by positivity⟩
private def truncationBound (n : ℕ) : ℝ≥0 := ⟨(n : ℝ) + 1, by positivity⟩

private lemma truncation_bounded (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (n : ℕ) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |scalarH1ToL2 g (scalarH1Truncation g (truncationRadius n) a) x| ≤
        (truncationBound n : ℝ) := by
  obtain ⟨_, _, _, _, _, hbound, _⟩ := scalarH1Truncation_spec g (truncationRadius n) a
  exact hbound

private lemma exists_product (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ)) :
    ∃ w : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g w x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x) ∧
      ‖w‖ ^ 2 ≤ 2 * ((B : ℝ) ^ 2 + (C : ℝ) ^ 2) * ‖a‖ ^ 2 := by
  let A := fun n => scalarH1Truncation g (truncationRadius n) a
  let P := fun n => scalarH1BoundedProduct g (A n) b (truncationBound n) B
    (truncation_bounded g a n) hb
  have hA : Tendsto A atTop (𝓝 a) := (scalarH1Truncation_tendsto g a).2.1
  have hclass n : (fun x => scalarH1ToL2 g (P n) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g (A n) x * scalarH1ToL2 g b x) :=
    scalarH1BoundedProduct_ae g (A n) b _ B (truncation_bounded g a n) hb
  have hgrad n : (fun x => (scalarGlobalGradient g (P n) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarH1ToL2 g b x • scalarGlobalGradient g (A n) x +
        scalarH1ToL2 g (A n) x • scalarGlobalGradient g b x : E)) := by
    simpa only [add_comm] using
      scalarH1BoundedProduct_gradient g (A n) b _ B (truncation_bounded g a n) hb
  have hdiff n m : ‖P n - P m‖ ^ 2 ≤
      2 * ((B : ℝ) ^ 2 + (C : ℝ) ^ 2) * ‖A n - A m‖ ^ 2 := by
    have hd := product_difference g (A n) (A m) b (P n) (P m)
      (hclass n) (hclass m) (hgrad n) (hgrad m)
    exact product_norm_bound g (A n - A m) b (P n - P m) B C hb hC hd.1 hd.2
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (cauchy_of_square_bound g A P _ (by positivity) hA.cauchySeq hdiff)
  have hc := tendsto_nhds_unique ((scalarH1ToL2 g).continuous.tendsto w |>.comp hw)
    (scalar_product_tendsto g a b B hb A P hA hclass)
  refine ⟨w, ?_, ?_⟩
  · rw [hc]
    exact (product_memLp g a b B hb).coeFn_toLp
  · exact le_of_tendsto_of_tendsto (hw.norm.pow 2)
      ((hA.norm.pow 2).const_mul (2 * ((B : ℝ) ^ 2 + (C : ℝ) ^ 2)))
      (Eventually.of_forall fun n => product_norm_bound g (A n) b (P n) B C hb hC
        (hclass n) (hgrad n))

/-- Multiplication by a bounded native scalar coefficient with bounded physical gradient,
acting continuously and linearly on every native scalar H¹ input. -/
def scalarH1NativeMultiplier (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ)) :
    TensorH1Compl g 0 0 →L[ℝ] TensorH1Compl g 0 0 := by
  let F := fun a => (exists_product g a b B C hb hC).choose
  have hc a : (fun x => scalarH1ToL2 g (F a) x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x) :=
    (exists_product g a b B C hb hC).choose_spec.1
  let L : TensorH1Compl g 0 0 →ₗ[ℝ] TensorH1Compl g 0 0 :=
    { toFun := F
      map_add' := by
        intro a a'
        apply scalarH1ToL2_injective g
        rw [map_add]
        apply Lp.ext
        have hu := Lp.coeFn_add (scalarH1ToL2 g a) (scalarH1ToL2 g a')
        rw [← map_add] at hu
        filter_upwards [hc (a + a'), hc a, hc a', hu,
          Lp.coeFn_add (scalarH1ToL2 g (F a)) (scalarH1ToL2 g (F a'))]
          with x hh ha ha' hu' hs
        rw [hs, Pi.add_apply, hh, ha, ha', hu', Pi.add_apply, add_mul]
      map_smul' := by
        intro c a
        simp only [RingHom.id_apply]
        apply scalarH1ToL2_injective g
        rw [map_smul]
        apply Lp.ext
        have hu := Lp.coeFn_smul c (scalarH1ToL2 g a)
        rw [← map_smul] at hu
        filter_upwards [hc (c • a), hc a, hu, Lp.coeFn_smul c (scalarH1ToL2 g (F a))]
          with x hh ha hu' hs
        rw [hs, Pi.smul_apply, hh, ha, hu', Pi.smul_apply]
        simp only [smul_eq_mul]
        ring }
  exact L.mkContinuous (Real.sqrt (2 * ((B : ℝ) ^ 2 + (C : ℝ) ^ 2))) (fun a => by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (exists_product g a b B C hb hC).choose_spec.2)

/-- The native multiplier realizes the actual product of the canonical scalar representatives. -/
theorem scalarH1NativeMultiplier_ae (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ))
    (a : TensorH1Compl g 0 0) :
    (fun x => scalarH1ToL2 g (scalarH1NativeMultiplier g b B C hb hC a) x)
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x) :=
  (exists_product g a b B C hb hC).choose_spec.1

/-- Uniform squared operator bound, independent of any input truncation radius. -/
theorem scalarH1NativeMultiplier_norm_sq_le (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ))
    (a : TensorH1Compl g 0 0) :
    ‖scalarH1NativeMultiplier g b B C hb hC a‖ ^ 2 ≤
      2 * ((B : ℝ) ^ 2 + (C : ℝ) ^ 2) * ‖a‖ ^ 2 :=
  (exists_product g a b B C hb hC).choose_spec.2

/-- On bounded native inputs this map agrees with the existing bounded-product construction. -/
theorem scalarH1NativeMultiplier_boundedProduct (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ))
    (a : TensorH1Compl g 0 0) (A : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ)) :
    scalarH1NativeMultiplier g b B C hb hC a = scalarH1BoundedProduct g a b A B ha hb :=
  scalarH1BoundedProduct_unique g a b A B ha hb _
    (scalarH1NativeMultiplier_ae g b B C hb hC a)

/-- The canonical operator is independent of all chosen numerical bounds and their proofs. -/
theorem scalarH1NativeMultiplier_bounds_independent (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) (B C B' C' : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ))
    (hb' : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B' : ℝ))
    (hC' : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C' : ℝ)) :
    scalarH1NativeMultiplier g b B C hb hC = scalarH1NativeMultiplier g b B' C' hb' hC' := by
  ext a
  apply scalarH1ToL2_injective g
  exact Lp.ext ((scalarH1NativeMultiplier_ae g b B C hb hC a).trans
    (scalarH1NativeMultiplier_ae g b B' C' hb' hC' a).symm)

private lemma ae_zero_of_vanishing_domination {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℝ) (q : ℕ → X → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hq : ∀ n x, 0 ≤ q n x)
    (hi : ∀ n, Integrable (q n) μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, f x ≤ q n x)
    (hlim : Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0)) : f =ᵐ[μ] 0 := by
  let h : X → ℝ≥0∞ := fun x => ⨅ n, ENNReal.ofReal (q n x)
  have hm : AEMeasurable h μ := AEMeasurable.iInf
    (fun n => ENNReal.measurable_ofReal.comp_aemeasurable (hi n).aestronglyMeasurable.aemeasurable)
  have ht : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (q n x) ∂μ) atTop (𝓝 0) := by
    have heq (n : ℕ) : (∫⁻ x, ENNReal.ofReal (q n x) ∂μ) =
        ENNReal.ofReal (∫ x, q n x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hq n))).symm
    simpa only [heq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hlim
  have hz : (∫⁻ x, h x ∂μ) = 0 := le_antisymm
    (ge_of_tendsto' ht (fun n => lintegral_mono (fun x => iInf_le _ n))) bot_le
  have ha := (lintegral_eq_zero_iff' hm).mp hz
  filter_upwards [ha, ae_all_iff.mpr hle] with x hx hbound
  have hb : ENNReal.ofReal (f x) ≤ h x :=
    le_iInf (fun n => ENNReal.ofReal_le_ofReal (hbound n))
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm (hb.trans hx.le) bot_le)) (hf x)

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_add_sq (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    g.inner x (v + w) (v + w) ≤ 2 * g.inner x v v + 2 * g.inner x w w := by
  have h := metric_inner_self_nonneg g x (v - w)
  simp only [map_sub, sub_apply, map_add, add_apply] at h ⊢
  linarith

private lemma native_energy_tendsto (g : SmoothRiemannianMetric I M)
    (A : ℕ → TensorH1Compl g 0 0) (a : TensorH1Compl g 0 0)
    (hA : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun n => ∫ x, g.inner x
      (scalarGlobalGradient g (A n) x - scalarGlobalGradient g a x)
      (scalarGlobalGradient g (A n) x - scalarGlobalGradient g a x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  have hn : Tendsto (fun n => ‖A n - a‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using (hA.sub_const a).norm.pow 2
  apply squeeze_zero (fun n => integral_nonneg (fun x => metric_inner_self_nonneg g x _)) _ hn
  intro n
  have h := (scalarGlobalGradient_sub_energy g (A n) a).2.2
  linarith [sq_nonneg ‖scalarH1ToL2 g (A n - a)‖]

private lemma lp_sub_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v : Lp ℝ 2 μ) : ‖u - v‖ ^ 2 = ∫ x, (u x - v x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The actual canonical physical gradient obeys the native coefficient product rule. -/
theorem scalarH1NativeMultiplier_gradient (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ))
    (a : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (scalarH1NativeMultiplier g b B C hb hC a) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarH1ToL2 g b x • scalarGlobalGradient g a x +
        scalarH1ToL2 g a x • scalarGlobalGradient g b x : E)) := by
  let μ := riemannianVolumeMeasure I M g
  let L := scalarH1NativeMultiplier g b B C hb hC
  let A := fun n => scalarH1Truncation g (truncationRadius n) a
  let P := fun n => L (A n)
  let u := scalarH1ToL2 g a
  let v := scalarH1ToL2 g b
  let uN := fun n => scalarH1ToL2 g (A n)
  let G := scalarGlobalGradient g a
  let Gb := scalarGlobalGradient g b
  let G' := scalarGlobalGradient g (L a)
  let W := fun x => v x • G x + u x • Gb x
  have hA : Tendsto A atTop (𝓝 a) := (scalarH1Truncation_tendsto g a).2.1
  have hP : Tendsto P atTop (𝓝 (L a)) := L.continuous.tendsto a |>.comp hA
  have hgrad n : (fun x => (scalarGlobalGradient g (P n) x : E)) =ᵐ[μ]
      (fun x => (v x • scalarGlobalGradient g (A n) x + uN n x • Gb x : E)) := by
    dsimp only [P, L]
    rw [scalarH1NativeMultiplier_boundedProduct g b B C hb hC (A n)
      (truncationBound n) (truncation_bounded g a n)]
    simpa only [add_comm] using scalarH1BoundedProduct_gradient g (A n) b
      (truncationBound n) B (truncation_bounded g a n) hb
  let e := fun n x => g.inner x (scalarGlobalGradient g (A n) x - G x)
    (scalarGlobalGradient g (A n) x - G x)
  let e' := fun n x => g.inner x (scalarGlobalGradient g (P n) x - G' x)
    (scalarGlobalGradient g (P n) x - G' x)
  have hi n : Integrable (e n) μ := (scalarGlobalGradient_sub_energy g (A n) a).1
  have hi' n : Integrable (e' n) μ := (scalarGlobalGradient_sub_energy g (P n) (L a)).1
  have hl := native_energy_tendsto g A a hA
  have hl' := native_energy_tendsto g P (L a) hP
  have hd n : Integrable (fun x => (uN n x - u x) ^ 2) μ :=
    ((Lp.memLp (uN n)).sub (Lp.memLp u)).integrable_sq
  have hdl : Tendsto (fun n => ∫ x, (uN n x - u x) ^ 2 ∂μ) atTop (𝓝 0) := by
    have h := (((scalarH1ToL2 g).continuous.tendsto a).comp hA).sub_const u
    simpa only [Function.comp_def, u, uN, μ, sub_self, norm_zero,
      zero_pow (by decide : 2 ≠ 0), lp_sub_norm_sq] using h.norm.pow 2
  let q := fun n x => 2 * e' n x + 4 * (B : ℝ) ^ 2 * e n x +
    4 * (C : ℝ) ^ 2 * (uN n x - u x) ^ 2
  have hqi n : Integrable (q n) μ :=
    (((hi' n).const_mul 2).add ((hi n).const_mul (4 * (B : ℝ) ^ 2))).add
      ((hd n).const_mul (4 * (C : ℝ) ^ 2))
  have hqn n x : 0 ≤ q n x := by
    have he := metric_inner_self_nonneg g x (scalarGlobalGradient g (A n) x - G x)
    have he' := metric_inner_self_nonneg g x (scalarGlobalGradient g (P n) x - G' x)
    dsimp only [q, e, e']
    positivity
  have hqint n : (∫ x, q n x ∂μ) = 2 * (∫ x, e' n x ∂μ) +
      4 * (B : ℝ) ^ 2 * (∫ x, e n x ∂μ) +
      4 * (C : ℝ) ^ 2 * (∫ x, (uN n x - u x) ^ 2 ∂μ) := by
    dsimp only [q]
    have hs := integral_add (((hi' n).const_mul 2).add ((hi n).const_mul (4 * (B : ℝ) ^ 2)))
      ((hd n).const_mul (4 * (C : ℝ) ^ 2))
    dsimp only [Pi.add_apply] at hs
    rw [hs, integral_add ((hi' n).const_mul 2) ((hi n).const_mul (4 * (B : ℝ) ^ 2))]
    simp only [integral_const_mul]
  have hql : Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0) := by
    have h := ((hl'.const_mul 2).add (hl.const_mul (4 * (B : ℝ) ^ 2))).add
      (hdl.const_mul (4 * (C : ℝ) ^ 2))
    simpa only [hqint, mul_zero, add_zero] using h
  have hz := ae_zero_of_vanishing_domination
    (fun x => g.inner x (G' x - W x) (G' x - W x)) q
    (fun x => metric_inner_self_nonneg g x _) hqn hqi (fun n => ?_) hql
  · filter_upwards [hz] with x hx
    have heq : G' x - W x = 0 := by
      by_contra hn
      exact (g.pos x _ hn).ne' hx
    exact sub_eq_zero.mp heq
  · filter_upwards [hgrad n, hb, coefficient_gradient_sq g b C hC] with x hx hv hgb
    have ht := metric_add_sq g x (G' x - scalarGlobalGradient g (P n) x)
      (v x • (scalarGlobalGradient g (A n) x - G x) + (uN n x - u x) • Gb x)
    have hs := metric_add_sq g x (v x • (scalarGlobalGradient g (A n) x - G x))
      ((uN n x - u x) • Gb x)
    have heq : G' x - scalarGlobalGradient g (P n) x +
        (v x • (scalarGlobalGradient g (A n) x - G x) + (uN n x - u x) • Gb x) =
        G' x - W x := by
      rw [hx]
      dsimp only [W]
      module
    rw [heq] at ht
    have hrev : g.inner x (G' x - scalarGlobalGradient g (P n) x)
        (G' x - scalarGlobalGradient g (P n) x) = e' n x := by
      dsimp only [e']
      simp only [map_sub, sub_apply]
      ring
    rw [hrev] at ht
    simp only [map_smul, smul_apply, smul_eq_mul] at hs
    have hv2 : (v x) ^ 2 ≤ (B : ℝ) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) B.coe_nonneg).mpr hv
    have hm := mul_le_mul_of_nonneg_right hv2
      (metric_inner_self_nonneg g x (scalarGlobalGradient g (A n) x - G x))
    have hm' := mul_le_mul_of_nonneg_left hgb (sq_nonneg (uN n x - u x))
    dsimp only [q, e]
    change g.inner x (G' x - W x) (G' x - W x) ≤ _
    change g.inner x (Gb x) (Gb x) ≤ (C : ℝ) ^ 2 at hgb
    nlinarith

/-- Complete scalar, uniqueness, physical-gradient and coefficient-one energy specification. -/
theorem scalarH1NativeMultiplier_spec (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ))
    (a : TensorH1Compl g 0 0) :
  let μ := riemannianVolumeMeasure I M g
  let L := scalarH1NativeMultiplier g b B C hb hC
  let u := scalarH1ToL2 g a
  let v := scalarH1ToL2 g b
  let Ga := scalarGlobalGradient g a
  let Gb := scalarGlobalGradient g b
  let W := fun x => v x • Ga x + u x • Gb x
  ∃ hp : MemLp (fun x => u x * v x) 2 μ,
    scalarH1ToL2 g (L a) = hp.toLp (fun x => u x * v x) ∧
    (∀ w : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g w x) =ᵐ[μ] (fun x => u x * v x) → w = L a) ∧
    (fun x => (scalarGlobalGradient g (L a) x : E)) =ᵐ[μ] (fun x => (W x : E)) ∧
    Integrable (fun x => v x ^ 2 * g.inner x (Ga x) (Ga x)) μ ∧
    Integrable (fun x => u x ^ 2 * g.inner x (Gb x) (Gb x)) μ ∧
    Integrable (fun x => g.inner x (W x) (W x)) μ ∧
    Integrable (fun x => g.inner x (scalarGlobalGradient g (L a) x)
      (scalarGlobalGradient g (L a) x)) μ ∧
    MemLp (fun x => Real.sqrt (g.inner x (W x) (W x))) 2 μ ∧
    ‖L a‖ ^ 2 = ‖hp.toLp (fun x => u x * v x)‖ ^ 2 +
      ∫ x, g.inner x (W x) (W x) ∂μ ∧
    ‖L a‖ ^ 2 ≤ 2 * ((B : ℝ) ^ 2 + (C : ℝ) ^ 2) * ‖a‖ ^ 2 := by
  let L := scalarH1NativeMultiplier g b B C hb hC
  have hg := scalarH1NativeMultiplier_gradient g b B C hb hC a
  have hs := scalarH1NativeMultiplier_ae g b B C hb hC a
  have he := scalarGlobalGradient_energy g (L a)
  have ht := product_energy_terms g a b B C hb hC
  have hp := product_memLp g a b B hb
  have hc : scalarH1ToL2 g (L a) = hp.toLp
      (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x) :=
    Lp.ext (hs.trans hp.coeFn_toLp.symm)
  have hq : (fun x => g.inner x (scalarGlobalGradient g (L a) x)
      (scalarGlobalGradient g (L a) x)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => g.inner x (scalarH1ToL2 g b x • scalarGlobalGradient g a x +
        scalarH1ToL2 g a x • scalarGlobalGradient g b x)
        (scalarH1ToL2 g b x • scalarGlobalGradient g a x +
          scalarH1ToL2 g a x • scalarGlobalGradient g b x)) := by
    filter_upwards [hg] with x hx
    rw [hx]
  refine ⟨hp, hc, ?_, hg, ht.1, ht.2, he.1.congr hq, he.1, ?_, ?_,
    scalarH1NativeMultiplier_norm_sq_le g b B C hb hC a⟩
  · intro w hw
    exact scalarH1ToL2_injective g (Lp.ext (hw.trans hs.symm))
  · exact he.2.1.ae_eq (hq.fun_comp Real.sqrt)
  · rw [he.2.2, hc, integral_congr_ae hq]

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

private lemma native_metric_tendsto (g : SmoothRiemannianMetric I M)
    (B : ℕ → TensorH1Compl g 0 0) (b : TensorH1Compl g 0 0)
    (hB : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
      (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)))
      2 (riemannianVolumeMeasure I M g)) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let q := fun n x => g.inner x
    (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
    (scalarGlobalGradient g (B n) x - scalarGlobalGradient g b x)
  have hm n := (scalarGlobalGradient_sub_energy g (B n) b).2.1
  apply eLpNorm_tendsto_of_integral_sq hm
  have hn : Tendsto (fun n => ‖B n - b‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using (hB.sub_const b).norm.pow 2
  have hi : Tendsto (fun n => ∫ x, q n x ∂μ) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => integral_nonneg (fun x => metric_inner_self_nonneg g x _)) _ hn
    intro n
    have h := (scalarGlobalGradient_sub_energy g (B n) b).2.2
    change ‖B n - b‖ ^ 2 = _ + ∫ x, q n x ∂μ at h
    linarith [sq_nonneg ‖scalarH1ToL2 g (B n - b)‖]
  simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using hi

/-- The actual bounded products of the radius-n+1 truncations converge as a whole;
the difference bound is uniform in both truncation indices. -/
theorem scalarH1NativeMultiplier_truncations (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ))
    (a : TensorH1Compl g 0 0) :
  let μ := riemannianVolumeMeasure I M g
  let L := scalarH1NativeMultiplier g b B C hb hC
  let R : ℕ → {R : ℝ // 0 < R} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  let A : ℕ → ℝ≥0 := fun n => ⟨(n : ℝ) + 1, by positivity⟩
  let aN := fun n => scalarH1Truncation g (R n) a
  ∃ hA : ∀ n : ℕ, ∀ᵐ x ∂μ, |scalarH1ToL2 g (aN n) x| ≤ (A n : ℝ),
    let P := fun n => scalarH1BoundedProduct g (aN n) b (A n) B (hA n) hb
    (∀ n m : ℕ, ‖P n - P m‖ ^ 2 ≤
      2 * ((B : ℝ) ^ 2 + (C : ℝ) ^ 2) * ‖aN n - aN m‖ ^ 2) ∧
    Tendsto P atTop (𝓝 (L a)) ∧
    (∀ n : ℕ, Integrable (fun x => g.inner x
      (scalarGlobalGradient g (P n) x - scalarGlobalGradient g (L a) x)
      (scalarGlobalGradient g (P n) x - scalarGlobalGradient g (L a) x)) μ ∧
      MemLp (fun x => Real.sqrt (g.inner x
        (scalarGlobalGradient g (P n) x - scalarGlobalGradient g (L a) x)
        (scalarGlobalGradient g (P n) x - scalarGlobalGradient g (L a) x))) 2 μ) ∧
    Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (P n) x - scalarGlobalGradient g (L a) x)
      (scalarGlobalGradient g (P n) x - scalarGlobalGradient g (L a) x))) 2 μ) atTop (𝓝 0) := by
  let L := scalarH1NativeMultiplier g b B C hb hC
  let aN := fun n => scalarH1Truncation g (truncationRadius n) a
  refine ⟨truncation_bounded g a, ?_⟩
  let P := fun n => scalarH1BoundedProduct g (aN n) b (truncationBound n) B
    (truncation_bounded g a n) hb
  have he n : P n = L (aN n) :=
    (scalarH1NativeMultiplier_boundedProduct g b B C hb hC (aN n)
      (truncationBound n) (truncation_bounded g a n)).symm
  have hAN : Tendsto aN atTop (𝓝 a) := (scalarH1Truncation_tendsto g a).2.1
  have hlim : Tendsto P atTop (𝓝 (L a)) := by
    change Tendsto (fun n => P n) atTop (𝓝 (L a))
    simp_rw [he]
    exact (L.continuous.tendsto a).comp hAN
  refine ⟨?_, hlim, fun n => ⟨(scalarGlobalGradient_sub_energy g (P n) (L a)).1,
    (scalarGlobalGradient_sub_energy g (P n) (L a)).2.1⟩, native_metric_tendsto g P (L a) hlim⟩
  intro n m
  change ‖P n - P m‖ ^ 2 ≤ _
  rw [he n, he m, ← map_sub]
  exact scalarH1NativeMultiplier_norm_sq_le g b B C hb hC (aN n - aN m)

/-- An actual compact smooth coefficient gives the literal existing smooth multiplier. -/
theorem scalarH1NativeMultiplier_smooth (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hfc : HasCompactSupport φ)
    (B C : ℝ≥0) (hB : ∀ x, |φ x| ≤ (B : ℝ))
    (hC : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ (C : ℝ)) :
  let μ := riemannianVolumeMeasure I M g
  let b := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g φ hφ hfc⟩
  ∃ (hb : ∀ᵐ x ∂μ, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hc : ∀ᵐ x ∂μ, Real.sqrt (g.inner x (scalarGlobalGradient g b x)
      (scalarGlobalGradient g b x)) ≤ (C : ℝ)),
    scalarH1NativeMultiplier g b B C hb hc =
      scalarH1Mul g φ hφ B C B.coe_nonneg C.coe_nonneg hB hC := by
  let S : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g φ hφ hfc⟩
  let b := smoothToTensorH1Compl g 0 0 S
  have hs : (fun x => scalarH1ToL2 g b x) =ᵐ[riemannianVolumeMeasure I M g] φ := by
    dsimp only [b]
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [S, SmoothCcTensor.scalar0_ofScalar] using
      (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).coeFn_toLp
  have hg : (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (gradFun g φ x : E)) := by
    simpa only [S, SmoothCcTensor.scalar0_ofScalar] using scalarGlobalGradient_apply_core g S
  have hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ) := by
    filter_upwards [hs] with x hx
    rw [hx]
    exact hB x
  have hc : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x)
        (scalarGlobalGradient g b x)) ≤ (C : ℝ) := by
    filter_upwards [hg] with x hx
    rw [hx]
    exact hC x
  refine ⟨hb, hc, ?_⟩
  apply scalarH1Mul_unique_of_scalar
  intro a
  filter_upwards [scalarH1NativeMultiplier_ae g b B C hb hc a, hs] with x hx hy
  rw [hx, hy, mul_comm]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
