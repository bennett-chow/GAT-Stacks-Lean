/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1RelativeOperations

/-!
# Continuity and the relative ideal law for native bounded scalar products

The existing native product is continuous along H¹-convergent sequences with
uniform essential scalar bounds. Its actual physical energy errors converge,
and multiplication preserves the existing relative domain when one factor lies there.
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
/-- Scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel. -/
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

private lemma bounded_limit {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : ℕ → X → ℝ} {u : X → ℝ} (K : ℝ≥0)
    (hv : ∀ n, ∀ᵐ x ∂μ, |v n x| ≤ (K : ℝ))
    (hlim : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 μ) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, |u x| ≤ (K : ℝ) := by
  have hs := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) hlim
  obtain ⟨ns, _, hns⟩ := hs.exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.mpr hv] with x hx hb
  exact le_of_tendsto hx.abs (Eventually.of_forall fun n => hb (ns n))

private lemma weighted_integrable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v u Q : X → ℝ} (hv : AEStronglyMeasurable v μ) (hu : AEStronglyMeasurable u μ)
    (hQ : Integrable Q μ) (K : ℝ≥0)
    (hvK : ∀ᵐ x ∂μ, |v x| ≤ (K : ℝ)) (huK : ∀ᵐ x ∂μ, |u x| ≤ (K : ℝ)) :
    Integrable (fun x => (v x - u x) ^ 2 * Q x) μ := by
  apply hQ.bdd_mul (c := (2 * (K : ℝ)) ^ 2) ((hv.sub hu).pow 2)
  filter_upwards [hvK, huK] with x hx hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hd : |v x - u x| ≤ 2 * (K : ℝ) := (abs_sub _ _).trans (by linarith)
  simpa only [sq_abs, Pi.pow_apply, Pi.sub_apply] using
    (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd

private lemma weighted_tendsto {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : ℕ → X → ℝ} {u Q : X → ℝ}
    (hv : ∀ n, AEStronglyMeasurable (v n) μ) (hu : AEStronglyMeasurable u μ)
    (hQ : Integrable Q μ) (hQpos : ∀ x, 0 ≤ Q x) (K : ℝ≥0)
    (hvK : ∀ n, ∀ᵐ x ∂μ, |v n x| ≤ (K : ℝ)) (huK : ∀ᵐ x ∂μ, |u x| ≤ (K : ℝ))
    (hlim : Tendsto (fun n => eLpNorm (fun x => v n x - u x) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (v n x - u x) ^ 2 * Q x ∂μ) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hs := tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) (hlim.comp hns)
  obtain ⟨ms, _, hms⟩ := hs.exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  have hh := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n x => (v (ns (ms n)) x - u x) ^ 2 * Q x)
    (f := fun _ => (0 : ℝ)) (fun x => (2 * (K : ℝ)) ^ 2 * Q x)
    (fun n => (((hv _).sub hu).pow 2).mul hQ.aestronglyMeasurable)
    (hQ.const_mul _) (fun n => ?_) ?_
  · simpa only [integral_zero] using hh
  · filter_upwards [hvK (ns (ms n)), huK] with x hx hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hQpos x))]
    apply mul_le_mul_of_nonneg_right _ (hQpos x)
    have hd : |v (ns (ms n)) x - u x| ≤ 2 * (K : ℝ) := (abs_sub _ _).trans (by linarith)
    simpa only [sq_abs, Pi.pow_apply, Pi.sub_apply] using
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hd
  · filter_upwards [hms] with x hx
    simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_mul] using
      ((hx.sub_const (u x)).pow 2).mul_const (Q x)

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

omit [Module.Finite ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_four_sq (g : SmoothRiemannianMetric I M) (x : M)
    (v w z t : TangentSpace I x) :
    g.inner x (v + w + z + t) (v + w + z + t) ≤
      4 * (g.inner x v v + g.inner x w w + g.inner x z z + g.inner x t t) := by
  have hab (a b : TangentSpace I x) :
      g.inner x (a + b) (a + b) ≤ 2 * g.inner x a a + 2 * g.inner x b b := by
    have hn := metric_inner_self_nonneg g x (a - b)
    simp only [map_sub, sub_apply, map_add, add_apply] at hn ⊢
    linarith
  have h := hab (v + w) (z + t)
  rw [← add_assoc] at h
  linarith [hab v w, hab z t]

private lemma product_energy_tendsto (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (s t : ℕ → TensorH1Compl g 0 0) (A B : ℝ≥0)
    (hs : ∀ n, ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g (s n) x| ≤ (A : ℝ))
    (ht : ∀ n, ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g (t n) x| ≤ (B : ℝ))
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hsa : Tendsto s atTop (𝓝 a)) (htb : Tendsto t atTop (𝓝 b)) :
    let w := scalarH1BoundedProduct g a b A B ha hb
    let wn := fun n => scalarH1BoundedProduct g (s n) (t n) A B (hs n) (ht n)
    Tendsto (fun n => ∫ x, g.inner x (scalarGlobalGradient g (wn n) x - scalarGlobalGradient g w x)
      (scalarGlobalGradient g (wn n) x - scalarGlobalGradient g w x)
      ∂riemannianVolumeMeasure I M g) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  let u := scalarH1ToL2 g a
  let v := scalarH1ToL2 g b
  let un := fun n => scalarH1ToL2 g (s n)
  let vn := fun n => scalarH1ToL2 g (t n)
  let w := scalarH1BoundedProduct g a b A B ha hb
  let wn := fun n => scalarH1BoundedProduct g (s n) (t n) A B (hs n) (ht n)
  let qa := fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
  let qb := fun x => g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)
  let da := fun n x => g.inner x (scalarGlobalGradient g (s n) x - scalarGlobalGradient g a x)
    (scalarGlobalGradient g (s n) x - scalarGlobalGradient g a x)
  let db := fun n x => g.inner x (scalarGlobalGradient g (t n) x - scalarGlobalGradient g b x)
    (scalarGlobalGradient g (t n) x - scalarGlobalGradient g b x)
  let q := fun n x => g.inner x (scalarGlobalGradient g (wn n) x - scalarGlobalGradient g w x)
    (scalarGlobalGradient g (wn n) x - scalarGlobalGradient g w x)
  let eu := fun n x => (un n x - u x) ^ 2 * qb x
  let ev := fun n x => (vn n x - v x) ^ 2 * qa x
  have hju := (scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hsa
  have hjv := (scalarH1ToL2 g).continuous.continuousAt.tendsto.comp htb
  have huL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hju
  have hvL := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hjv
  have hiu n : Integrable (eu n) μ := weighted_integrable (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _) (scalarGlobalGradient_energy g b).1 A (hs n) ha
  have hiv n : Integrable (ev n) μ := weighted_integrable (Lp.aestronglyMeasurable _)
    (Lp.aestronglyMeasurable _) (scalarGlobalGradient_energy g a).1 B (ht n) hb
  have hlu : Tendsto (fun n => ∫ x, eu n x ∂μ) atTop (𝓝 0) := weighted_tendsto
    (fun n => Lp.aestronglyMeasurable (un n)) (Lp.aestronglyMeasurable u)
    (scalarGlobalGradient_energy g b).1 (fun x => metric_inner_self_nonneg g x _) A hs ha huL
  have hlv : Tendsto (fun n => ∫ x, ev n x ∂μ) atTop (𝓝 0) := weighted_tendsto
    (fun n => Lp.aestronglyMeasurable (vn n)) (Lp.aestronglyMeasurable v)
    (scalarGlobalGradient_energy g a).1 (fun x => metric_inner_self_nonneg g x _) B ht hb hvL
  have hida n : Integrable (da n) μ := (scalarGlobalGradient_sub_energy g (s n) a).1
  have hidb n : Integrable (db n) μ := (scalarGlobalGradient_sub_energy g (t n) b).1
  have hpoint n : ∀ᵐ x ∂μ, q n x ≤
      4 * ((A : ℝ) ^ 2 * db n x + eu n x + (B : ℝ) ^ 2 * da n x + ev n x) := by
    filter_upwards [scalarH1BoundedProduct_gradient g (s n) (t n) A B (hs n) (ht n),
      scalarH1BoundedProduct_gradient g a b A B ha hb, hs n, ht n] with x hn hw hu hv
    change scalarGlobalGradient g (wn n) x = _ at hn
    change scalarGlobalGradient g w x = _ at hw
    have heq : scalarGlobalGradient g (wn n) x - scalarGlobalGradient g w x =
        un n x • (scalarGlobalGradient g (t n) x - scalarGlobalGradient g b x) +
        (un n x - u x) • scalarGlobalGradient g b x +
        vn n x • (scalarGlobalGradient g (s n) x - scalarGlobalGradient g a x) +
        (vn n x - v x) • scalarGlobalGradient g a x := by
      rw [hn, hw]
      dsimp only [un, vn, u, v]
      module
    dsimp only [q]
    rw [heq]
    have he := metric_four_sq g x
      (un n x • (scalarGlobalGradient g (t n) x - scalarGlobalGradient g b x))
      ((un n x - u x) • scalarGlobalGradient g b x)
      (vn n x • (scalarGlobalGradient g (s n) x - scalarGlobalGradient g a x))
      ((vn n x - v x) • scalarGlobalGradient g a x)
    have hmul (c : ℝ) (z : TangentSpace I x) :
        g.inner x (c • z) (c • z) = c ^ 2 * g.inner x z z := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    simp only [hmul] at he
    have hu2 : (un n x) ^ 2 ≤ (A : ℝ) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) A.coe_nonneg).mpr hu
    have hv2 : (vn n x) ^ 2 ≤ (B : ℝ) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) B.coe_nonneg).mpr hv
    have h1 := mul_le_mul_of_nonneg_right hu2 (metric_inner_self_nonneg g x
      (scalarGlobalGradient g (t n) x - scalarGlobalGradient g b x))
    have h2 := mul_le_mul_of_nonneg_right hv2 (metric_inner_self_nonneg g x
      (scalarGlobalGradient g (s n) x - scalarGlobalGradient g a x))
    dsimp only [db, da, eu, ev, qa, qb]
    linarith
  have hbound n : (∫ x, q n x ∂μ) ≤ 4 * ((A : ℝ) ^ 2 * ∫ x, db n x ∂μ +
      ∫ x, eu n x ∂μ + (B : ℝ) ^ 2 * ∫ x, da n x ∂μ + ∫ x, ev n x ∂μ) := by
    have hi1 := (hidb n).const_mul ((A : ℝ) ^ 2)
    have hi3 := (hida n).const_mul ((B : ℝ) ^ 2)
    have hi12 : Integrable (fun x => (A : ℝ) ^ 2 * db n x + eu n x) μ := hi1.add (hiu n)
    have hi123 : Integrable (fun x => (A : ℝ) ^ 2 * db n x + eu n x +
        (B : ℝ) ^ 2 * da n x) μ := hi12.add hi3
    have h := integral_mono_ae (scalarGlobalGradient_sub_energy g (wn n) w).1
      ((hi123.add (hiv n)).const_mul 4) (hpoint n)
    have he : (∫ x, (A : ℝ) ^ 2 * db n x + eu n x +
        (B : ℝ) ^ 2 * da n x + ev n x ∂μ) =
        (A : ℝ) ^ 2 * ∫ x, db n x ∂μ + ∫ x, eu n x ∂μ +
        (B : ℝ) ^ 2 * ∫ x, da n x ∂μ + ∫ x, ev n x ∂μ := by
      rw [integral_add hi123 (hiv n), integral_add hi12 hi3,
        integral_add hi1 (hiu n), integral_const_mul, integral_const_mul]
    change (∫ x, q n x ∂μ) ≤ ∫ x, 4 *
      ((A : ℝ) ^ 2 * db n x + eu n x + (B : ℝ) ^ 2 * da n x + ev n x) ∂μ at h
    rw [integral_const_mul, he] at h
    exact h
  have hl := ((((native_energy_tendsto g t b htb).const_mul ((A : ℝ) ^ 2)).add hlu).add
    ((native_energy_tendsto g s a hsa).const_mul ((B : ℝ) ^ 2))).add hlv
  apply squeeze_zero (fun n => integral_nonneg fun x => metric_inner_self_nonneg g x _) hbound
  simpa only [mul_zero, add_zero] using hl.const_mul 4

private lemma lp_sub_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (u v : Lp ℝ 2 μ) : ‖u - v‖ ^ 2 = ∫ x, (u x - v x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [hx, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma product_scalar_tendsto (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (s t : ℕ → TensorH1Compl g 0 0) (A B : ℝ≥0)
    (hs : ∀ n, ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g (s n) x| ≤ (A : ℝ))
    (ht : ∀ n, ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g (t n) x| ≤ (B : ℝ))
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hsa : Tendsto s atTop (𝓝 a)) (htb : Tendsto t atTop (𝓝 b)) :
    Tendsto (fun n => scalarH1ToL2 g (scalarH1BoundedProduct g (s n) (t n) A B (hs n) (ht n)))
      atTop (𝓝 (scalarH1ToL2 g (scalarH1BoundedProduct g a b A B ha hb))) := by
  let μ := riemannianVolumeMeasure I M g
  let u := scalarH1ToL2 g a
  let v := scalarH1ToL2 g b
  let un := fun n => scalarH1ToL2 g (s n)
  let vn := fun n => scalarH1ToL2 g (t n)
  let w := scalarH1ToL2 g (scalarH1BoundedProduct g a b A B ha hb)
  let wn := fun n => scalarH1ToL2 g (scalarH1BoundedProduct g (s n) (t n) A B (hs n) (ht n))
  have hbound n : ‖wn n - w‖ ^ 2 ≤
      (2 * (A : ℝ) ^ 2) * ‖vn n - v‖ ^ 2 + (2 * (B : ℝ) ^ 2) * ‖un n - u‖ ^ 2 := by
    simp only [lp_sub_norm_sq]
    have hi1 : Integrable (fun x => (2 * (A : ℝ) ^ 2) * (vn n x - v x) ^ 2) μ := by
      simpa only [Pi.sub_apply] using
        ((Lp.memLp (vn n)).sub (Lp.memLp v)).integrable_sq.const_mul (2 * (A : ℝ) ^ 2)
    have hi2 : Integrable (fun x => (2 * (B : ℝ) ^ 2) * (un n x - u x) ^ 2) μ := by
      simpa only [Pi.sub_apply] using
        ((Lp.memLp (un n)).sub (Lp.memLp u)).integrable_sq.const_mul (2 * (B : ℝ) ^ 2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
    apply integral_mono_ae ((Lp.memLp (wn n)).sub (Lp.memLp w)).integrable_sq (hi1.add hi2)
    filter_upwards [scalarH1BoundedProduct_ae g (s n) (t n) A B (hs n) (ht n),
      scalarH1BoundedProduct_ae g a b A B ha hb, hs n, hb] with x hn hw hu hv
    change wn n x = un n x * vn n x at hn
    change w x = u x * v x at hw
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hn, hw]
    have heq : un n x * vn n x - u x * v x =
        un n x * (vn n x - v x) + (un n x - u x) * v x := by ring
    rw [heq]
    have hsum := (add_sq_le (a := un n x * (vn n x - v x))
      (b := (un n x - u x) * v x))
    have hu2 : (un n x) ^ 2 ≤ (A : ℝ) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) A.coe_nonneg).mpr hu
    have hv2 : (v x) ^ 2 ≤ (B : ℝ) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) B.coe_nonneg).mpr hv
    have h1 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg (vn n x - v x))
    have h2 := mul_le_mul_of_nonneg_left hv2 (sq_nonneg (un n x - u x))
    simp only [mul_pow] at hsum
    nlinarith
  have hju := ((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hsa).sub_const u
  have hjv := ((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp htb).sub_const v
  have hz := (hjv.norm.pow 2 |>.const_mul (2 * (A : ℝ) ^ 2)).add
    (hju.norm.pow 2 |>.const_mul (2 * (B : ℝ) ^ 2))
  have hsq : Tendsto (fun n => ‖wn n - w‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) hbound (by
      simpa only [u, v, un, vn, Function.comp_def, sub_self, norm_zero,
        zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hz)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt

/-- Uniform essential bounds pass to the limits, and the existing bounded products
converge as a whole in native H¹, scalar L² and the actual physical gradient energy. -/
theorem exists_scalarH1BoundedProduct_tendsto (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (s t : ℕ → TensorH1Compl g 0 0) (A B : ℝ≥0)
    (hs : ∀ n, ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g (s n) x| ≤ (A : ℝ))
    (ht : ∀ n, ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g (t n) x| ≤ (B : ℝ))
    (hsa : Tendsto s atTop (𝓝 a)) (htb : Tendsto t atTop (𝓝 b)) :
    let μ := riemannianVolumeMeasure I M g
    ∃ (ha : ∀ᵐ x ∂μ, |scalarH1ToL2 g a x| ≤ (A : ℝ))
      (hb : ∀ᵐ x ∂μ, |scalarH1ToL2 g b x| ≤ (B : ℝ)),
      let w := scalarH1BoundedProduct g a b A B ha hb
      let wn := fun n => scalarH1BoundedProduct g (s n) (t n) A B (hs n) (ht n)
      let err := fun n x => scalarGlobalGradient g (wn n) x - scalarGlobalGradient g w x
      Tendsto wn atTop (𝓝 w) ∧
      Tendsto (fun n => scalarH1ToL2 g (wn n)) atTop (𝓝 (scalarH1ToL2 g w)) ∧
      (∀ n, MemLp (fun x => Real.sqrt (g.inner x (err n x) (err n x))) 2 μ ∧
        Integrable (fun x => g.inner x (err n x) (err n x)) μ) ∧
      Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x (err n x) (err n x))) 2 μ)
        atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, g.inner x (err n x) (err n x) ∂μ) atTop (𝓝 0) := by
  let μ := riemannianVolumeMeasure I M g
  have ha := bounded_limit A hs ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    ((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp hsa))
  have hb := bounded_limit B ht ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    ((scalarH1ToL2 g).continuous.continuousAt.tendsto.comp htb))
  refine ⟨ha, hb, ?_⟩
  let w := scalarH1BoundedProduct g a b A B ha hb
  let wn := fun n => scalarH1BoundedProduct g (s n) (t n) A B (hs n) (ht n)
  have hscalar := product_scalar_tendsto g a b s t A B hs ht ha hb hsa htb
  have henergy := product_energy_tendsto g a b s t A B hs ht ha hb hsa htb
  change Tendsto (fun n => scalarH1ToL2 g (wn n)) atTop (𝓝 (scalarH1ToL2 g w)) at hscalar
  change Tendsto (fun n => ∫ x, g.inner x
    (scalarGlobalGradient g (wn n) x - scalarGlobalGradient g w x)
    (scalarGlobalGradient g (wn n) x - scalarGlobalGradient g w x) ∂μ) atTop (𝓝 0) at henergy
  have hfinite n := scalarGlobalGradient_sub_energy g (wn n) w
  have hsq : Tendsto (fun n => ‖wn n - w‖ ^ 2) atTop (𝓝 0) := by
    have hh := ((hscalar.sub_const (scalarH1ToL2 g w)).norm.pow 2).add henergy
    have he n : ‖wn n - w‖ ^ 2 = ‖scalarH1ToL2 g (wn n) - scalarH1ToL2 g w‖ ^ 2 +
        ∫ x, g.inner x (scalarGlobalGradient g (wn n) x - scalarGlobalGradient g w x)
          (scalarGlobalGradient g (wn n) x - scalarGlobalGradient g w x) ∂μ := by
      simpa only [map_sub] using (hfinite n).2.2
    simpa only [← he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] using hh
  have hnative : Tendsto wn atTop (𝓝 w) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hsq.sqrt
  refine ⟨hnative, hscalar, fun n => ⟨(hfinite n).2.1, (hfinite n).1⟩, ?_, henergy⟩
  apply eLpNorm_tendsto_of_integral_sq (fun n => (hfinite n).2.1)
  simpa only [Real.sq_sqrt (metric_inner_self_nonneg g _ _)] using henergy

private lemma exists_bounded_identity (R : ℝ≥0) :
    ∃ (F : ℝ → ℝ) (K C : ℝ≥0), ContDiff ℝ ∞ F ∧ F 0 = 0 ∧
      (∀ t, |deriv F t| ≤ (K : ℝ)) ∧ (∀ t, |F t| ≤ (C : ℝ)) ∧
      ∀ t, |t| ≤ (R : ℝ) → F t = t := by
  let χ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  let F : ℝ → ℝ := fun t => χ t * t
  have hF : ContDiff ℝ ∞ F := χ.contDiff.mul contDiff_id
  have hc : HasCompactSupport F := χ.hasCompactSupport.mul_right
  obtain ⟨K, hK⟩ := hc.deriv.exists_bound_of_continuous (hF.continuous_deriv (by simp))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hF.continuous
  refine ⟨F, ⟨max K 0, le_max_right _ _⟩, ⟨max C 0, le_max_right _ _⟩,
    hF, by simp [F], ?_, ?_, ?_⟩
  · intro t
    exact (show |deriv F t| ≤ K by simpa only [Real.norm_eq_abs] using hK t).trans
      (le_max_left K 0)
  · intro t
    exact (show |F t| ≤ C by simpa only [Real.norm_eq_abs] using hC t).trans
      (le_max_left C 0)
  · intro t ht
    have ht' : t ∈ Metric.closedBall (0 : ℝ) χ.rIn := by
      simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      change |t| ≤ (R : ℝ) + 1
      linarith
    simp only [F, χ.one_of_mem_closedBall ht', one_mul]

private lemma relative_bounded_core_sequence (g : SmoothRiemannianMetric I M) (U : Set M)
    (a : TensorH1Compl g 0 0) (A : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hrel : a ∈ scalarRelativeFormDomain g U) :
    ∃ (S : ℕ → SmoothCcTensorH1 g 0 0) (C : ℝ≥0),
      (∀ n, tsupport (TensorRSField.scalar0 (S n).toCcTensor.toSection) ⊆ U) ∧
      (∀ n, ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        |scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 (S n)) x| ≤ (C : ℝ)) ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) := by
  classical
  have hclosure := hrel
  rw [← SetLike.mem_coe, scalarRelativeFormDomain_coe] at hclosure
  obtain ⟨r, hr, hlim⟩ := mem_closure_iff_seq_limit.mp hclosure
  choose f hf hfc hU he using hr
  let R := fun n => (⟨SmoothCcTensor.ofScalar g (f n) (hf n) (hfc n)⟩ : SmoothCcTensorH1 g 0 0)
  have hR : ∀ n, tsupport (TensorRSField.scalar0 (R n).toCcTensor.toSection) ⊆ U := by
    intro n
    simpa only [R, SmoothCcTensor.scalar0_ofScalar] using hU n
  have hRlim : Tendsto (fun n => smoothToTensorH1Compl g 0 0 (R n)) atTop (𝓝 a) := by
    convert hlim using 1
    exact funext (fun n => (he n).symm)
  obtain ⟨F, K, C, hF, hF0, hK, hC, hid⟩ := exists_bounded_identity A
  obtain ⟨_, b, _, hu, _, _, hseq⟩ :=
    exists_scalarH1_relative_smooth_comp g U F hF hF0 K hK a hrel
  have hab : a = b := hu a (by
    filter_upwards [ha] with x hx
    exact (hid _ hx).symm)
  rw [← hab] at hseq
  let S := fun n => SmoothCcTensorH1.compScalar g F hF hF0 (R n)
  refine ⟨S, C, (hseq R hR hRlim).1, ?_, (hseq R hR hRlim).2⟩
  intro n
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  filter_upwards [(SmoothCcTensor.memLp_scalar0 g (S n).toCcTensor 2).coeFn_toLp] with x hx
  rw [hx]
  simpa only [S, SmoothCcTensorH1.scalar0_compScalar] using
    hC (TensorRSField.scalar0 (R n).toCcTensor.toSection x)

private lemma core_product_mem_relative (g : SmoothRiemannianMetric I M) (U : Set M)
    (S : SmoothCcTensorH1 g 0 0) (b : TensorH1Compl g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hsupp : tsupport (TensorRSField.scalar0 S.toCcTensor.toSection) ⊆ U) :
    scalarH1BoundedProduct g (smoothToTensorH1Compl g 0 0 S) b A B ha hb ∈
      scalarRelativeFormDomain g U := by
  let φ := TensorRSField.scalar0 S.toCcTensor.toSection
  have hφ := TensorRSField.scalar0_smooth S.toCcTensor.toSection
  have hc := SmoothCcTensor.scalar0_hasCompactSupport g S.toCcTensor
  obtain ⟨C, D, hC, hD, hval, hgrad⟩ := exists_scalarH1Mul_bounds_of_compactSupport g φ hφ hc
  have hmem := scalarH1Mul_mem_relative g φ hφ C D hC hD hval hgrad U hsupp b
  have hcore : (fun x => scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) x)
      =ᵐ[riemannianVolumeMeasure I M g] φ := by
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    exact (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).coeFn_toLp
  obtain ⟨hp, he⟩ := scalarH1Mul_scalar g φ hφ C D hC hD hval hgrad b
  have heq := scalarH1BoundedProduct_unique g (smoothToTensorH1Compl g 0 0 S) b A B ha hb
    (scalarH1Mul g φ hφ C D hC hD hval hgrad b) (by
      rw [he]
      filter_upwards [hp.coeFn_toLp, hcore] with x hx hy
      rw [hx, hy])
  exact heq ▸ hmem

/-- A bounded native product belongs to the original relative domain whenever either
factor belongs to it. The assertion holds for every set, with no boundary hypothesis. -/
theorem scalarH1BoundedProduct_mem_relative (g : SmoothRiemannianMetric I M) (U : Set M)
    (a b : TensorH1Compl g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hrel : a ∈ scalarRelativeFormDomain g U ∨ b ∈ scalarRelativeFormDomain g U) :
    scalarH1BoundedProduct g a b A B ha hb ∈ scalarRelativeFormDomain g U := by
  have hleft (a b : TensorH1Compl g 0 0) (A B : ℝ≥0)
      (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
      (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
      (hm : a ∈ scalarRelativeFormDomain g U) :
      scalarH1BoundedProduct g a b A B ha hb ∈ scalarRelativeFormDomain g U := by
    obtain ⟨S, C, hS, hC, hlim⟩ := relative_bounded_core_sequence g U a A ha hm
    obtain ⟨ha', hb', hnative, _⟩ := exists_scalarH1BoundedProduct_tendsto g a b
      (fun n => smoothToTensorH1Compl g 0 0 (S n)) (fun _ => b) C B hC (fun _ => hb)
      hlim tendsto_const_nhds
    have hh := scalarRelativeFormDomain_mem_of_tendsto g U _ _
      (fun n => core_product_mem_relative g U (S n) b C B (hC n) hb (hS n)) hnative
    rw [scalarH1BoundedProduct_bounds_independent g a b C B A B ha' hb' ha hb] at hh
    exact hh
  rcases hrel with hrel | hrel
  · exact hleft a b A B ha hb hrel
  · rw [scalarH1BoundedProduct_comm]
    exact hleft b a B A hb ha hrel

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
