/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
import RicciFlow.Analysis.Sobolev.ScalarH1SmoothComposition
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Products of bounded native scalar H¹ elements

Polarization of a smooth bounded-derivative square extension constructs the product
inside the existing completion. Bounds apply only almost everywhere to the actual
scalar L² representatives; the gradient and energy use the physical metric.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

private lemma exists_bounded_square (R : ℝ≥0) :
    ∃ (F : ℝ → ℝ) (K : ℝ≥0), ContDiff ℝ ∞ F ∧ F 0 = 0 ∧
      (∀ t, |deriv F t| ≤ (K : ℝ)) ∧
      ∀ t, |t| ≤ (R : ℝ) → F t = t ^ 2 ∧ deriv F t = 2 * t := by
  let χ : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by positivity, by linarith⟩
  let F : ℝ → ℝ := fun t => χ t * t ^ 2
  have hF : ContDiff ℝ ∞ F := χ.contDiff.mul (contDiff_id.pow 2)
  have hc : HasCompactSupport F := χ.hasCompactSupport.mul_right
  obtain ⟨K, hK⟩ := hc.deriv.exists_bound_of_continuous (hF.continuous_deriv (by simp))
  refine ⟨F, ⟨max K 0, le_max_right _ _⟩, hF, by simp [F], ?_, ?_⟩
  · intro t
    have ht : |deriv F t| ≤ K := by simpa only [Real.norm_eq_abs] using hK t
    exact ht.trans (le_max_left K 0)
  · intro t ht
    have ht' : t ∈ Metric.ball (0 : ℝ) χ.rIn := by
      simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
      change |t| < (R : ℝ) + 1
      linarith
    have he : F =ᶠ[𝓝 t] fun s => s ^ 2 := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball ht'] with s hs
      simp only [F, hs, Pi.one_apply, one_mul]
    refine ⟨he.eq_of_nhds, ?_⟩
    rw [he.deriv_eq]
    simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma exists_square (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (A : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ)) :
    ∃ b : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g b x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (scalarH1ToL2 g a x) ^ 2) ∧
      (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => ((2 * scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) := by
  obtain ⟨F, K, hF, hF0, hK, hs⟩ := exists_bounded_square A
  obtain ⟨hf, b, hb, _, hg, _⟩ := exists_scalarH1_smooth_comp g F hF hF0 K hK a
  refine ⟨b, ?_, ?_⟩
  · rw [hb]
    filter_upwards [hf.coeFn_toLp, ha] with x hx ha'
    exact hx.trans (hs _ ha').1
  · filter_upwards [hg, ha] with x hx ha'
    simpa only [(hs _ ha').2] using hx

private lemma gradient_sub (g : SmoothRiemannianMetric I M) (a b : TensorH1Compl g 0 0) :
    (fun x => (scalarGlobalGradient g (a - b) x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (scalarGlobalGradient g a x - scalarGlobalGradient g b x : E)) := by
  filter_upwards [scalarGlobalGradient_add g a (-b), scalarGlobalGradient_smul g (-1) b]
    with x ha hb
  simp only [neg_one_smul] at hb
  simpa only [sub_eq_add_neg, hb] using ha

private lemma exists_product_raw (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ)) :
    ∃ w : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g w x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x) ∧
      (fun x => (scalarGlobalGradient g w x : E)) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (scalarH1ToL2 g a x • scalarGlobalGradient g b x +
          scalarH1ToL2 g b x • scalarGlobalGradient g a x : E)) := by
  have hplus : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |scalarH1ToL2 g (a + b) x| ≤ ((A + B : ℝ≥0) : ℝ) := by
    rw [map_add]
    filter_upwards [ha, hb, Lp.coeFn_add (scalarH1ToL2 g a) (scalarH1ToL2 g b)] with x hx hy hz
    rw [hz, Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add hx hy)
  have hminus : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |scalarH1ToL2 g (a - b) x| ≤ ((A + B : ℝ≥0) : ℝ) := by
    rw [map_sub]
    filter_upwards [ha, hb, Lp.coeFn_sub (scalarH1ToL2 g a) (scalarH1ToL2 g b)] with x hx hy hz
    rw [hz, Pi.sub_apply]
    exact (abs_sub _ _).trans (add_le_add hx hy)
  obtain ⟨p, hp, hgp⟩ := exists_square g (a + b) (A + B) hplus
  obtain ⟨m, hm, hgm⟩ := exists_square g (a - b) (A + B) hminus
  refine ⟨(1 / 4 : ℝ) • (p - m), ?_, ?_⟩
  · rw [map_smul, map_sub]
    have hpa := Lp.coeFn_add (scalarH1ToL2 g a) (scalarH1ToL2 g b)
    have hma := Lp.coeFn_sub (scalarH1ToL2 g a) (scalarH1ToL2 g b)
    rw [← map_add] at hpa
    rw [← map_sub] at hma
    filter_upwards [hp, hm, hpa, hma,
      Lp.coeFn_smul (1 / 4 : ℝ) (scalarH1ToL2 g p - scalarH1ToL2 g m),
      Lp.coeFn_sub (scalarH1ToL2 g p) (scalarH1ToL2 g m)] with x hp' hm' hpa' hma' hs hd
    simp only [hs, Pi.smul_apply, smul_eq_mul, hd, Pi.sub_apply, hp', hm', hpa', hma',
      Pi.add_apply]
    ring
  · have hpa := Lp.coeFn_add (scalarH1ToL2 g a) (scalarH1ToL2 g b)
    have hma := Lp.coeFn_sub (scalarH1ToL2 g a) (scalarH1ToL2 g b)
    rw [← map_add] at hpa
    rw [← map_sub] at hma
    filter_upwards [scalarGlobalGradient_smul g (1 / 4 : ℝ) (p - m),
      gradient_sub g p m, hgp, hgm, scalarGlobalGradient_add g a b, gradient_sub g a b,
      hpa, hma] with x hs hd hp' hm' hga hgb hua hub
    change scalarGlobalGradient g ((1 / 4 : ℝ) • (p - m)) x =
      (scalarH1ToL2 g a x • scalarGlobalGradient g b x +
        scalarH1ToL2 g b x • scalarGlobalGradient g a x : TangentSpace I x)
    simp only [hs, hd, hp', hm', hga, hgb, hua, hub, Pi.add_apply, Pi.sub_apply]
    simp only [smul_sub, smul_add, smul_smul]
    have hc : (1 / 4 : ℝ) * (2 * (scalarH1ToL2 g a x + scalarH1ToL2 g b x)) -
        (1 / 4 : ℝ) * (2 * (scalarH1ToL2 g a x - scalarH1ToL2 g b x)) =
        scalarH1ToL2 g b x := by ring
    have hd' : (1 / 4 : ℝ) * (2 * (scalarH1ToL2 g a x + scalarH1ToL2 g b x)) +
        (1 / 4 : ℝ) * (2 * (scalarH1ToL2 g a x - scalarH1ToL2 g b x)) =
        scalarH1ToL2 g a x := by ring
    have halg (c d : ℝ) (X Y : TangentSpace I x) :
        c • X + c • Y - (d • X - d • Y) = (c - d) • X + (c + d) • Y := by
      rw [sub_smul, add_smul]
      abel
    rw [halg, hc, hd', add_comm]

/-- The native product of two scalar H¹ elements with specified essential bounds. -/
def scalarH1BoundedProduct (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ)) :
    TensorH1Compl g 0 0 := (exists_product_raw g a b A B ha hb).choose

/-- The scalar representative of the produced native product is the actual raw product. -/
theorem scalarH1BoundedProduct_ae (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ)) :
    (fun x => scalarH1ToL2 g (scalarH1BoundedProduct g a b A B ha hb) x)
      =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x) :=
  (exists_product_raw g a b A B ha hb).choose_spec.1

/-- The canonical actual global gradient satisfies the product rule. -/
theorem scalarH1BoundedProduct_gradient (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ)) :
    (fun x => (scalarGlobalGradient g (scalarH1BoundedProduct g a b A B ha hb) x : E))
      =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => (scalarH1ToL2 g a x • scalarGlobalGradient g b x +
          scalarH1ToL2 g b x • scalarGlobalGradient g a x : E)) :=
  (exists_product_raw g a b A B ha hb).choose_spec.2

/-- The raw product has finite actual scalar L² norm and gives the exact quotient class. -/
theorem scalarH1BoundedProduct_scalar (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ)) :
    ∃ hp : MemLp (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x) 2
      (riemannianVolumeMeasure I M g),
      scalarH1ToL2 g (scalarH1BoundedProduct g a b A B ha hb) =
        hp.toLp (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x) := by
  have h := scalarH1BoundedProduct_ae g a b A B ha hb
  have hp := (memLp_congr_ae h).mp (Lp.memLp (scalarH1ToL2 g
    (scalarH1BoundedProduct g a b A B ha hb)))
  exact ⟨hp, Lp.ext (h.trans hp.coeFn_toLp.symm)⟩

/-- The actual scalar product determines a unique native H¹ element. -/
theorem scalarH1BoundedProduct_unique (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (w : TensorH1Compl g 0 0)
    (hw : (fun x => scalarH1ToL2 g w x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g a x * scalarH1ToL2 g b x)) :
    w = scalarH1BoundedProduct g a b A B ha hb :=
  scalarH1ToL2_injective g (Lp.ext (hw.trans (scalarH1BoundedProduct_ae g a b A B ha hb).symm))

/-- Changing the numerical witnesses of essential boundedness does not change the product. -/
theorem scalarH1BoundedProduct_bounds_independent (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (A B A' B' : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (ha' : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A' : ℝ))
    (hb' : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B' : ℝ)) :
    scalarH1BoundedProduct g a b A B ha hb = scalarH1BoundedProduct g a b A' B' ha' hb' :=
  scalarH1BoundedProduct_unique g a b A' B' ha' hb' _
    (scalarH1BoundedProduct_ae g a b A B ha hb)

/-- The native bounded scalar product is commutative. -/
theorem scalarH1BoundedProduct_comm (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ)) :
    scalarH1BoundedProduct g a b A B ha hb = scalarH1BoundedProduct g b a B A hb ha := by
  apply scalarH1BoundedProduct_unique
  simpa only [mul_comm] using scalarH1BoundedProduct_ae g a b A B ha hb

/-- On genuine native smooth compact cores the product is the literal scalar product lift. -/
theorem scalarH1BoundedProduct_core (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensorH1 g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 T) x| ≤ (B : ℝ)) :
    scalarH1BoundedProduct g (smoothToTensorH1Compl g 0 0 S)
      (smoothToTensorH1Compl g 0 0 T) A B ha hb =
      smoothToTensorH1Compl g 0 0 (scalarH1MulCore g
        (TensorRSField.scalar0 S.toCcTensor.toSection) (TensorRSField.scalar0_smooth _) T) := by
  symm
  apply scalarH1BoundedProduct_unique
  simp only [scalarH1ToL2_smoothToTensorH1Compl]
  filter_upwards [(SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).coeFn_toLp,
    (SmoothCcTensor.memLp_scalar0 g T.toCcTensor 2).coeFn_toLp,
    (SmoothCcTensor.memLp_scalar0 g
      (scalarH1MulCore g (TensorRSField.scalar0 S.toCcTensor.toSection)
        (TensorRSField.scalar0_smooth _) T).toCcTensor 2).coeFn_toLp] with x hS hT hP
  rw [hP, hS, hT]
  simp only [scalarH1MulCore, SmoothCcTensor.scalar0_ofScalar]

private lemma bounded_energy_term (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (A : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ)) :
    Integrable (fun x => (scalarH1ToL2 g a x) ^ 2 *
      g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x))
      (riemannianVolumeMeasure I M g) := by
  apply (scalarGlobalGradient_energy g b).1.bdd_mul (c := (A : ℝ) ^ 2)
    ((Lp.aestronglyMeasurable (scalarH1ToL2 g a)).pow 2)
  filter_upwards [ha] with x hx
  change ‖(scalarH1ToL2 g a x) ^ 2‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) A.coe_nonneg).mpr hx

/-- Both product-rule energies are integrable, and the exact coefficient-one H¹ identity
implies a safe bound depending only on the two essential scalar bounds. -/
theorem scalarH1BoundedProduct_energy (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (A B : ℝ≥0)
    (ha : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g a x| ≤ (A : ℝ))
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ)) :
    let μ := riemannianVolumeMeasure I M g
    let u := scalarH1ToL2 g a
    let v := scalarH1ToL2 g b
    let w := scalarH1BoundedProduct g a b A B ha hb
    let G := fun x => u x • scalarGlobalGradient g b x + v x • scalarGlobalGradient g a x
    Integrable (fun x => u x ^ 2 * g.inner x (scalarGlobalGradient g b x)
      (scalarGlobalGradient g b x)) μ ∧
    Integrable (fun x => v x ^ 2 * g.inner x (scalarGlobalGradient g a x)
      (scalarGlobalGradient g a x)) μ ∧
    Integrable (fun x => g.inner x (G x) (G x)) μ ∧
    ‖w‖ ^ 2 = ‖scalarH1ToL2 g w‖ ^ 2 + ∫ x, g.inner x (G x) (G x) ∂μ ∧
    ‖w‖ ^ 2 ≤ 2 * (B : ℝ) ^ 2 * ‖a‖ ^ 2 + 2 * (A : ℝ) ^ 2 * ‖b‖ ^ 2 := by
  let μ := riemannianVolumeMeasure I M g
  let u := scalarH1ToL2 g a
  let v := scalarH1ToL2 g b
  let w := scalarH1BoundedProduct g a b A B ha hb
  let G := fun x => u x • scalarGlobalGradient g b x + v x • scalarGlobalGradient g a x
  let qa := fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
  let qb := fun x => g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)
  have hea := scalarGlobalGradient_energy g a
  have heb := scalarGlobalGradient_energy g b
  have hew := scalarGlobalGradient_energy g w
  have hg := scalarH1BoundedProduct_gradient g a b A B ha hb
  have heq : (fun x => g.inner x (scalarGlobalGradient g w x) (scalarGlobalGradient g w x))
      =ᵐ[μ] (fun x => g.inner x (G x) (G x)) := by
    filter_upwards [hg] with x hx
    change scalarGlobalGradient g w x = G x at hx
    rw [hx]
  have hi := hew.1.congr heq
  have hn : ‖w‖ ^ 2 = ‖scalarH1ToL2 g w‖ ^ 2 + ∫ x, g.inner x (G x) (G x) ∂μ := by
    rw [hew.2.2, integral_congr_ae heq]
  refine ⟨bounded_energy_term g a b A ha, bounded_energy_term g b a B hb, hi, hn, ?_⟩
  have hs : ‖scalarH1ToL2 g w‖ ≤ (B : ℝ) * ‖u‖ := by
    calc
      _ ≤ ‖(B : ℝ) • u‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [scalarH1BoundedProduct_ae g a b A B ha hb, hb,
          Lp.coeFn_smul (B : ℝ) u] with x hx hy hz
        rw [hx, hz, Pi.smul_apply, smul_eq_mul]
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg B.coe_nonneg]
        exact (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans_eq (mul_comm _ _)
      _ = (B : ℝ) * ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg B.coe_nonneg]
  have hpoint : ∀ᵐ x ∂μ, g.inner x (G x) (G x) ≤
      2 * (A : ℝ) ^ 2 * qb x + 2 * (B : ℝ) ^ 2 * qa x := by
    filter_upwards [ha, hb] with x hax hbx
    have hab := metric_inner_self_nonneg g x
      (u x • scalarGlobalGradient g b x - v x • scalarGlobalGradient g a x)
    have h1 := (sq_le_sq₀ (abs_nonneg _) A.coe_nonneg).mpr hax
    have h2 := (sq_le_sq₀ (abs_nonneg _) B.coe_nonneg).mpr hbx
    simp only [sq_abs] at h1 h2
    have h1' := mul_le_mul_of_nonneg_right h1
      (metric_inner_self_nonneg g x (scalarGlobalGradient g b x))
    have h2' := mul_le_mul_of_nonneg_right h2
      (metric_inner_self_nonneg g x (scalarGlobalGradient g a x))
    dsimp only [G, qa, qb]
    simp only [map_add, add_apply, map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul] at hab ⊢
    nlinarith
  have he : (∫ x, g.inner x (G x) (G x) ∂μ) ≤
      2 * (A : ℝ) ^ 2 * ∫ x, qb x ∂μ + 2 * (B : ℝ) ^ 2 * ∫ x, qa x ∂μ := by
    have hr := integral_add (heb.1.const_mul (2 * (A : ℝ) ^ 2))
      (hea.1.const_mul (2 * (B : ℝ) ^ 2))
    rw [← integral_const_mul, ← integral_const_mul, ← hr]
    exact integral_mono_ae hi
      ((heb.1.const_mul (2 * (A : ℝ) ^ 2)).add (hea.1.const_mul (2 * (B : ℝ) ^ 2))) hpoint
  have hs2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg B.coe_nonneg (norm_nonneg u))).mpr hs
  rw [mul_pow] at hs2
  rw [hn, hea.2.2, heb.2.2]
  nlinarith [sq_nonneg (B : ℝ), sq_nonneg (A : ℝ), sq_nonneg ‖u‖, sq_nonneg ‖v‖]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
