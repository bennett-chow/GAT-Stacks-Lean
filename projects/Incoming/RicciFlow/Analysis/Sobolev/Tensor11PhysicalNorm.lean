/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorPhysicalNormMultiplier
import RicciFlow.Analysis.Sobolev.VectorCovariantLeibniz
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm

/-! # Physical covariant-gradient tensor norm and spatial weighted energy -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2.TensorPhysicalNorm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def core (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 1) (x : M) : ℝ :=
  Real.sqrt (tensorInnerPointwise g 1 1 x (S.toFun x) (S.toFun x))

private lemma core_memLp (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 1) :
    MemLp (core g S) 2 (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  exact (SmoothCcTensor.continuous_inner_self S).sqrt.memLp_of_hasCompactSupport
    ((SmoothCcTensor.hasCompactSupport_inner_self S).comp_left Real.sqrt_zero)

private def coreL2 (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 1) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) := (core_memLp g S).toLp (core g S)

private lemma coreL2_ae (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 1) :
    coreL2 g S =ᵐ[riemannianVolumeMeasure I M g] core g S := (core_memLp g S).coeFn_toLp

open private scalar_norm_sq from RicciFlow.Analysis.Sobolev.VectorPhysicalNorm in
private lemma coreL2_norm (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 1) :
    ‖coreL2 g S‖ = ‖(S : TensorL2 1 1 g)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [scalar_norm_sq, ← real_inner_self_eq_norm_sq, UniformSpace.Completion.inner_coe,
    SmoothCcTensor.inner_def]
  apply integral_congr_ae
  filter_upwards [coreL2_ae g S] with x hx
  rw [hx]
  exact Real.sq_sqrt (tensorInnerPointwise_nonneg g 1 1 x _)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma core_reverse (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 1 1) (x : M) :
    |core g S x - core g T x| ≤ core g (S - T) x := by
  simpa only [core, tensorPointwiseSeminorm_apply, tensorPointwiseNorm,
    SmoothCcTensor.toFun_sub, Pi.sub_apply] using
    abs_sub_map_le_sub (tensorPointwiseSeminorm g 1 1 x) (S.toFun x) (T.toFun x)

open private scalar_norm_sq from RicciFlow.Analysis.Sobolev.VectorPhysicalNorm in
private lemma coreL2_lipschitz (g : SmoothRiemannianMetric I M) : LipschitzWith 1 (coreL2 g) := by
  apply LipschitzWith.of_dist_le_mul
  intro S T
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← SmoothCcTensor.norm_toL2, SmoothCcTensor.toL2_apply, ← coreL2_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [scalar_norm_sq, scalar_norm_sq]
  have hi (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) := L2.integrable_inner (𝕜 := ℝ) f f
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] at hi
  apply integral_mono_ae (hi _) (hi _)
  filter_upwards [Lp.coeFn_sub (coreL2 g S) (coreL2 g T), coreL2_ae g S,
    coreL2_ae g T, coreL2_ae g (S - T)] with x hsub hS hT hD
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hS, hT, hD]
  simpa only [sq_abs, core] using (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mpr
    (core_reverse g S T x)

private def lengthL2 (g : SmoothRiemannianMetric I M) :
    TensorL2 1 1 g → Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  UniformSpace.Completion.extension (coreL2 g)

private lemma length_lipschitz (g : SmoothRiemannianMetric I M) :
    LipschitzWith 1 (lengthL2 g) := (coreL2_lipschitz g).completion_extension

private lemma length_core (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 1) :
    lengthL2 g (S : TensorL2 1 1 g) = coreL2 g S :=
  UniformSpace.Completion.extension_coe (coreL2_lipschitz g).uniformContinuous S

private lemma length_norm (g : SmoothRiemannianMetric I M) (u : TensorL2 1 1 g) :
    ‖lengthL2 g u‖ = ‖u‖ := by
  refine SmoothCcTensor.denseRange_toL2.induction_on u
    (isClosed_eq (length_lipschitz g).continuous.norm continuous_norm) ?_
  intro S
  rw [SmoothCcTensor.toL2_apply, length_core, coreL2_norm]

private lemma length_nonneg (g : SmoothRiemannianMetric I M) (u : TensorL2 1 1 g) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ lengthL2 g u x := by
  have hfix : Lp.posPart (lengthL2 g u) = lengthL2 g u := by
    refine SmoothCcTensor.denseRange_toL2.induction_on u
      (isClosed_eq (Lp.continuous_posPart.comp (length_lipschitz g).continuous)
        (length_lipschitz g).continuous) ?_
    intro S
    rw [SmoothCcTensor.toL2_apply, length_core]
    apply Lp.ext
    filter_upwards [Lp.coeFn_posPart (coreL2 g S), coreL2_ae g S] with x hp hx
    rw [hp, hx]
    exact max_eq_left (Real.sqrt_nonneg _)
  filter_upwards [Lp.coeFn_posPart (lengthL2 g u)] with x hx
  rw [hfix] at hx
  exact hx ▸ le_max_right _ _

open private scalarLpMultiplier scalarLpMultiplier_coeFn from
  RicciFlow.Analysis.Sobolev.VectorPhysicalNormMultiplier in
private lemma length_mul (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) (u : TensorL2 1 1 g) :
    lengthL2 g (tensor11L2Mul g φ hφ A hA ha u) =ᵐ[riemannianVolumeMeasure I M g]
      fun x => |φ x| * lengthL2 g u x := by
  have hm : MemLp (fun x => |φ x|) ⊤ (riemannianVolumeMeasure I M g) :=
    memLp_top_of_bound hφ.continuous.abs.aestronglyMeasurable A
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_abs] using ha x)
  let L := scalarLpMultiplier hm
  have he : lengthL2 g (tensor11L2Mul g φ hφ A hA ha u) = L (lengthL2 g u) := by
    refine SmoothCcTensor.denseRange_toL2.induction_on u
      (isClosed_eq ((length_lipschitz g).continuous.comp
        (tensor11L2Mul g φ hφ A hA ha).continuous)
        (L.continuous.comp (length_lipschitz g).continuous)) ?_
    intro S
    rw [SmoothCcTensor.toL2_apply, tensor11L2Mul_core, length_core, length_core]
    apply Lp.ext
    filter_upwards [coreL2_ae g (scalarSmul g 1 1 ⟨φ, hφ⟩ S),
      scalarLpMultiplier_coeFn hm (coreL2 g S), coreL2_ae g S] with x hx hl hn
    rw [hx, hl, hn]
    have hs : (scalarSmul g 1 1 ⟨φ, hφ⟩ S).toFun x = φ x • S.toFun x :=
      scalarSmul_toFun_apply g 1 1 ⟨φ, hφ⟩ S x
    simpa only [core, hs, tensorPointwiseNorm] using
      tensorPointwiseNorm_smul g 1 1 x (φ x) (S.toFun x)
  rw [he]
  exact scalarLpMultiplier_coeFn hm (lengthL2 g u)

open private scalarLpMultiplier scalarLpMultiplier_coeFn from
  RicciFlow.Analysis.Sobolev.VectorPhysicalNormMultiplier in
private lemma weighted_integral (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) (u : TensorL2 1 1 g) :
    Integrable (fun x => φ x * (lengthL2 g u x) ^ 2) (riemannianVolumeMeasure I M g) ∧
      ⟪tensor11L2Mul g φ hφ A hA ha u, u⟫_ℝ =
        ∫ x, φ x * (lengthL2 g u x) ^ 2 ∂riemannianVolumeMeasure I M g := by
  have hm : MemLp φ ⊤ (riemannianVolumeMeasure I M g) :=
    memLp_top_of_bound hφ.continuous.aestronglyMeasurable A
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using ha x)
  let L := scalarLpMultiplier hm
  have he : ⟪tensor11L2Mul g φ hφ A hA ha u, u⟫_ℝ =
      ⟪L (lengthL2 g u), lengthL2 g u⟫_ℝ := by
    refine SmoothCcTensor.denseRange_toL2.induction_on u
      (isClosed_eq (by fun_prop)
        ((L.continuous.comp (length_lipschitz g).continuous).inner
          (length_lipschitz g).continuous)) ?_
    intro S
    rw [SmoothCcTensor.toL2_apply, tensor11L2Mul_core, UniformSpace.Completion.inner_coe,
      SmoothCcTensor.inner_def, length_core, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [scalarLpMultiplier_coeFn hm (coreL2 g S), coreL2_ae g S] with x hl hn
    change tensorInnerPointwise g 1 1 x ((scalarSmul g 1 1 ⟨φ, hφ⟩ S).toFun x)
      (S.toFun x) = ⟪L (coreL2 g S) x, coreL2 g S x⟫_ℝ
    have hs : (scalarSmul g 1 1 ⟨φ, hφ⟩ S).toFun x = φ x • S.toFun x :=
      scalarSmul_toFun_apply g 1 1 ⟨φ, hφ⟩ S x
    rw [hs, tensorInnerPointwise_smul_left, Real.inner_apply, hl, hn]
    dsimp only [core]
    rw [mul_assoc, ← pow_two, Real.sq_sqrt (tensorInnerPointwise_nonneg g 1 1 x _)]
  have hae : (fun x => ⟪L (lengthL2 g u) x, lengthL2 g u x⟫_ℝ)
      =ᵐ[riemannianVolumeMeasure I M g] fun x => φ x * (lengthL2 g u x) ^ 2 := by
    filter_upwards [scalarLpMultiplier_coeFn hm (lengthL2 g u)] with x hx
    rw [Real.inner_apply, hx, mul_assoc, ← pow_two]
  exact ⟨(L2.integrable_inner (𝕜 := ℝ) _ _).congr hae,
    he.trans ((L2.inner_def _ _).trans (integral_congr_ae hae))⟩

/-- The native tensor norm has its original-volume weighted spatial integral. -/
theorem exists_unique_physical_tensor11_norm (g : SmoothRiemannianMetric I M) :
    ∃! N : TensorL2 1 1 g → Lp ℝ 2 (riemannianVolumeMeasure I M g),
      LipschitzWith 1 N ∧
      (∀ S : SmoothCcTensor g 1 1,
        N (S : TensorL2 1 1 g) =ᵐ[riemannianVolumeMeasure I M g]
          fun x => Real.sqrt (tensorInnerPointwise g 1 1 x (S.toFun x) (S.toFun x))) ∧
      (∀ u, ‖N u‖ = ‖u‖ ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ N u x) ∧
      (∀ (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
          (A : ℝ) (hA : 0 ≤ A) (ha : ∀ x, |φ x| ≤ A) (u : TensorL2 1 1 g),
        (N (tensor11L2Mul g φ hφ A hA ha u) =ᵐ[riemannianVolumeMeasure I M g]
          fun x => |φ x| * N u x) ∧
        Integrable (fun x => φ x * (N u x) ^ 2) (riemannianVolumeMeasure I M g) ∧
        ⟪tensor11L2Mul g φ hφ A hA ha u, u⟫_ℝ =
          ∫ x, φ x * (N u x) ^ 2 ∂riemannianVolumeMeasure I M g)
    := by
  refine ⟨lengthL2 g, ⟨length_lipschitz g, ?_, ?_, ?_⟩, ?_⟩
  · intro S
    rw [length_core]
    exact coreL2_ae g S
  · intro u
    exact ⟨length_norm g u, length_nonneg g u⟩
  · intro φ hφ A hA ha u
    exact ⟨length_mul g φ hφ A hA ha u, weighted_integral g φ hφ A hA ha u⟩
  · intro N hN
    apply SmoothCcTensor.denseRange_toL2.equalizer hN.1.continuous (length_lipschitz g).continuous
    funext S
    apply Lp.ext
    dsimp only [Function.comp_apply]
    apply (hN.2.1 S).trans
    rw [SmoothCcTensor.toL2_apply, length_core]
    exact (coreL2_ae g S).symm

end DifferentialGeometry.Integral.L2.TensorPhysicalNorm
end
