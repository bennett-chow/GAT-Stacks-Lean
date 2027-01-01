/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorCoreDensity
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Tensor.Alternating.Bundle.Defs
import Mathlib.MeasureTheory.Function.L2Space

/-! # Actual vector fiber norm on the native L2 completion -/
noncomputable section
open Bundle Filter Manifold MeasureTheory Set
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2.VectorPhysicalNorm
open DifferentialGeometry.TensorMetric DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private def core (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 0) (x : M) : ℝ :=
  Real.sqrt (g.inner x (reconstructVectorField g S x) (reconstructVectorField g S x))

private lemma core_memLp (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 0) :
    MemLp (core g S) 2 (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M) g
  have hc : Continuous (core g S) :=
    (contMDiff_g_inner_of_smooth_sections g (reconstructVectorField g S)
      (reconstructVectorField g S)).continuous.sqrt
  apply hc.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact
    (hasCompactSupport_reconstructVectorField g S)
  intro x hx
  apply subset_closure
  intro hz
  apply hx
  change Real.sqrt (g.inner x (reconstructVectorField g S x)
    (reconstructVectorField g S x)) = 0
  rw [hz]
  exact (congrArg Real.sqrt ((g.inner x (0 : TangentSpace I x)).map_zero)).trans
    Real.sqrt_zero

private def coreL2 (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 0) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) := (core_memLp g S).toLp (core g S)

private lemma coreL2_ae (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 0) :
    coreL2 g S =ᵐ[riemannianVolumeMeasure I M g] core g S := (core_memLp g S).coeFn_toLp

private lemma scalar_norm_sq {A : Type*} [MeasurableSpace A] {μ : Measure A} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma coreL2_norm (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 0) :
    ‖coreL2 g S‖ = ‖(S : TensorL2 1 0 g)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [scalar_norm_sq, norm_sq_reconstructVectorField]
  apply integral_congr_ae
  filter_upwards [coreL2_ae g S] with x hx
  rw [hx]
  exact Real.sq_sqrt (metric_inner_self_nonneg g x _)

omit [T2Space M] [SigmaCompactSpace M] in
private lemma fiber_reverse (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    |Real.sqrt (g.inner x v v) - Real.sqrt (g.inner x w w)| ≤
      Real.sqrt (g.inner x (v - w) (v - w)) := by
  have h1 := sqrt_inner_add_le g x (v - w) w
  have h2 := sqrt_inner_add_le g x (v - w) (-v)
  have hn : ∀ z : TangentSpace I x,
      Real.sqrt (g.inner x (-z) (-z)) = Real.sqrt (g.inner x z z) := by
    intro z
    simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using sqrt_inner_smul g x (-1) z
  rw [sub_add_cancel] at h1
  rw [show v - w + -v = -w by abel, hn, hn] at h2
  exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h1]⟩

omit [SigmaCompactSpace M] in
private lemma core_reverse (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 1 0) (x : M) :
    |core g S x - core g T x| ≤ core g (S - T) x := by
  have he : reconstructVectorField g (S - T) x =
      reconstructVectorField g S x - reconstructVectorField g T x := by
    rw [map_sub]
    rfl
  simpa only [core, he] using fiber_reverse g x
    (reconstructVectorField g S x) (reconstructVectorField g T x)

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
    TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  UniformSpace.Completion.extension (coreL2 g)

private lemma length_lipschitz (g : SmoothRiemannianMetric I M) :
    LipschitzWith 1 (lengthL2 g) := (coreL2_lipschitz g).completion_extension

private lemma length_core (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 1 0) :
    lengthL2 g (S : TensorL2 1 0 g) = coreL2 g S :=
  UniformSpace.Completion.extension_coe (coreL2_lipschitz g).uniformContinuous S

private lemma length_norm (g : SmoothRiemannianMetric I M) (u : TensorL2 1 0 g) :
    ‖lengthL2 g u‖ = ‖u‖ := by
  refine SmoothCcTensor.denseRange_toL2.induction_on u
    (isClosed_eq (length_lipschitz g).continuous.norm continuous_norm) ?_
  intro S
  rw [SmoothCcTensor.toL2_apply, length_core, coreL2_norm]

private lemma nonpos_closed {A : Type*} [MeasurableSpace A] (μ : Measure A) :
    IsClosed {f : Lp ℝ 2 μ | ∀ᵐ x ∂μ, f x ≤ 0} := by
  have he (f : Lp ℝ 2 μ) : Lp.posPart f = 0 ↔ ∀ᵐ x ∂μ, f x ≤ 0 := by
    constructor
    · intro h
      filter_upwards [Lp.coeFn_posPart f, Lp.coeFn_zero ℝ 2 μ] with x hp hz
      rw [h, hz] at hp
      exact le_trans (le_max_left _ _) hp.symm.le
    · intro h
      apply Lp.ext
      filter_upwards [h, Lp.coeFn_posPart f, Lp.coeFn_zero ℝ 2 μ] with x hx hp hz
      rw [hp, hz, max_eq_right hx]
      rfl
  have hs : {f : Lp ℝ 2 μ | ∀ᵐ x ∂μ, f x ≤ 0} = {f | Lp.posPart f = 0} := by
    ext f
    exact (he f).symm
  rw [hs]
  exact isClosed_eq Lp.continuous_posPart continuous_const

private lemma length_nonneg (g : SmoothRiemannianMetric I M) (u : TensorL2 1 0 g) :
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

private lemma length_reverse (g : SmoothRiemannianMetric I M) (u v : TensorL2 1 0 g) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      |lengthL2 g u x - lengthL2 g v x| ≤ lengthL2 g (u - v) x := by
  have hc := (length_lipschitz g).continuous
  have hside (a : ℝ) (ha : a = 1 ∨ a = -1) :
      ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        a * (lengthL2 g u x - lengthL2 g v x) ≤ lengthL2 g (u - v) x := by
    have hclosed : IsClosed {p : TensorL2 1 0 g × TensorL2 1 0 g |
        ∀ᵐ x ∂riemannianVolumeMeasure I M g,
          (a • (lengthL2 g p.1 - lengthL2 g p.2) - lengthL2 g (p.1 - p.2)) x ≤ 0} :=
      (nonpos_closed _).preimage
        ((((hc.comp continuous_fst).sub (hc.comp continuous_snd)).const_smul a).sub
          (hc.comp (continuous_fst.sub continuous_snd)))
    have hh : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        (a • (lengthL2 g u - lengthL2 g v) - lengthL2 g (u - v)) x ≤ 0 := by
      refine SmoothCcTensor.denseRange_toL2.induction_on₂ hclosed ?_ u v
      intro S T
      rw [← map_sub]
      simp only [SmoothCcTensor.toL2_apply, length_core]
      filter_upwards [Lp.coeFn_sub (a • (coreL2 g S - coreL2 g T)) (coreL2 g (S - T)),
        Lp.coeFn_smul a (coreL2 g S - coreL2 g T),
        Lp.coeFn_sub (coreL2 g S) (coreL2 g T), coreL2_ae g S, coreL2_ae g T,
        coreL2_ae g (S - T)] with x hd hs hab hS hT hD
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd hs hab
      rw [hd, hs, hab, hS, hT, hD]
      have hr := abs_le.mp (core_reverse g S T x)
      rcases ha with rfl | rfl <;> nlinarith only [hr.1, hr.2]
    filter_upwards [hh, Lp.coeFn_sub (a • (lengthL2 g u - lengthL2 g v))
      (lengthL2 g (u - v)), Lp.coeFn_smul a (lengthL2 g u - lengthL2 g v),
      Lp.coeFn_sub (lengthL2 g u) (lengthL2 g v)] with x hx hd hs hab
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hd hs hab
    rw [hd, hs, hab] at hx
    linarith only [hx]
  filter_upwards [hside 1 (Or.inl rfl), hside (-1) (Or.inr rfl)] with x hp hn
  exact abs_le.mpr ⟨by linarith only [hn], by simpa only [one_mul] using hp⟩

private lemma length_domination_limit (g : SmoothRiemannianMetric I M)
    (u : ℕ → TensorL2 1 0 g) (v : TensorL2 1 0 g)
    (k : ℕ → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (l : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hu : Tendsto u atTop (𝓝 v)) (hk : Tendsto k atTop (𝓝 l))
    (hd : ∀ᶠ n in atTop, ∀ᵐ x ∂riemannianVolumeMeasure I M g, lengthL2 g (u n) x ≤ k n x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, lengthL2 g v x ≤ l x := by
  have ht := ((length_lipschitz g).continuous.tendsto v |>.comp hu).sub hk
  have hm : ∀ᶠ n in atTop, (lengthL2 g (u n) - k n) ∈
      {f : Lp ℝ 2 (riemannianVolumeMeasure I M g) |
        ∀ᵐ x ∂riemannianVolumeMeasure I M g, f x ≤ 0} := by
    filter_upwards [hd] with n hn
    filter_upwards [hn, Lp.coeFn_sub (lengthL2 g (u n)) (k n)] with x hx hs
    simp only [Pi.sub_apply] at hs
    rw [hs]
    exact sub_nonpos.mpr hx
  have h := (nonpos_closed (riemannianVolumeMeasure I M g)).mem_of_tendsto ht hm
  filter_upwards [h, Lp.coeFn_sub (lengthL2 g v) l] with x hx hs
  simp only [Pi.sub_apply] at hs
  rw [hs] at hx
  exact sub_nonpos.mp hx

/-- Unique physical vector length and closed domination for the original metric. -/
theorem exists_unique_physical_vector_norm (g : SmoothRiemannianMetric I M) :
    ∃! N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g),
      LipschitzWith 1 N ∧
      (∀ S : SmoothCcTensor g 1 0,
        N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
          (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
            (reconstructVectorField g S x)))) ∧
      (∀ u, ‖N u‖ = ‖u‖ ∧
        ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ N u x) ∧
      (∀ u v, ∀ᵐ x ∂riemannianVolumeMeasure I M g,
        |N u x - N v x| ≤ N (u - v) x) ∧
      (∀ (u : ℕ → TensorL2 1 0 g) (v : TensorL2 1 0 g)
          (k : ℕ → Lp ℝ 2 (riemannianVolumeMeasure I M g))
          (l : Lp ℝ 2 (riemannianVolumeMeasure I M g)),
        Tendsto u atTop (𝓝 v) → Tendsto k atTop (𝓝 l) →
        (∀ᶠ n in atTop,
          ∀ᵐ x ∂riemannianVolumeMeasure I M g, N (u n) x ≤ k n x) →
        ∀ᵐ x ∂riemannianVolumeMeasure I M g, N v x ≤ l x)
    := by
  refine ⟨lengthL2 g, ⟨length_lipschitz g, ?_, ?_, length_reverse g,
    length_domination_limit g⟩, ?_⟩
  · intro S
    rw [length_core]
    exact coreL2_ae g S
  · intro u
    exact ⟨length_norm g u, length_nonneg g u⟩
  · intro N hN
    apply SmoothCcTensor.denseRange_toL2.equalizer hN.1.continuous (length_lipschitz g).continuous
    funext S
    apply Lp.ext
    dsimp only [Function.comp_apply]
    apply (hN.2.1 S).trans
    rw [SmoothCcTensor.toL2_apply, length_core]
    exact (coreL2_ae g S).symm

end DifferentialGeometry.Integral.L2.VectorPhysicalNorm
end
