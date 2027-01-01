/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1Multiplier
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian
import RicciFlow.Analysis.Sobolev.ScalarGlobalWeakGradient

/-!
# Multiplication in the native scalar weak-Laplacian graph

The existing native H¹ multiplier has the physical `+div grad` product rule.
Bounded coefficients control the actual scalar L² terms; compact testing uses
native weak-gradient integration by parts, without any ambient volume bound.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The literal physical product-rule RHS for the native plus div-grad Laplacian. -/
def scalarWeakLaplacianProductRHS (g : SmoothRiemannianMetric I M) (φ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (a : TensorH1Compl g 0 0)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : M → ℝ := fun x =>
  φ x * f x + 2 * g.inner x (gradFun g φ x) (scalarGlobalGradient g a x) +
    scalarH1ToL2 g a x * ΔG g ⟨φ, hφ⟩ x

omit [I.Boundaryless] in
private lemma bounded_mul_memLp (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (ha : ∀ x, |φ x| ≤ A)
    {v : M → ℝ} (hv : MemLp v 2 (riemannianVolumeMeasure I M g)) :
    MemLp (fun x => φ x * v x) 2 (riemannianVolumeMeasure I M g) :=
  (memLp_top_of_bound hφ.continuous.aestronglyMeasurable A
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (ha x))).fun_mul hv

private lemma gradient_pair_memLp (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    MemLp (fun x => g.inner x (gradFun g φ x) (scalarGlobalGradient g a x))
      2 (riemannianVolumeMeasure I M g) := by
  have hm : AEStronglyMeasurable
      (fun x => g.inner x (gradFun g φ x) (scalarGlobalGradient g a x))
      (riemannianVolumeMeasure I M g) := by
    have h := scalarGlobalGradient_pairing_aestronglyMeasurable g a (gradG g ⟨φ, hφ⟩)
    apply h.congr
    filter_upwards with x
    exact g.symm x _ _
  apply ((scalarGlobalGradient_energy g a).2.1.const_mul B).mono' hm
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (g.abs_metric_inner_le_sqrt_metric_quadratic x _ _).trans
    (mul_le_mul_of_nonneg_right (hb x) (Real.sqrt_nonneg _))

/-- Each physical product term, and their literal sum, belongs to actual scalar L².
No source graph equation or derivative bound on the native H¹ input is needed. -/
theorem scalarWeakLaplacianProduct_memLp (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B C : ℝ)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hc : ∀ x, |ΔG g ⟨φ, hφ⟩ x| ≤ C)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    MemLp (fun x => φ x * f x) 2 (riemannianVolumeMeasure I M g) ∧
    MemLp (fun x => g.inner x (gradFun g φ x) (scalarGlobalGradient g a x))
      2 (riemannianVolumeMeasure I M g) ∧
    MemLp (fun x => scalarH1ToL2 g a x * ΔG g ⟨φ, hφ⟩ x)
      2 (riemannianVolumeMeasure I M g) ∧
    MemLp (scalarWeakLaplacianProductRHS g φ hφ a f) 2
      (riemannianVolumeMeasure I M g) := by
  have h1 := bounded_mul_memLp g φ hφ A ha (Lp.memLp f)
  have h2 := gradient_pair_memLp g φ hφ B hb a
  have h3 : MemLp (fun x => scalarH1ToL2 g a x * ΔG g ⟨φ, hφ⟩ x)
      2 (riemannianVolumeMeasure I M g) := by
    simpa only [mul_comm] using
      bounded_mul_memLp g (ΔG g ⟨φ, hφ⟩) (Δ_g_contMDiff g ⟨φ, hφ⟩) C hc
        (Lp.memLp (scalarH1ToL2 g a))
  exact ⟨h1, h2, h3, (h1.add (h2.const_mul 2)).add h3⟩


/-- The existing native H¹ multiplier has the physical weak-Laplacian product
rule, with coefficient two and the original plus div-grad sign. -/
theorem hasScalarWeakLaplacian_mul (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hc : ∀ x, |ΔG g ⟨φ, hφ⟩ x| ≤ C)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : HasScalarWeakLaplacian g a f) :
    ∃ hF : MemLp (scalarWeakLaplacianProductRHS g φ hφ a f) 2
      (riemannianVolumeMeasure I M g),
      HasScalarWeakLaplacian g (scalarH1Mul g φ hφ A B hA hB ha hb a)
        (hF.toLp (scalarWeakLaplacianProductRHS g φ hφ a f)) := by
  let μ := riemannianVolumeMeasure I M g
  let T := scalarH1Mul g φ hφ A B hA hB ha hb
  let F := scalarWeakLaplacianProductRHS g φ hφ a f
  have hterms := scalarWeakLaplacianProduct_memLp g φ hφ A B C ha hb hc a f
  have hF : MemLp F 2 μ := hterms.2.2.2
  refine ⟨hF, ?_⟩
  intro ψ hψ hψc
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hψLp : MemLp ψ 2 μ := hψ.continuous.memLp_of_hasCompactSupport hψc
  let p : M → ℝ := fun x => φ x * g.inner x (scalarGlobalGradient g a x) (gradFun g ψ x)
  let q : M → ℝ := fun x => g.inner x (gradFun g φ x) (scalarGlobalGradient g a x) * ψ x
  let r : M → ℝ := fun x => scalarH1ToL2 g a x * g.inner x (gradFun g φ x) (gradFun g ψ x)
  let s : M → ℝ := fun x => (scalarH1ToL2 g a x * ΔG g ⟨φ, hφ⟩ x) * ψ x
  let t : M → ℝ := fun x => (φ x * f x) * ψ x
  have hq : Integrable q μ := hterms.2.1.integrable_mul hψLp
  have hs : Integrable s μ := hterms.2.2.1.integrable_mul hψLp
  have ht : Integrable t μ := hterms.1.integrable_mul hψLp
  have htestgrad (x : M) : gradFun g (fun y => φ y * ψ y) x =
      φ x • gradFun g ψ x + ψ x • gradFun g φ x :=
    gradientFun_mul g (hφ.mdifferentiable (by simp) x) (hψ.mdifferentiable (by simp) x)
  have hpair : (fun x => g.inner x (scalarGlobalGradient g a x)
      (gradFun g (fun y => φ y * ψ y) x)) =ᵐ[μ] (fun x => p x + q x) := by
    filter_upwards with x
    rw [htestgrad]
    dsimp only [p, q]
    simp only [map_add, map_smul, smul_eq_mul]
    rw [g.symm x (scalarGlobalGradient g a x) (gradFun g φ x)]
    ring
  have hpq : Integrable (fun x => p x + q x) μ :=
    (scalarWeakLaplacian_compact_test_integrable g a f (fun x => φ x * ψ x)
      (hφ.mul hψ) hψc.mul_left).1.congr hpair
  have hp : Integrable p μ := by
    apply (hpq.sub hq).congr
    filter_upwards with x
    exact add_sub_cancel_right (p x) (q x)
  let X := smoothSmul (I := I) ψ hψ (gradG g ⟨φ, hφ⟩)
  have hX : HasCompactSupport (fun x => (X x : E)) := hψc.smul_right
  have hweak := scalarGlobalGradient_compact_test g a X hX
  have hdiv (x : M) : divergenceG g X x =
      ψ x * ΔG g ⟨φ, hφ⟩ x + g.inner x (gradFun g φ x) (gradFun g ψ x) := by
    rw [divergence_g_smoothSmul]
    have haction : tangentSectionAction (gradG g ⟨φ, hφ⟩) ψ x =
        g.inner x (gradFun g φ x) (gradFun g ψ x) :=
      tangentSectionAction_eq_inner_grad_g g ⟨ψ, hψ⟩ (gradG g ⟨φ, hφ⟩) x
    rw [haction]
    rfl
  have hsr : (fun x => scalarH1ToL2 g a x * divergenceG g X x) =ᵐ[μ]
      (fun x => s x + r x) := by
    filter_upwards with x
    rw [hdiv]
    dsimp only [s, r]
    ring
  have hr : Integrable r μ := by
    apply ((hweak.2.1.congr hsr).sub hs).congr
    filter_upwards with x
    exact add_sub_cancel_left (s x) (r x)
  have hqweak : (fun x => g.inner x (scalarGlobalGradient g a x) (X x)) =ᵐ[μ] q := by
    filter_upwards with x
    change g.inner x (scalarGlobalGradient g a x) (ψ x • gradFun g φ x) = q x
    simp only [map_smul, smul_eq_mul]
    rw [g.symm x (scalarGlobalGradient g a x) (gradFun g φ x)]
    exact mul_comm _ _
  have hIBP : (∫ x, q x ∂μ) = -((∫ x, s x ∂μ) + ∫ x, r x ∂μ) := by
    have he := hweak.2.2
    rw [integral_congr_ae hqweak, integral_congr_ae hsr, integral_add hs hr] at he
    exact he
  have hsource : (∫ x, p x ∂μ) + (∫ x, q x ∂μ) = -(∫ x, t x ∂μ) := by
    have he := hf (fun x => φ x * ψ x) (hφ.mul hψ) hψc.mul_left
    have hprod : (fun x => f x * (φ x * ψ x)) =ᵐ[μ] t := by
      filter_upwards with x
      dsimp only [t]
      ring
    rw [integral_congr_ae hpair, integral_add hp hq, integral_congr_ae hprod] at he
    exact he
  have htarget : (fun x => g.inner x (scalarGlobalGradient g (T a) x) (gradFun g ψ x))
      =ᵐ[μ] (fun x => p x + r x) := by
    filter_upwards [scalarH1Mul_gradient g φ hφ A B hA hB ha hb a] with x hx
    rw [hx]
    simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
    rfl
  have hRHS : (fun x => hF.toLp F x * ψ x) =ᵐ[μ]
      (fun x => t x + 2 * q x + s x) := by
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
    dsimp only [F, scalarWeakLaplacianProductRHS, t, q, s]
    ring
  have hsplit : (∫ x, t x + 2 * q x + s x ∂μ) =
      (∫ x, t x ∂μ) + 2 * (∫ x, q x ∂μ) + (∫ x, s x ∂μ) := by
    calc
      _ = (∫ x, t x + 2 * q x ∂μ) + (∫ x, s x ∂μ) :=
        integral_add (ht.add (hq.const_mul 2)) hs
      _ = _ := by rw [integral_add ht (hq.const_mul 2), integral_const_mul]
  rw [integral_congr_ae htarget, integral_add hp hr, integral_congr_ae hRHS, hsplit]
  linarith

omit [I.Boundaryless] in
private def boundedLpMul (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (ha : ∀ x, |φ x| ≤ A) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) := by
  let F := fun u : Lp ℝ 2 (riemannianVolumeMeasure I M g) =>
    (bounded_mul_memLp g φ hφ A ha (Lp.memLp u)).toLp (fun x => φ x * u x)
  let T : Lp ℝ 2 (riemannianVolumeMeasure I M g) →ₗ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    { toFun := F
      map_add' := by
        intro u v
        apply Lp.ext
        filter_upwards [(bounded_mul_memLp g φ hφ A ha (Lp.memLp (u + v))).coeFn_toLp,
          (bounded_mul_memLp g φ hφ A ha (Lp.memLp u)).coeFn_toLp,
          (bounded_mul_memLp g φ hφ A ha (Lp.memLp v)).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add (F u) (F v)] with x hx hu hv huv hF
        rw [hF]
        dsimp only [Pi.add_apply, F]
        rw [hx, hu, hv, huv]
        simp only [Pi.add_apply]
        exact mul_add _ _ _
      map_smul' := by
        intro c u
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(bounded_mul_memLp g φ hφ A ha (Lp.memLp (c • u))).coeFn_toLp,
          (bounded_mul_memLp g φ hφ A ha (Lp.memLp u)).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c (F u)] with x hx hu hcu hF
        rw [hF]
        dsimp only [Pi.smul_apply, F]
        rw [hx, hu, hcu]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring }
  exact T.mkContinuous A (fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(bounded_mul_memLp g φ hφ A ha (Lp.memLp u)).coeFn_toLp] with x hx
    change ‖F u x‖ ≤ A * ‖u x‖
    rw [hx, norm_mul, Real.norm_eq_abs (φ x)]
    exact mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _))


omit [I.Boundaryless] in
private lemma boundedLpMul_coe (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A : ℝ) (ha : ∀ x, |φ x| ≤ A)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    (fun x => boundedLpMul g φ hφ A ha f x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => φ x * f x) :=
  (bounded_mul_memLp g φ hφ A ha (Lp.memLp f)).coeFn_toLp

private lemma gradient_pair_norm_le (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    ‖(gradient_pair_memLp g φ hφ B hb a).toLp
      (fun x => g.inner x (gradFun g φ x) (scalarGlobalGradient g a x))‖ ≤ B * ‖a‖ := by
  let len : M → ℝ := fun x => Real.sqrt
    (g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x))
  have hl : MemLp len 2 (riemannianVolumeMeasure I M g) := (scalarGlobalGradient_energy g a).2.1
  have hn : ‖hl.toLp len‖ ^ 2 = ∫ x,
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
      ∂riemannianVolumeMeasure I M g := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with x hx
    rw [hx, Real.inner_apply, ← pow_two]
    exact Real.sq_sqrt (metric_inner_self_nonneg g x _)
  have hlen : ‖hl.toLp len‖ ≤ ‖a‖ := by
    have he := (scalarGlobalGradient_energy g a).2.2
    nlinarith [norm_nonneg a, norm_nonneg (hl.toLp len), sq_nonneg ‖scalarH1ToL2 g a‖]
  have hp : ‖(gradient_pair_memLp g φ hφ B hb a).toLp
      (fun x => g.inner x (gradFun g φ x) (scalarGlobalGradient g a x))‖ ≤ B * ‖hl.toLp len‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(gradient_pair_memLp g φ hφ B hb a).coeFn_toLp, hl.coeFn_toLp]
      with x hx hy
    rw [hx, hy, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (g.abs_metric_inner_le_sqrt_metric_quadratic x _ _).trans
      (mul_le_mul_of_nonneg_right (hb x) (Real.sqrt_nonneg _))
  exact hp.trans (mul_le_mul_of_nonneg_left hlen hB)

private def gradientPairL2 (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) :
    TensorH1Compl g 0 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) := by
  let P := fun a : TensorH1Compl g 0 0 => (gradient_pair_memLp g φ hφ B hb a).toLp
    (fun x => g.inner x (gradFun g φ x) (scalarGlobalGradient g a x))
  let T : TensorH1Compl g 0 0 →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
    { toFun := P
      map_add' := by
        intro a b
        apply Lp.ext
        filter_upwards [(gradient_pair_memLp g φ hφ B hb (a + b)).coeFn_toLp,
          (gradient_pair_memLp g φ hφ B hb a).coeFn_toLp,
          (gradient_pair_memLp g φ hφ B hb b).coeFn_toLp,
          Lp.coeFn_add (P a) (P b), scalarGlobalGradient_add g a b]
          with x hab ha hb' hsum hG
        rw [hsum]
        dsimp only [P, Pi.add_apply]
        rw [hab, ha, hb', hG]
        exact map_add _ _ _
      map_smul' := by
        intro c a
        simp only [RingHom.id_apply]
        apply Lp.ext
        filter_upwards [(gradient_pair_memLp g φ hφ B hb (c • a)).coeFn_toLp,
          (gradient_pair_memLp g φ hφ B hb a).coeFn_toLp,
          Lp.coeFn_smul c (P a), scalarGlobalGradient_smul g c a]
          with x hca ha hsmul hG
        rw [hsmul]
        dsimp only [P, Pi.smul_apply]
        rw [hca, ha, hG]
        exact map_smul _ _ _ }
  exact T.mkContinuous B (gradient_pair_norm_le g φ hφ B hB hb)

private lemma gradientPairL2_coe (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (a : TensorH1Compl g 0 0) :
    (fun x => gradientPairL2 g φ hφ B hB hb a x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => g.inner x (gradFun g φ x) (scalarGlobalGradient g a x)) :=
  (gradient_pair_memLp g φ hφ B hb a).coeFn_toLp

private lemma productRHS_toLp (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B C : ℝ) (hB : 0 ≤ B)
    (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hc : ∀ x, |ΔG g ⟨φ, hφ⟩ x| ≤ C)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hF : MemLp (scalarWeakLaplacianProductRHS g φ hφ a f) 2
      (riemannianVolumeMeasure I M g)) :
    hF.toLp (scalarWeakLaplacianProductRHS g φ hφ a f) =
      boundedLpMul g φ hφ A ha f + (2 : ℝ) • gradientPairL2 g φ hφ B hB hb a +
        boundedLpMul g (ΔG g ⟨φ, hφ⟩) (Δ_g_contMDiff g ⟨φ, hφ⟩) C hc (scalarH1ToL2 g a) := by
  let U := boundedLpMul g φ hφ A ha f
  let V := gradientPairL2 g φ hφ B hB hb a
  let W := boundedLpMul g (ΔG g ⟨φ, hφ⟩) (Δ_g_contMDiff g ⟨φ, hφ⟩) C hc (scalarH1ToL2 g a)
  apply Lp.ext
  filter_upwards [hF.coeFn_toLp, boundedLpMul_coe g φ hφ A ha f,
    gradientPairL2_coe g φ hφ B hB hb a,
    boundedLpMul_coe g (ΔG g ⟨φ, hφ⟩) (Δ_g_contMDiff g ⟨φ, hφ⟩) C hc (scalarH1ToL2 g a),
    Lp.coeFn_add (U + (2 : ℝ) • V) W, Lp.coeFn_add U ((2 : ℝ) • V), Lp.coeFn_smul (2 : ℝ) V]
    with x hF' hU hV hW hsum hUV htwo
  change hF.toLp (scalarWeakLaplacianProductRHS g φ hφ a f) x = (U + (2 : ℝ) • V + W) x
  simp only [Pi.add_apply, Pi.smul_apply] at hsum hUV htwo
  rw [hF', hsum, hUV, htwo]
  change scalarWeakLaplacianProductRHS g φ hφ a f x = U x + 2 * V x + W x
  rw [show U x = φ x * f x from hU,
    show V x = g.inner x (gradFun g φ x) (scalarGlobalGradient g a x) from hV,
    show W x = ΔG g ⟨φ, hφ⟩ x * scalarH1ToL2 g a x from hW]
  dsimp only [scalarWeakLaplacianProductRHS]
  ring


/-- The product graph has the same unique scalar RHS for every proof of its L²
membership; the membership was constructed by `scalarWeakLaplacianProduct_memLp`. -/
theorem hasScalarWeakLaplacian_mul_iff (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hc : ∀ x, |ΔG g ⟨φ, hφ⟩ x| ≤ C)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : HasScalarWeakLaplacian g a f)
    (hF : MemLp (scalarWeakLaplacianProductRHS g φ hφ a f) 2
      (riemannianVolumeMeasure I M g)) (k : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    HasScalarWeakLaplacian g (scalarH1Mul g φ hφ A B hA hB ha hb a) k ↔
      k = hF.toLp (scalarWeakLaplacianProductRHS g φ hφ a f) := by
  obtain ⟨_, hprod⟩ := hasScalarWeakLaplacian_mul g φ hφ A B C hA hB ha hb hc a f hf
  have hprod' : HasScalarWeakLaplacian g (scalarH1Mul g φ hφ A B hA hB ha hb a)
      (hF.toLp (scalarWeakLaplacianProductRHS g φ hφ a f)) := hprod
  constructor
  · intro hk
    exact hasScalarWeakLaplacian_unique g _ _ _ hk hprod'
  · intro hk
    rwa [hk]

/-- Actual compact-test integrability and Green identity for the literal product RHS. -/
theorem scalarWeakLaplacian_mul_compact_test (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hc : ∀ x, |ΔG g ⟨φ, hφ⟩ x| ≤ C)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : HasScalarWeakLaplacian g a f)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x => g.inner x
      (scalarGlobalGradient g (scalarH1Mul g φ hφ A B hA hB ha hb a) x) (gradFun g ψ x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => scalarWeakLaplacianProductRHS g φ hφ a f x * ψ x)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (scalarGlobalGradient g (scalarH1Mul g φ hφ A B hA hB ha hb a) x)
      (gradFun g ψ x) ∂riemannianVolumeMeasure I M g) =
      -(∫ x, scalarWeakLaplacianProductRHS g φ hφ a f x * ψ x
        ∂riemannianVolumeMeasure I M g) := by
  obtain ⟨hF, hprod⟩ := hasScalarWeakLaplacian_mul g φ hφ A B C hA hB ha hb hc a f hf
  have hi := scalarWeakLaplacian_compact_test_integrable g
    (scalarH1Mul g φ hφ A B hA hB ha hb a) (hF.toLp _) ψ hψ hψc
  have he : (fun x => hF.toLp _ x * ψ x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarWeakLaplacianProductRHS g φ hφ a f x * ψ x) := by
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
  refine ⟨hi.1, hi.2.congr he, ?_⟩
  rw [← integral_congr_ae he]
  exact hprod ψ hψ hψc

/-- One fixed bounded smooth multiplier preserves strong convergence of native
weak-Laplacian graph pairs, including actual L² convergence of the product RHS. -/
theorem hasScalarWeakLaplacian_mul_tendsto (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : ∀ x, |φ x| ≤ A)
    (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
    (hc : ∀ x, |ΔG g ⟨φ, hφ⟩ x| ≤ C)
    (aSeq : ℕ → TensorH1Compl g 0 0)
    (fSeq : ℕ → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hgraph : ∀ n, HasScalarWeakLaplacian g (aSeq n) (fSeq n))
    (halim : Tendsto aSeq atTop (𝓝 a)) (hflim : Tendsto fSeq atTop (𝓝 f)) :
    ∃ (hF : MemLp (scalarWeakLaplacianProductRHS g φ hφ a f) 2
        (riemannianVolumeMeasure I M g))
      (hFn : ∀ n, MemLp (scalarWeakLaplacianProductRHS g φ hφ (aSeq n) (fSeq n)) 2
        (riemannianVolumeMeasure I M g)),
      Tendsto (fun n => scalarH1Mul g φ hφ A B hA hB ha hb (aSeq n)) atTop
        (𝓝 (scalarH1Mul g φ hφ A B hA hB ha hb a)) ∧
      Tendsto (fun n => (hFn n).toLp (scalarWeakLaplacianProductRHS g φ hφ (aSeq n) (fSeq n)))
        atTop (𝓝 (hF.toLp (scalarWeakLaplacianProductRHS g φ hφ a f))) ∧
      HasScalarWeakLaplacian g (scalarH1Mul g φ hφ A B hA hB ha hb a)
        (hF.toLp (scalarWeakLaplacianProductRHS g φ hφ a f)) ∧
      ∀ n, HasScalarWeakLaplacian g (scalarH1Mul g φ hφ A B hA hB ha hb (aSeq n))
        ((hFn n).toLp (scalarWeakLaplacianProductRHS g φ hφ (aSeq n) (fSeq n))) := by
  have hF := (scalarWeakLaplacianProduct_memLp g φ hφ A B C ha hb hc a f).2.2.2
  have hFn (n : ℕ) :=
    (scalarWeakLaplacianProduct_memLp g φ hφ A B C ha hb hc (aSeq n) (fSeq n)).2.2.2
  refine ⟨hF, hFn,
    (scalarH1Mul g φ hφ A B hA hB ha hb).continuous.tendsto a |>.comp halim, ?_, ?_, ?_⟩
  · simp_rw [productRHS_toLp g φ hφ A B C hB ha hb hc]
    exact (((boundedLpMul g φ hφ A ha).continuous.tendsto f |>.comp hflim).add
      ((tendsto_const_nhds (x := (2 : ℝ))).smul
        ((gradientPairL2 g φ hφ B hB hb).continuous.tendsto a |>.comp halim))).add
      ((boundedLpMul g (ΔG g ⟨φ, hφ⟩) (Δ_g_contMDiff g ⟨φ, hφ⟩) C hc).continuous.tendsto
        (scalarH1ToL2 g a) |>.comp ((scalarH1ToL2 g).continuous.tendsto a |>.comp halim))
  · exact (hasScalarWeakLaplacian_mul g φ hφ A B C hA hB ha hb hc a f
      (hasScalarWeakLaplacian_tendsto g aSeq fSeq a f hgraph halim hflim)).choose_spec
  · intro n
    exact (hasScalarWeakLaplacian_mul g φ hφ A B C hA hB ha hb hc
      (aSeq n) (fSeq n) (hgraph n)).choose_spec

omit [SigmaCompactSpace M] in
/-- A compact smooth multiplier produces all three global physical bounds,
including the actual native Laplacian bound. -/
theorem exists_scalarWeakLaplacianMultiplier_bounds (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ (∀ x, |φ x| ≤ A) ∧
      (∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B) ∧
      (∀ x, |ΔG g ⟨φ, hφ⟩ x| ≤ C) := by
  obtain ⟨A, B, hA, hB, ha, hb⟩ := exists_scalarH1Mul_bounds_of_compactSupport g φ hφ hφc
  have hΔc : HasCompactSupport (ΔG g ⟨φ, hφ⟩) :=
    hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g ⟨φ, hφ⟩ hφc)
  obtain ⟨C, hC⟩ := hΔc.exists_bound_of_continuous (Δ_g_contMDiff g ⟨φ, hφ⟩).continuous
  refine ⟨A, B, max C 0, hA, hB, le_max_right _ _, ha, hb, ?_⟩
  intro x
  have hx : |ΔG g ⟨φ, hφ⟩ x| ≤ C := by simpa only [Real.norm_eq_abs] using hC x
  exact hx.trans (le_max_left C 0)

/-- Every compact smooth multiplier acts on the native weak graph with its
actual product Laplacian; the three controlling bounds are produced first. -/
theorem hasScalarWeakLaplacian_mul_compact (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ (A B C : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (_hC : 0 ≤ C)
      (ha : ∀ x, |φ x| ≤ A)
      (hb : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ B)
      (_hc : ∀ x, |ΔG g ⟨φ, hφ⟩ x| ≤ C),
      ∀ (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)),
        HasScalarWeakLaplacian g a f →
        ∃ hF : MemLp (scalarWeakLaplacianProductRHS g φ hφ a f) 2
          (riemannianVolumeMeasure I M g),
          HasScalarWeakLaplacian g (scalarH1Mul g φ hφ A B hA hB ha hb a)
            (hF.toLp (scalarWeakLaplacianProductRHS g φ hφ a f)) := by
  obtain ⟨A, B, C, hA, hB, hC, ha, hb, hc⟩ :=
    exists_scalarWeakLaplacianMultiplier_bounds g φ hφ hφc
  exact ⟨A, B, C, hA, hB, hC, ha, hb, hc,
    fun a f hf => hasScalarWeakLaplacian_mul g φ hφ A B C hA hB ha hb hc a f hf⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
