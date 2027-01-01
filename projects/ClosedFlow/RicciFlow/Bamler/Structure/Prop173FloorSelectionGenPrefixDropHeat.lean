/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenPrefixDropAlgebra
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.JacobianIdentity
import RicciFlow.Geometry.Operator.Gradient.FamilyPairing

/-! # The regularized `l`-prefix Jacobian: regularity, error and heat inequality

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `eq_omega_l_def` and the proof of
`Lem_R_omega_n2_omega` (line 6575), for any number `l` of coordinates.
For `f : Fin l → ℝ → M → ℝ`, `prefixGramDetGen` is the Gram determinant of the gradients
(`|ω_l|²`, with `|ω_l| = (det Gram)^{1/2}`), and `regularizedPrefixJacobianGen g f b` is
`(|ω_l|² + b²)^{1/2}`. This file proves:

* `normSq_orderedDifferentialTensor_div_factorial_eq_prefixGramDetGen`: the factorial
  normalized raw tensor length is the Gram determinant;
* `regularizedPrefixJacobianGen_sub_mem_Icc`: `0 ≤ u_b - u_0 ≤ b`;
* `regularizedPrefixJacobianGen_contMDiffOn` / `_continuousOn`: joint regularity;
* `regularizedPrefixJacobianGen_heat_le`: under Ricci flow with caloric coordinates,
  `□ u_b ≤ 4 W_l` on the closed band, where `W_l = prefixHessianWeightGen`
  (Kato `regularized_orderedDifferentialTensor_heat_le_pairSum` and the generic-`l`
  pair-sum bound);
* `abs_regularizedPrefixJacobianGen_heat_le`: the two-sided form `|□ u_b| ≤ 8 W_l - □ u_b`.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry.Operator
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff BigOperators Matrix
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Gram determinant of the gradients of `l` functions: `|ω_l|²`. -/
def prefixGramDetGen (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ) (t : ℝ) (x : M) : ℝ :=
  (Matrix.of (fun i j : Fin l =>
    (g t).inner x (gradientFun (g t) (f i t) x) (gradientFun (g t) (f j t) x))).det

/-- The regularized `l`-prefix Jacobian `(|ω_l|² + b²)^{1/2}`. -/
def regularizedPrefixJacobianGen (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ) (b t : ℝ) (x : M) : ℝ :=
  Real.sqrt (prefixGramDetGen g f t x + b ^ 2)

/-- The factorial-normalized raw tensor length of `ω_l` is the Gram determinant. -/
theorem normSq_orderedDifferentialTensor_div_factorial_eq_prefixGramDetGen
    (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ} (f : Fin l → ℝ → M → ℝ) (t : ℝ) (x : M) :
    normSq0S (g t) x l (orderedDifferentialTensor f t x) / (l.factorial : ℝ) =
      prefixGramDetGen g f t x := by
  have hh := normSq_ordered_differentials_eq_factorial_gram (g t) (fun i => f i t) x
  change normSq0S (g t) x l (orderedDifferentialTensor f t x) = _ at hh
  have hfac : (l.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos l).ne'
  rw [hh, mul_div_cancel_left₀ _ hfac]
  rfl

theorem prefixGramDetGen_nonneg (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ) (t : ℝ) (x : M) : 0 ≤ prefixGramDetGen g f t x := by
  rw [← normSq_orderedDifferentialTensor_div_factorial_eq_prefixGramDetGen]
  exact div_nonneg (normSq0S_nonneg _ _ _ _) (Nat.cast_nonneg _)

/-- At `b = 0` the regularized Jacobian is `|ω_l| = (det Gram)^{1/2}`. -/
theorem regularizedPrefixJacobianGen_zero (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ) (t : ℝ) (x : M) :
    regularizedPrefixJacobianGen g f 0 t x = Real.sqrt (prefixGramDetGen g f t x) := by
  simp only [regularizedPrefixJacobianGen, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero]

/-- The regularization error is in `[0, b]`, including at critical points. -/
theorem regularizedPrefixJacobianGen_sub_mem_Icc (g : ℝ → SmoothRiemannianMetric I M)
    {l : ℕ} (f : Fin l → ℝ → M → ℝ) {b : ℝ} (hb : 0 ≤ b) (t : ℝ) (x : M) :
    regularizedPrefixJacobianGen g f b t x - regularizedPrefixJacobianGen g f 0 t x ∈
      Icc (0 : ℝ) b := by
  let P := prefixGramDetGen g f t x
  have hP : 0 ≤ P := prefixGramDetGen_nonneg g f t x
  rw [regularizedPrefixJacobianGen_zero]
  change Real.sqrt (P + b ^ 2) - Real.sqrt P ∈ Icc (0 : ℝ) b
  constructor
  · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg b]))
  · have hsq0 := Real.sq_sqrt hP
    have hsq1 := Real.sq_sqrt (add_nonneg hP (sq_nonneg b))
    have hprod := mul_nonneg (Real.sqrt_nonneg P) hb
    have hh : Real.sqrt (P + b ^ 2) ≤ Real.sqrt P + b := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) hb)).mp
      nlinarith only [hsq0, hsq1, hprod]
    linarith only [hh]

variable [T2Space M] [I.Boundaryless]

/-- The Gram determinant is jointly smooth wherever the metric and coordinates are. -/
theorem prefixGramDetGen_contMDiffOn (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ) {D : Set ℝ} (hg : LocallySmoothOn g D)
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (D ×ˢ (univ : Set M))) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => prefixGramDetGen g f p.1 p.2) (D ×ˢ univ) := by
  have hp (i j : Fin l) := contMDiffOn_gradient_pairing_family g hg (hf i) (hf j)
  have heq : (fun p : ℝ × M => prefixGramDetGen g f p.1 p.2) = fun p : ℝ × M =>
      ∑ σ : Equiv.Perm (Fin l), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i,
        (g p.1).inner p.2 (gradientFun (g p.1) (f (σ i) p.1) p.2)
          (gradientFun (g p.1) (f i p.1) p.2) := by
    funext p
    simp only [prefixGramDetGen, Matrix.det_apply', Matrix.of_apply]
  rw [heq]
  exact contMDiffOn_finsetSum fun σ _ => contMDiffOn_const.mul
    (contMDiffOn_finsetProd fun i _ => hp _ _)

/-- Joint continuity of the regularized Jacobian, also for `b = 0`. -/
theorem regularizedPrefixJacobianGen_continuousOn (g : ℝ → SmoothRiemannianMetric I M)
    {l : ℕ} (f : Fin l → ℝ → M → ℝ) {D : Set ℝ} (hg : LocallySmoothOn g D)
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (D ×ˢ (univ : Set M))) (b : ℝ) :
    ContinuousOn (Function.uncurry (regularizedPrefixJacobianGen g f b)) (D ×ˢ univ) :=
  ((prefixGramDetGen_contMDiffOn g f hg hf).continuousOn.add continuousOn_const).sqrt

/-- Joint smoothness of the regularized Jacobian for `b > 0`. -/
theorem regularizedPrefixJacobianGen_contMDiffOn (g : ℝ → SmoothRiemannianMetric I M)
    {l : ℕ} (f : Fin l → ℝ → M → ℝ) {D : Set ℝ} (hg : LocallySmoothOn g D)
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (D ×ˢ (univ : Set M))) {b : ℝ} (hb : 0 < b) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (regularizedPrefixJacobianGen g f b)) (D ×ˢ univ) := by
  have hP := prefixGramDetGen_contMDiffOn g f hg hf
  intro p hp
  have hpos : 0 < prefixGramDetGen g f p.1 p.2 + b ^ 2 :=
    add_pos_of_nonneg_of_pos (prefixGramDetGen_nonneg g f p.1 p.2) (sq_pos_of_pos hb)
  change ContMDiffWithinAt (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
    (fun z : ℝ × M => Real.sqrt (prefixGramDetGen g f z.1 z.2 + b ^ 2)) (D ×ˢ univ) p
  exact (Real.contDiffAt_sqrt hpos.ne').comp_contMDiffWithinAt
    (f := fun z : ℝ × M => prefixGramDetGen g f z.1 z.2 + b ^ 2)
    ((hP p hp).add (contMDiffWithinAt_const (c := b ^ 2)))

/-- **Pointwise heat inequality for `l` coordinates.** Under Ricci flow on `[c, d]` with
caloric coordinates `f_0, …, f_{l-1}`, the regularized `l`-prefix Jacobian satisfies
`□ u_b ≤ 4 W_l` on both closed faces, where `W_l = prefixHessianWeightGen`. -/
theorem regularizedPrefixJacobianGen_heat_le
    (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ) (c d : ℝ) (hcd : c < d)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc c d))
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (Icc c d ×ˢ (univ : Set M)))
    (hheat : ∀ i s, s ∈ Icc c d → ∀ z : M,
      HasDerivWithinAt (fun r => f i r z)
        (laplacian (LeviCivita (g s)) (g s) (f i s) z) (Icc c d) s)
    (x : M) (t : ℝ) (ht : t ∈ Icc c d) {b : ℝ} (hb : 0 < b) :
    derivWithin (fun r => regularizedPrefixJacobianGen g f b r x) (Icc c d) t -
      laplacian (LeviCivita (g t)) (g t) (regularizedPrefixJacobianGen g f b t) x ≤
      4 * prefixHessianWeightGen (g t) (fun j => f j t) x := by
  have hsmooth (j : Fin l) : ContMDiff I 𝓘(ℝ) ∞ (f j t) := by
    rw [← contMDiffOn_univ]
    exact (hf j).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => ⟨ht, mem_univ _⟩)
  have hh := regularized_orderedDifferentialTensor_heat_le_pairSum
    g f c d hcd hg hf hheat x t ht (sq_pos_of_pos hb)
  have e1 : (fun r => Real.sqrt (normSq0S (g r) x l (orderedDifferentialTensor f r x) /
      (l.factorial : ℝ) + b ^ 2)) = fun r => regularizedPrefixJacobianGen g f b r x := by
    funext r
    rw [normSq_orderedDifferentialTensor_div_factorial_eq_prefixGramDetGen]
    rfl
  have e2 : (fun z => Real.sqrt (normSq0S (g t) z l (orderedDifferentialTensor f t z) /
      (l.factorial : ℝ) + b ^ 2)) = regularizedPrefixJacobianGen g f b t := by
    funext z
    rw [normSq_orderedDifferentialTensor_div_factorial_eq_prefixGramDetGen]
    rfl
  rw [e1, e2] at hh
  exact hh.trans
    (sqrt_normSq_orderedDifferentialPairSum_le_prefixHessianWeightGen g f t hsmooth x)

/-- **Two-sided pointwise form.** `|□ u_b| ≤ 8 W_l - □ u_b`, and the right side is
nonnegative. -/
theorem abs_regularizedPrefixJacobianGen_heat_le
    (g : ℝ → SmoothRiemannianMetric I M) {l : ℕ}
    (f : Fin l → ℝ → M → ℝ) (c d : ℝ) (hcd : c < d)
    (hg : RicciFlow.Geometry.Flow.IsRicciFlowOn g (Icc c d))
    (hf : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (f i)) (Icc c d ×ˢ (univ : Set M)))
    (hheat : ∀ i s, s ∈ Icc c d → ∀ z : M,
      HasDerivWithinAt (fun r => f i r z)
        (laplacian (LeviCivita (g s)) (g s) (f i s) z) (Icc c d) s)
    (x : M) (t : ℝ) (ht : t ∈ Icc c d) {b : ℝ} (hb : 0 < b) :
    |derivWithin (fun r => regularizedPrefixJacobianGen g f b r x) (Icc c d) t -
      laplacian (LeviCivita (g t)) (g t) (regularizedPrefixJacobianGen g f b t) x| ≤
      8 * prefixHessianWeightGen (g t) (fun j => f j t) x -
        (derivWithin (fun r => regularizedPrefixJacobianGen g f b r x) (Icc c d) t -
          laplacian (LeviCivita (g t)) (g t) (regularizedPrefixJacobianGen g f b t) x) := by
  have hh := regularizedPrefixJacobianGen_heat_le g f c d hcd hg hf hheat x t ht hb
  have hW := prefixHessianWeightGen_nonneg (g t) (fun j => f j t) x
  rcases le_or_gt 0 (derivWithin (fun r => regularizedPrefixJacobianGen g f b r x)
      (Icc c d) t -
      laplacian (LeviCivita (g t)) (g t) (regularizedPrefixJacobianGen g f b t) x) with hR | hR
  · rw [abs_of_nonneg hR]
    linarith only [hh]
  · rw [abs_of_neg hR]
    linarith only [hW]

end RicciFlow.Bamler.Structure
