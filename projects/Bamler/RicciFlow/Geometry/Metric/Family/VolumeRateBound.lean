/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Matrix.QuadraticTrace
import RicciFlow.Analysis.Heat.Evolving.KernelContract
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # The endpoint-safe volume-rate bound from the same quadratic derivative bound -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators Matrix

namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
private theorem differentiableWithinAt_inner_of_diagonal
    (g : ℝ → SmoothRiemannianMetric I M) (x : M) {s : Set ℝ} {t : ℝ}
    (hd : ∀ v : TangentSpace I x,
      DifferentiableWithinAt ℝ (fun r => (g r).inner x v v) s t)
    (v w : TangentSpace I x) :
    DifferentiableWithinAt ℝ (fun r => (g r).inner x v w) s t := by
  have heq : (fun r => (g r).inner x v w) = fun r =>
      ((g r).inner x (v + w) (v + w) - (g r).inner x v v - (g r).inner x w w) / 2 := by
    funext r
    simp only [map_add, add_apply]
    rw [(g r).symm x w v]
    ring
  rw [heq]
  exact (((hd (v + w)).sub (hd v)).sub (hd w)).div_const 2

/-- The actual half metric trace of the within-time derivative is bounded by
n*C/2, including both endpoints. Only the displayed quadratic derivative law is
needed; no evolution equation is imposed on the compact added region. -/
theorem abs_volumeRateWithin_le_of_quadratic_derivative_bound
    (g : ℝ → SmoothRiemannianMetric I M) {a b t C : ℝ}
    (hab : a < b) (ht : t ∈ Icc a b) (x : M)
    (hderiv : ∀ v : TangentSpace I x, ∃ d : ℝ,
      HasDerivWithinAt (fun r => (g r).inner x v v) d (Icc a b) t ∧
        |d| ≤ C * (g t).inner x v v) :
    |volumeRateWithin g a b t x| ≤ (Module.finrank ℝ E : ℝ) * C / 2 := by
  classical
  let G := chartGramMatrix (g t) x x
  let B : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun i j => derivWithin (fun r => chartGramMatrix (g r) x x i j) (Icc a b) t
  have hdiff (v w : TangentSpace I x) :
      DifferentiableWithinAt ℝ (fun r => (g r).inner x v w) (Icc a b) t :=
    differentiableWithinAt_inner_of_diagonal g x
      (fun v => (hderiv v).choose_spec.1.differentiableWithinAt) v w
  have hmat (i j : Fin (Module.finrank ℝ E)) :
      HasDerivWithinAt (fun r => chartGramMatrix (g r) x x i j) (B i j) (Icc a b) t :=
    (hdiff _ _).hasDerivWithinAt
  have hG : G.PosDef := chartGramMatrix_posDef (g t) x
    (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x)
  have hB : B.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    simp only [B, Matrix.of_apply, star_trivial]
    congr 1
    funext r
    exact (g r).symm x _ _
  have hq (v : Fin (Module.finrank ℝ E) → ℝ) :
      |star v ⬝ᵥ B *ᵥ v| ≤ C * (star v ⬝ᵥ G *ᵥ v) := by
    have hdq : HasDerivWithinAt
        (fun r => star v ⬝ᵥ chartGramMatrix (g r) x x *ᵥ v)
        (star v ⬝ᵥ B *ᵥ v) (Icc a b) t := by
      simp only [dotProduct, Matrix.mulVec]
      apply HasDerivWithinAt.fun_sum
      intro i _
      apply HasDerivWithinAt.const_mul
      apply HasDerivWithinAt.fun_sum
      intro j _
      exact (hmat i j).mul_const (v j)
    let w := ∑ i, v i • chartBasisVecFiber (I := I) x i x
    have heq : (fun r => star v ⬝ᵥ chartGramMatrix (g r) x x *ᵥ v) =
        fun r => (g r).inner x w w :=
      funext fun r => chartGramMatrix_dotProduct_mulVec (g r) x x v
    rw [heq] at hdq
    obtain ⟨d, hd, hb⟩ := hderiv w
    rw [← hd.derivWithin (uniqueDiffOn_Icc hab t ht),
      hdq.derivWithin (uniqueDiffOn_Icc hab t ht)] at hb
    simpa only [G, chartGramMatrix_dotProduct_mulVec] using hb
  have hu : (C • G - B).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hG.isHermitian.smul (IsSelfAdjoint.all C)).sub hB)
    intro v
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    exact sub_nonneg.mpr ((le_abs_self _).trans (hq v))
  have hl : (C • G + B).PosSemidef := by
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((hG.isHermitian.smul (IsSelfAdjoint.all C)).add hB)
    intro v
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    linarith [(abs_le.mp (hq v)).1]
  have hh := RicciFlow.Analysis.Matrix.abs_trace_inv_mul_le_card_mul hG hu hl
  simp only [Fintype.card_fin] at hh
  change |(1 / 2 : ℝ) * Matrix.trace (G⁻¹ * B)| ≤ _
  rw [abs_mul]
  norm_num
  linarith
end RicciFlow.Geometry.Metric.Family
