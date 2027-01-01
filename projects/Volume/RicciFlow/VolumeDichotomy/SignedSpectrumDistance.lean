/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedSpectralVariation
import RicciFlow.VolumeDichotomy.SignedManifoldGapLipschitz

/-! # Uniform variation of all three actual curvature eigenvalues in a local frame -/
noncomputable section
open Set Filter Matrix DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped BigOperators Manifold ContDiff Topology Matrix.Norms.Frobenius NNReal ENNReal
namespace RicciFlow.VolumeDichotomy
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private theorem signed_matrix_entry_abs_le_frobenius (A : Mat) (i j : Fin 3) :
    |A i j| ≤ ‖A‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]
  have hrow := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) => sq_nonneg (A i k))
    (Finset.mem_univ j)
  have hcol := Finset.single_le_sum (fun k (_ : k ∈ Finset.univ) =>
    Finset.sum_nonneg (fun l (_ : l ∈ Finset.univ) => sq_nonneg (A k l))) (Finset.mem_univ i)
  exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (hrow.trans hcol))

/-- All three ordered diagonal values have one Frobenius perturbation bound.
The lower and upper estimates are Rayleigh inequalities. The middle one uses the trace. -/
theorem ordered_horizontal_spectrum_dist (A B U V : Mat) (μ ν : Fin 3 → ℝ)
    (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1)
    (hm : U * A * Uᵀ = Matrix.diagonal μ) (hn : V * B * Vᵀ = Matrix.diagonal ν)
    (hm₁ : μ 1 ≤ μ 2) (hm₂ : μ 2 ≤ μ 0) (hn₁ : ν 1 ≤ ν 2) (hn₂ : ν 2 ≤ ν 0)
    (k : Fin 3) : dist (μ k) (ν k) ≤ 21 * dist A B := by
  let e := dist A B
  have he : 0 ≤ e := dist_nonneg
  have hent (i j : Fin 3) : |A i j - B i j| ≤ e := by
    simpa only [Matrix.sub_apply,dist_eq_norm,e] using
      signed_matrix_entry_abs_le_frobenius (A-B) i j
  obtain ⟨h₀,h₁⟩ := ordered_horizontal_extrema_variation A B U V μ ν hU hV hm hn
    hm₁ hm₂ hn₁ hn₂ he hent
  have htr (D Q : Mat) (v : Fin 3 → ℝ) (hq : Q * Qᵀ = 1)
      (hd : Q * D * Qᵀ = Matrix.diagonal v) : D 0 0+D 1 1+D 2 2 = v 0+v 1+v 2 := by
    have ht := congrArg Matrix.trace hd
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,mul_eq_one_comm.mp hq,Matrix.one_mul,
      Matrix.trace_diagonal] at ht
    simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] using ht
  rw [Real.dist_eq]
  change |μ k-ν k| ≤ 21*e
  fin_cases k
  · exact h₀.trans (by linarith only [he])
  · exact h₁.trans (by linarith only [he])
  · change |μ 2 - ν 2| ≤ 21 * e
    have h := htr A U μ hU hm
    have h' := htr B V ν hV hn
    rcases abs_le.mp h₀ with ⟨h₀a,h₀b⟩
    rcases abs_le.mp h₁ with ⟨h₁a,h₁b⟩
    have hd (i : Fin 3) := abs_le.mp (hent i i)
    exact abs_le.mpr ⟨by linarith only [h,h',h₀b,h₁b,(hd 0).1,(hd 1).1,(hd 2).1],
      by linarith only [h,h',h₀a,h₁a,(hd 0).2,(hd 1).2,(hd 2).2]⟩

end RicciFlow.VolumeDichotomy
