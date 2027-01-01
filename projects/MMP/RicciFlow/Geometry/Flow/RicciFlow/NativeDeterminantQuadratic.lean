/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Matrix.Determinant
import RicciFlow.Geometry.Flow.RicciFlow.NativePoissonBalance

/-! # A smooth quadratic remainder for the determinant -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- The quadratic coefficient is a smooth function of both
matrices and the step, including singular matrices and step zero. -/
def nativeDeterminantQuadraticContract : Prop :=
  ∀ m : ℕ,
    let Mat := Matrix (Fin m) (Fin m) ℝ
    ∃ R : (Mat × Mat) × ℝ → ℝ, ContDiff ℝ ∞ R ∧ ∀ (A B : Mat) (s : ℝ),
      (A + s • B).det = A.det + s * (A.adjugate * B).trace + s ^ 2 * R ((A, B), s)

section Expansion

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private def HasExpansion (f : W → ℝ → ℝ) : Prop :=
  ∃ (u d : W → ℝ) (R : W × ℝ → ℝ),
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ d ∧ ContDiff ℝ ∞ R ∧
    ∀ x t, f x t = u x + t * d x + t ^ 2 * R (x, t)

private theorem expansion_affine {u d : W → ℝ}
    (hu : ContDiff ℝ ∞ u) (hd : ContDiff ℝ ∞ d) :
    HasExpansion (fun x t => u x + t * d x) :=
  ⟨u, d, fun _ => 0, hu, hd, contDiff_const, by simp⟩

private theorem expansion_const (a : ℝ) : HasExpansion (fun (_ : W) _ => a) :=
  ⟨fun _ => a, fun _ => 0, fun _ => 0, contDiff_const, contDiff_const, contDiff_const, by simp⟩

private theorem expansion_add {f g : W → ℝ → ℝ}
    (hf : HasExpansion f) (hg : HasExpansion g) :
    HasExpansion (fun x t => f x t + g x t) := by
  obtain ⟨u, d, r, hu, hd, hr, h⟩ := hf
  obtain ⟨v, e, s, hv, he, hs, k⟩ := hg
  refine ⟨u + v, d + e, r + s, hu.add hv, hd.add he, hr.add hs, ?_⟩
  intro x t
  simp only [h, k, Pi.add_apply]
  ring

private theorem expansion_mul {f g : W → ℝ → ℝ}
    (hf : HasExpansion f) (hg : HasExpansion g) :
    HasExpansion (fun x t => f x t * g x t) := by
  obtain ⟨u, d, r, hu, hd, hr, h⟩ := hf
  obtain ⟨v, e, s, hv, he, hs, k⟩ := hg
  refine ⟨u * v, d * v + u * e, fun z => r z * v z.1 + u z.1 * s z +
    (d z.1 + z.2 * r z) * (e z.1 + z.2 * s z),
    hu.mul hv, (hd.mul hv).add (hu.mul he), ?_, ?_⟩
  · exact ((hr.mul (hv.comp contDiff_fst)).add ((hu.comp contDiff_fst).mul hs)).add
      (((hd.comp contDiff_fst).add (contDiff_snd.mul hr)).mul
        ((he.comp contDiff_fst).add (contDiff_snd.mul hs)))
  · intro x t
    simp only [h, k, Pi.add_apply, Pi.mul_apply]
    ring

private theorem expansion_sum {ι : Type*} (S : Finset ι) (f : ι → W → ℝ → ℝ)
    (h : ∀ i, HasExpansion (f i)) :
    HasExpansion (fun x t => ∑ i ∈ S, f i x t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (expansion_const (W := W) 0)
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact expansion_add (h a) ih

private theorem expansion_prod {ι : Type*} (S : Finset ι) (f : ι → W → ℝ → ℝ)
    (h : ∀ i, HasExpansion (f i)) :
    HasExpansion (fun x t => ∏ i ∈ S, f i x t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (expansion_const (W := W) 1)
  | @insert a S ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact expansion_mul (h a) ih

end Expansion

/-- Expand by finite products, then identify the linear term by Jacobi's formula. -/
theorem native_determinant_quadratic : nativeDeterminantQuadraticContract := by
  intro m
  let Mat := Matrix (Fin m) (Fin m) ℝ
  have hex : HasExpansion (fun x : Mat × Mat => fun t : ℝ => (x.1 + t • x.2).det) := by
    simp_rw [Matrix.det_apply']
    refine expansion_sum _ _ fun σ => ?_
    refine expansion_mul (expansion_const _) (expansion_prod _ _ fun i => ?_)
    exact expansion_affine
      (contDiff_pi.mp (contDiff_pi.mp contDiff_fst (σ i)) i)
      (contDiff_pi.mp (contDiff_pi.mp contDiff_snd (σ i)) i)
  obtain ⟨u, d, R, _, _, hR, heq⟩ := hex
  refine ⟨R, hR, ?_⟩
  intro A B s
  have hu : A.det = u (A, B) := by simpa using heq (A, B) 0
  have hr : ContDiff ℝ ∞ (fun t : ℝ => R ((A, B), t)) :=
    hR.comp (contDiff_const.prodMk contDiff_id)
  have hd : HasDerivAt (fun t : ℝ => (A + t • B).det) (d (A, B)) 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).mul_const (d (A, B))).const_add (u (A, B))
    have k := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul
      ((hr.differentiable (by simp) 0).hasDerivAt)
    simpa using (h.add k).congr_of_eventuallyEq
      (Eventually.of_forall (fun t => heq (A, B) t))
  have hline : HasDerivAt (fun t : ℝ => A + t • B) B 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const B).const_add A).congr_deriv (one_smul ℝ B)
  have hdet := DifferentialGeometry.Integral.Measure.hasDerivAt_det_eq_trace_adjugate_mul
    (fun t : ℝ => A + t • B) B 0
    (fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hline i) j)
  have he : d (A, B) = (A.adjugate * B).trace := by simpa using hd.unique hdet
  rw [hu, ← he]
  exact heq (A, B) s

end DifferentialGeometry.PDE.RicciFlow
end
