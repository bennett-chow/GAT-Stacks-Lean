/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.GraphicalCurveShortening.SmoothData
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Positivity

/-!
# The flat graphical equation at any positive circumference

The periodic lift uses arclength y in a circle of circumference c.
Dilate both spatial factors by c and time by c². The existence theorem
starts with smooth data in the unit coordinate and uses Qin's classical
solution. The target stays Euclidean throughout.
-/

noncomputable section

namespace RicciFlow.Poincare.GraphRescaling

open Set DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Dilate the target and the circle by the same factor. -/
def stretch (c : ℝ) (g : ℝ → E) (y : ℝ) : E := c • g (y / c)

-- BEGIN READER stretch_derivatives
theorem stretch_derivatives {c : ℝ} (hc : 0 < c)
    {g : ℝ → E} (hg : ContDiff ℝ 2 g) (y : ℝ) :
    deriv (stretch c g) y = deriv g (y / c) ∧
    deriv (deriv (stretch c g)) y = c⁻¹ • deriv (deriv g) (y / c) := by
  have hdiv (x : ℝ) : HasDerivAt (fun u : ℝ => u / c) c⁻¹ x := by
    simpa using (hasDerivAt_id' x).div_const c
  have hfirst : deriv (stretch c g) = fun x => deriv g (x / c) := by
    funext x
    have h := (hg.differentiable (by decide) (x / c)).hasDerivAt
    have d := (h.scomp x (hdiv x)).const_smul c
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul] at d
    exact d.deriv
  rw [hfirst]
  have hd : ContDiff ℝ 1 (deriv g) := ContDiff.deriv' (n := 1) (hg.of_le (by decide))
  have hdg := (hd.differentiable (by decide) (y / c)).hasDerivAt
  have hn := hdg.scomp y (hdiv y)
  exact ⟨rfl, hn.deriv⟩
-- END READER stretch_derivatives

-- BEGIN READER stretch_equation
theorem stretch_equation {c T : ℝ} (hc : 0 < c)
    (F : ℝ → ℝ → E) (t y : ℝ)
    (hspace : ContDiff ℝ 2 (F (t / c ^ 2)))
    (htime : HasDerivWithinAt (fun s => F s (y / c))
      ((1 + ‖deriv (F (t / c ^ 2)) (y / c)‖ ^ 2)⁻¹ •
        deriv (deriv (F (t / c ^ 2))) (y / c)) (Icc 0 T) (t / c ^ 2)) :
    HasDerivWithinAt (fun s => stretch c (F (s / c ^ 2)) y)
      ((1 + ‖deriv (stretch c (F (t / c ^ 2))) y‖ ^ 2)⁻¹ •
        deriv (deriv (stretch c (F (t / c ^ 2)))) y) (Icc 0 (T * c ^ 2)) t := by
  have hm : MapsTo (fun s : ℝ => s / c ^ 2) (Icc 0 (T * c ^ 2)) (Icc 0 T) := by
    intro s hs
    exact ⟨div_nonneg hs.1 (sq_nonneg _), (div_le_iff₀ (by positivity)).mpr hs.2⟩
  have hd : HasDerivAt (fun s : ℝ => s / c ^ 2) (c ^ 2)⁻¹ t := by
    simpa using (hasDerivAt_id' t).div_const (c ^ 2)
  have h := (htime.scomp t hd.hasDerivWithinAt hm).const_smul c
  have hs := stretch_derivatives hc hspace y
  rw [hs.1, hs.2, smul_comm]
  have hscale : c * (c ^ 2)⁻¹ = c⁻¹ := by
    rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [smul_smul, hscale] at h
  exact h
-- END READER stretch_equation

-- BEGIN READER exists_flat_graph
theorem exists_flat_graph {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c)
    (u : C^∞⟮𝓘(ℝ, ℝ), AddCircle (1 : ℝ); 𝓘(ℝ, EuclideanSpace ℝ ι), EuclideanSpace ℝ ι⟯) :
    ∃ T : ℝ, 0 < T ∧ ∃ G : ℝ → ℝ → EuclideanSpace ℝ ι,
      (∀ y, G 0 y = c • u ((y / c : ℝ) : AddCircle (1 : ℝ))) ∧
      (∀ t, Function.Periodic (G t) c) ∧
      (∀ t ∈ Icc 0 (T * c ^ 2), ContDiff ℝ 2 (G t)) ∧
      ContinuousOn (Function.uncurry G) (Icc 0 (T * c ^ 2) ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (G p.1) p.2) (Icc 0 (T * c ^ 2) ×ˢ univ) ∧
      ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (G p.1)) p.2)
        (Icc 0 (T * c ^ 2) ×ˢ univ) ∧
      ∀ t ∈ Icc 0 (T * c ^ 2), ∀ y, HasDerivWithinAt (fun s => G s y)
        ((1 + ‖deriv (G t) y‖ ^ 2)⁻¹ • deriv (deriv (G t)) y) (Icc 0 (T * c ^ 2)) t := by
  obtain ⟨T, hT, F, hinit, hper, hF, _, hspace, ⟨hD, hDD, _⟩, ht, _⟩ :=
    exists_graphical_curve_shortening_classical_of_smooth u
  let G (t : ℝ) := stretch c (F (t / c ^ 2))
  have hm : MapsTo (fun s : ℝ => s / c ^ 2) (Icc 0 (T * c ^ 2)) (Icc 0 T) := by
    intro s hs
    exact ⟨div_nonneg hs.1 (sq_nonneg _), (div_le_iff₀ (by positivity)).mpr hs.2⟩
  let φ (p : ℝ × ℝ) := (p.1 / c ^ 2, p.2 / c)
  have hφ : Continuous φ :=
    (continuous_fst.div_const _).prodMk (continuous_snd.div_const _)
  have hmap : MapsTo φ (Icc 0 (T * c ^ 2) ×ˢ univ) (Icc 0 T ×ˢ univ) :=
    fun _ hp => ⟨hm hp.1, mem_univ _⟩
  refine ⟨T, hT, G, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    simp only [G, stretch, zero_div, hinit]
  · intro t y
    simp only [G, stretch, add_div, div_self hc.ne', hper (t / c ^ 2) (y / c)]
  · intro t h
    exact ContDiff.const_smul c ((hspace _ (hm h)).comp
      ((contDiff_id (E := ℝ) (𝕜 := ℝ)).div_const c))
  · exact (hF.comp hφ.continuousOn hmap).const_smul c
  · refine (hD.comp hφ.continuousOn hmap).congr ?_
    intro p hp
    exact (stretch_derivatives hc (hspace _ (hm hp.1)) p.2).1
  · refine ((hDD.comp hφ.continuousOn hmap).const_smul c⁻¹).congr ?_
    intro p hp
    exact (stretch_derivatives hc (hspace _ (hm hp.1)) p.2).2
  · intro t h y
    exact stretch_equation hc F t y (hspace _ (hm h)) (ht _ (hm h) _)
-- END READER exists_flat_graph

end RicciFlow.Poincare.GraphRescaling
