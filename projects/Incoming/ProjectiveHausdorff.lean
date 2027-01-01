/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted separation of complex projective points.
-/
import OrdinaryEmbedding

/-! # Hausdorffness in the quotient topology on complex projective space

If a filter converges to two lines, normalize by a nonzero coordinate
of each proposed limit. The transition relation between the two vectors
passes to the limit in the Hausdorff vector space. The resulting vectors
therefore represent the same line.
-/

open Filter Topology
open private normalize_cont from ProjectiveGluing

namespace MMPCheck.Projective

/-- Uniqueness of limits using two possibly different affine patches. -/
theorem projective_hausdorff (n : ℕ) :
    T2Space (Projectivization ℂ (Fin (n + 1) → ℂ)) := by
  let N := fun (b : Fin (n + 1)) (z : Projectivization ℂ (Fin (n + 1) → ℂ)) =>
    (z.rep b)⁻¹ • z.rep
  have hc (b : Fin (n + 1)) (z : Projectivization ℂ (Fin (n + 1) → ℂ))
      (hz : z.rep b ≠ 0) : ContinuousAt (N b) z :=
    (normalize_cont b).2.continuousAt ((normalize_cont b).1.mem_nhds hz)
  apply t2_iff_nhds.mpr
  intro x y hxy
  obtain ⟨b, hb⟩ := Function.ne_iff.mp x.rep_nonzero
  obtain ⟨d, hd⟩ := Function.ne_iff.mp y.rep_nonzero
  change x.rep b ≠ 0 at hb
  change y.rep d ≠ 0 at hd
  let F := 𝓝 x ⊓ 𝓝 y
  let : NeBot F := hxy
  have hx : Tendsto (N b) F (𝓝 (N b x)) := (hc b x hb).tendsto.mono_left inf_le_left
  have hy : Tendsto (N d) F (𝓝 (N d y)) := (hc d y hd).tendsto.mono_left inf_le_right
  have hs : Tendsto (fun z => N b z d) F (𝓝 (N b x d)) :=
    ((continuous_apply d).tendsto _).comp hx
  have hmem : ∀ᶠ z in 𝓝 y, z.rep d ≠ 0 := (normalize_cont d).1.eventually_mem hd
  have hne : ∀ᶠ z in F, z.rep d ≠ 0 := hmem.filter_mono inf_le_right
  have he : N b x = N b x d • N d y := by
    refine tendsto_nhds_unique_of_eventuallyEq hx (hs.smul hy) ?_
    filter_upwards [hne] with z hz
    change (z.rep b)⁻¹ • z.rep = ((z.rep b)⁻¹ • z.rep) d • ((z.rep d)⁻¹ • z.rep)
    rw [Pi.smul_apply, smul_eq_mul, smul_smul, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  refine x.mk_rep.symm.trans (Eq.trans ?_ y.mk_rep)
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨x.rep b * (N b x d * (y.rep d)⁻¹), ?_⟩
  rw [← smul_smul, ← smul_smul]
  change x.rep b • (N b x d • N d y) = x.rep
  rw [← he]
  change x.rep b • ((x.rep b)⁻¹ • x.rep) = x.rep
  rw [smul_smul, mul_inv_cancel₀ hb, one_smul]

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ordinary topology on the given over-base points is Hausdorff. -/
theorem ordinary_projective_hausdorff {X : Scheme.{0}}
    (s : X ⟶ Spec (CommRingCat.of ℂ)) {n : ℕ} (j : X ⟶ Proj (grading n))
    [IsClosedImmersion j] (hj : j ≫ projectiveBase n = s) :
    letI := ordinaryTopology s
    T2Space (OverPoint s) := by
  let := ordinaryTopology s
  have := projective_hausdorff n
  obtain ⟨_, _, he, _⟩ := ordinary_compact_embedding s n j hj
  exact he.isEmbedding.t2Space

end MMPCheck.Projective
