/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted application of the analytic local rings.
-/
import PatchConstants
import RatioRank
import PositiveRatio

/-! # Recover the projective immersion in the given charts

Use evaluation on the original linear homogeneous tests. In each
incident patch this computes the full ratio tuple, including its
constant coordinate, and identifies the scalar terms over the base.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Filter Set Manifold HomogeneousLocalization
open scoped Manifold ContDiff Topology
open private ratio_at_line from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlines

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {n : ℕ} {F Z : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace Z] [ChartedSpace F Z]
    [IsManifold 𝓘(ℂ, F) ∞ Z]

/-- The analytic subspace structure and the projective point map suffice.
No derivative rank or compatibility of stalk evaluations is assumed on Z. -/
theorem analytic_immersion (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (i : X ⟶ Proj (grading n)) (hi : i ≫ projectiveBase n = s)
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f)
    (hl : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    (p : Z → OverPoint s) (hg : AnalyticGerms F (fun y => (f y).rep) p) :
    nativeDiscPointImmersion (grading n) i MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F (fun z => (p z).val (IsLocalRing.closedPoint ℂ))
      (fun z => nativeDiscPointEvaluation (p z).val) := by
  have hw := ratio_patches_of_embedding f hf
  have hp := analytic_label_continuous (fun y => (f y).rep_nonzero) hg
  intro z c
  obtain ⟨b, hb⟩ := Function.ne_iff.mp (f (p z)).rep_nonzero
  let q := fun t => (p (c.symm t)).val
  have hs (t : F) : q t ≫ i ≫ projectiveBase n = 𝟙 _ := by
    rw [hi]
    exact (p (c.symm t)).property
  let m := fun t => q t (IsLocalRing.closedPoint ℂ)
  let ε := fun t => nativeDiscPointEvaluation (q t)
  let hX := MvPolynomial.isHomogeneous_X ℂ (σ := Fin (n + 1))
  let R := fun t j => nativeDiscPatchEval (grading n) i m ε (MvPolynomial.X b)
    (Away.isLocalizationElem (𝒜 := grading n) (hX b) (hX j)) t
  have he (t : F) := ratio_at_line i q t (hs t) (f (p (c.symm t))).rep (hl _) b
  have hz := mem_chart_source F z
  have hc := c.symm.continuousAt (c.map_source hz)
  have h₀ : (f (p (c.symm (c z)))).rep b ≠ 0 := by rw [c.left_inv hz]; exact hb
  have hpatch : ∀ᶠ t in 𝓝 (c z), i (m t) ∈ Proj.basicOpen (grading n) (MvPolynomial.X b) := by
    filter_upwards [(hp.continuousAt.comp hc).eventually ((hw b).1.eventually_mem h₀)]
      with t ht
    exact (he t).1.mpr ht
  obtain ⟨hsmooth, hrank⟩ := ratio_rank hw hp hg z b hb R
    (hpatch.mono fun t ht => (he t).2 ht)
  refine ⟨b, ⟨hpatch, ?_, contDiffAt_pi.mp hsmooth⟩, hrank⟩
  intro a
  filter_upwards [hpatch] with t ht
  exact (patch_constant i q t (hs t) b ht a).trans
    (patch_constant i q (c z) (hs _) b hpatch.self_of_nhds a).symm

end MMPCheck.Projective
end
