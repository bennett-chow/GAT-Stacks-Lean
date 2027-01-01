/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted pullback of holomorphic germs from the projective target.
-/
import IncomingEndpointClasses
import AmbientAtlasPullback

/-! # Holomorphic pullback from a possibly singular target

In the patch of the given germ, each normalized coordinate pulls back
to the value of a regular section on the source. This gives a holomorphic
map into the affine chart without a smooth atlas on the target.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Topology Filter HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open DifferentialGeometry.PDE.RicciFlow Manifold
open scoped ContDiff Manifold
open private ratio_at_line from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlines
open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}} {n : ℕ} {F V : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace V] [ChartedSpace F V]

/-- Pull a holomorphic germ back along the map on complex points induced
by the scheme morphism. Only the source needs local manifold coordinates. -/
theorem ambient_holomorphic (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (p : M ⟶ X) (i : X ⟶ Proj (grading n)) (hi : i ≫ projectiveBase n = s)
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hl : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    (r : V → (Sℂ ⟶ M))
    (hs : nativeDiscPointSections F (fun v => r v (IsLocalRing.closedPoint ℂ))
      (fun v => nativeDiscPointEvaluation (r v)))
    (q : V → OverPoint s) (hq : ∀ v, (q v).val = r v ≫ p) (hc : Continuous q)
    {v : V} {g : OverPoint s → ℂ} (hg : ProjectiveGerm (fun y => (f y).rep) (q v) g) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (g ∘ q) v := by
  obtain ⟨b, hb, H, hH, he⟩ := hg
  let j := p ≫ i
  let m := fun t => r t (IsLocalRing.closedPoint ℂ)
  let ε := fun t => nativeDiscPointEvaluation (r t)
  let U := Proj.basicOpen (grading n) (MvPolynomial.X b)
  let hX := MvPolynomial.isHomogeneous_X ℂ (σ := Fin (n + 1))
  let Z := fun t (l : {l : Fin (n + 1) // l ≠ b}) =>
    nativeDiscPatchEval (grading n) j m ε (MvPolynomial.X b)
      (Away.isLocalizationElem (𝒜 := grading n) (hX b) (hX l)) t
  have hbase (t : V) : (q t).val ≫ i ≫ projectiveBase n = 𝟙 _ := by
    rw [hi]
    exact (q t).property
  have hline (t : V) := ratio_at_line i (fun y : OverPoint s => y.val) (q t)
    (hbase t) (f (q t)).rep (hl (q t)) b
  have hm (t : V) : j (m t) = i ((q t).val (IsLocalRing.closedPoint ℂ)) := by
    exact (congrArg (fun u : Sℂ ⟶ X => i (u (IsLocalRing.closedPoint ℂ))) (hq t)).symm
  have hv : j (m v) ∈ U := by
    rw [hm]
    exact (hline v).1.mpr hb
  have hz : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, {l : Fin (n + 1) // l ≠ b} → ℂ) ∞ Z v := by
    apply contMDiffAt_pi_space.mpr
    intro l
    let e := Away.isLocalizationElem (𝒜 := grading n) (hX b) (hX l.val)
    apply hs.2 (j ⁻¹ᵁ U) _ hv (j.app U (Proj.awayToSection (grading n) (MvPolynomial.X b) e))
    filter_upwards with t ht
    change nativeDiscPatchEval (grading n) j m ε (MvPolynomial.X b) e t = _
    rw [nativeDiscPatchEval, dite_eq_left (show j (m t) ∈ U from ht)]
  have eq (t : V) (ht : j (m t) ∈ U) : Z t = affineRatios b (f (q t)).rep := by
    rw [hm] at ht
    calc
      Z t = schemeRatios i b (r t ≫ p) := by
        funext l
        exact atlas_patch (grading n) p i (r t) _
          (Away.isLocalizationElem (𝒜 := grading n) (hX b) (hX l))
      _ = schemeRatios i b (q t).val := by rw [hq]
      _ = affineRatios b (f (q t)).rep := funext fun l => (hline t).2 ht l.val
  have h : ContDiffAt ℂ ∞ H (Z v) := by
    rw [eq v hv]
    exact hH.of_le le_top
  refine (h.contMDiffAt.comp v hz).congr_of_eventuallyEq ?_
  have hj : Continuous (fun t => j (m t)) := j.continuous.comp hs.1.1
  filter_upwards [hc.continuousAt.eventually he,
    hj.continuousAt.eventually (U.isOpen.eventually_mem hv)] with t ht hu
  change g (q t) = H (Z t)
  rw [eq t hu]
  exact ht

end MMPCheck.Projective

end
