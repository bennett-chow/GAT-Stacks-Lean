/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted adaptation of Peng Lu's NativeDiscMarkingPointisopositive.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointisopositive

/-! # The projective differential of the target on an isomorphism open

The projective coordinates of the target recover the original source
coordinates by a differentiable local left inverse. This needs neither a
target atlas nor a choice of a strictly plurisubharmonic potential.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

namespace MMPCheck

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)


/-- Pull the homogeneous coordinate tests through a morphism that is
locally an isomorphism at every point under consideration. -/
theorem composite_immersion {X Y : Scheme.{0}} [IsIntegral X] (d n : ℕ)
    (p : X ⟶ Y) (i : X ⟶ Proj (gradeℂ d)) [IsClosedImmersion i]
    (j : Y ⟶ Proj (gradeℂ n)) [IsClosedImmersion j] (s : Y ⟶ Sℂ)
    (hi : i ≫ baseℂ d = p ≫ s) (hj : j ≫ baseℂ n = s)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {V : Type*} [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
    (r : V → (Sℂ ⟶ X)) (hin : Function.Injective r) (hr : ∀ y, r y ≫ p ≫ s = 𝟙 _)
    (hC : nativeDiscPointCompatible d i F r)
    (hiso : ∀ y, ∃ A : Y.Opens, p (r y (IsLocalRing.closedPoint ℂ)) ∈ A ∧ IsIso (p ∣_ A)) :
    nativeDiscPointImmersion (gradeℂ n) (p ≫ j) MvPolynomial.X
      (MvPolynomial.isHomogeneous_X ℂ) F (fun y => r y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (r y)) := by
  intro y c
  let w : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hw : ∀ l, w l ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let m := fun y => r y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (r y)
  have hy := hiso y
  have hd := native_disc_marking_pointgrading d
  have hn := native_disc_marking_pointgrading n
  have : IsProper (baseℂ d) := hd.2.2.2.2.1
  have : IsProper (p ≫ s) := by rw [← hi]; infer_instance
  have hp := (native_disc_marking_pointchartsplit (gradeℂ d) i MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) hd.2.1 (p ≫ s) F r hin hr hC.2.1).2.2.2 y
  obtain ⟨b, hmem⟩ :=
    (native_disc_proj_cover (gradeℂ n) w hw hn.2.1).1 ((p ≫ j) (m y))
  let x := c y
  let R := fun z (l : {l // l ≠ b}) => nativeDiscPatchEval (gradeℂ n) (p ≫ j) m ε
    (w b) (Away.isLocalizationElem (hw b) (hw l)) z
  let Z := R ∘ c.symm
  have hx : x ∈ c.target := c.map_source (mem_chart_source F y)
  have he : c.symm x = y := c.left_inv (mem_chart_source F y)
  have hreg : nativeDiscRegularPatch (gradeℂ n) (p ≫ j) w hw (m ∘ c.symm)
      (fun t => ε (c.symm t)) x b := by
    apply (native_disc_marking_pointconstants n (p ≫ j) (p ≫ s) (by rw [Category.assoc, hj])
      (r ∘ c.symm) (fun t => hr _) x b).2.mp
    let U := Proj.basicOpen (gradeℂ n) (w b)
    let W := (p ≫ j) ⁻¹ᵁ U
    have hW : m (c.symm x) ∈ W := by rw [he]; exact hmem
    refine ⟨(hC.1.1.1.continuousAt.comp (c.continuousAt_symm hx)).eventually
      (W.isOpen.eventually_mem hW), contDiffAt_pi.mpr ?_⟩
    intro l
    let f := nativeDiscPatchEval (gradeℂ n) (p ≫ j) m ε (w b)
      (Away.isLocalizationElem (hw b) (hw l))
    have hs : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f (c.symm x) := by
      apply hC.1.2 W _ hW ((p ≫ j).app U (Proj.awayToSection (gradeℂ n) (w b)
        (Away.isLocalizationElem (hw b) (hw l))))
      filter_upwards with z hz
      have h : (p ≫ j) (m z) ∈ Proj.basicOpen (gradeℂ n) (w b) := hz
      unfold f nativeDiscPatchEval
      rw [dite_eq_left h]
    exact contMDiffAt_iff_contDiffAt.mp (hs.comp x
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hx))
  have : ∀ z, IsLocalHom (ε z) := fun z => Scheme.isLocalHom_stalkClosedPointTo' (r z)
  obtain ⟨U, hU, k, u, G, hG, hg⟩ := hp
  have hinj : Function.Injective (fderiv ℂ Z x) :=
    (native_disc_source_inverse (gradeℂ n) p j w hw hn.2.1 (m ∘ c.symm)
      (fun t => ε (c.symm t)) x b (hC.1.1.1.continuousAt.comp (c.continuousAt_symm hx))
      (by rw [Function.comp_apply, he]; exact hy) hreg U hU k u G hG hg).2
  refine ⟨b, hreg, ?_⟩
  let A := fun t (l : Fin (n + 1)) => nativeDiscPatchEval (gradeℂ n) (p ≫ j) m ε
    (w b) (Away.isLocalizationElem (hw b) (hw l)) (c.symm t)
  let q := fun (u : Fin (n + 1) → ℂ) (l : {l // l ≠ b}) => u l
  have hA : DifferentiableAt ℂ A x := differentiableAt_pi.mpr fun l =>
    (hreg.2.2 l).differentiableAt (by simp)
  have hq : DifferentiableAt ℂ q (A x) := differentiableAt_pi.mpr fun l =>
    differentiableAt_apply l.val (A x)
  change Function.Injective (fderiv ℂ A x)
  change Function.Injective (fderiv ℂ (q ∘ A) x) at hinj
  rw [fderiv_comp x hq hA] at hinj
  exact fun _ _ h => hinj (congrArg (fderiv ℂ q (A x)) h)

end MMPCheck
end
