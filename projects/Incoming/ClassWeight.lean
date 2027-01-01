/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted transformation of the pluricanonical metric in the affine gauge.
-/
import ClassLog

/-! # Restricting a single smooth ambient weight in a regular chart

The coordinate denominators and the Cartier patch are fixed only near
the point. The given function need not be continuous outside the patch.
-/
noncomputable section

open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Filter Set Manifold HomogeneousLocalization
open scoped Manifold ContDiff Topology
open private ratio_at_line from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlines

namespace MMPCheck

open Projective

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

attribute [local instance] ComplexManifold.realIsManifold
open private gauge_coordinates from GaugeWeights

variable {X : Scheme.{0}}

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

variable {n : ℕ} {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V]

/-- Smoothness in the preferred chart from one local ambient germ. -/
theorem class_weight (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (i : X ⟶ Proj (grading n)) (hi : i ≫ baseℂ n = s)
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hl : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    (hw : RatioPatches (fun y => (f y).rep)) (r : V → (Sℂ ⟶ X))
    (hr : ∀ v, r v ≫ s = 𝟙 _) (hc : nativeDiscPointCompatible n i E r)
    (b : (Sℂ ⟶ X) → ℝ)
    [IsManifold 𝓘(ℂ, E) ∞ V] (v : V)
    (hb : AmbientSmoothGerm (fun a => (f a).rep) (⟨r v, hr v⟩ : OverPoint s) (b ∘ Subtype.val)) :
    ContDiffAt ℝ ∞ ((b ∘ r) ∘ (chartAt E v).symm) (chartAt E v v) := by
  have hvb : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (b ∘ r) v := by
    let q : V → OverPoint s := fun t => ⟨r t, hr t⟩
    let m := fun t => r t (IsLocalRing.closedPoint ℂ)
    let ε := fun t => nativeDiscPointEvaluation (r t)
    let H := MvPolynomial.isHomogeneous_X ℂ (σ := Fin (n + 1))
    obtain ⟨a, ha⟩ := Function.ne_iff.mp (f (q v)).rep_nonzero
    let U := Proj.basicOpen (grading n) (MvPolynomial.X a)
    let Z := fun t l => nativeDiscPatchEval (grading n) i m ε (MvPolynomial.X a)
      (Away.isLocalizationElem (𝒜 := grading n) (H a) (H l)) t
    have he (t : V) := ratio_at_line i r t (by rw [hi]; exact hr t)
      (f (q t)).rep (hl (q t)) a
    have hv : i (m v) ∈ U := (he v).1.mpr ha
    have hz : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ Z v :=
      gauge_coordinates i r hc a v hv
    obtain ⟨P, hp⟩ := smooth_in_full_chart hw (y := q v) (b := a) ha hb
    have eq (t : V) (ht : i (m t) ∈ U) :
        Z t = fun l => ((f (q t)).rep a)⁻¹ * (f (q t)).rep l := funext ((he t).2 ht)
    have hh : ∀ᶠ x in 𝓝 (Z v), ContDiffAt ℝ ∞ P x ∧
        ∀ t, (f t).rep a ≠ 0 → (fun l => ((f t).rep a)⁻¹ * (f t).rep l) = x →
          P x = b t.val := by
      rw [eq v hv]
      exact hp
    refine (hh.self_of_nhds.1.contMDiffAt.comp v hz).congr_of_eventuallyEq ?_
    have h : Continuous (fun t => i (m t)) := i.continuous.comp hc.1.1.1
    filter_upwards [h.continuousAt.eventually (U.isOpen.eventually_mem hv),
      hz.continuousAt.eventually hh] with t ht ht'
    exact (ht'.2 (q t) ((he t).1.mp ht) (eq t ht).symm).symm
  let c := chartAt E v
  have h₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := ∞) v
  have hv := mem_chart_source E v
  have h₂ := contMDiffAt_symm_of_mem_maximalAtlas (ComplexManifold.maximalAtlas_real h₁)
    (c.map_source hv)
  have h₃ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (b ∘ r) (c.symm (c v)) := by
    rw [c.left_inv hv]
    exact hvb
  exact (h₃.comp (c v) h₂).contDiffAt

end MMPCheck
end
