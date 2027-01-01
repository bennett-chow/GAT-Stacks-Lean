/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted transformation of the pluricanonical metric in the affine gauge.
-/
import IncomingVolumeEquation

/-! # The Hermitian metric in the affine gauge

A length multiplier exp(−ℓb/4) changes each squared frame norm by
exp(−ℓb/2). The gauge function is smooth in local ambient embeddings
of the projective variety. Its restriction to the regular locus is
smooth and bounded, even when that locus is noncompact.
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

variable {X : Scheme.{0}} {κ : Type*}

/-- Change the length of the selected frame in each fiber. -/
def gaugeLength (ℓ : ℕ) (b L : (Sℂ ⟶ X) → ℝ) (g : Sℂ ⟶ X) : ℝ :=
  Real.exp (-(ℓ : ℝ) * b g / 4) * L g

/-- Positivity is preserved without a bound on the gauge. -/
theorem gaugeLength_pos (ℓ : ℕ) (b L : (Sℂ ⟶ X) → ℝ) (g : Sℂ ⟶ X) (h : 0 < L g) :
    0 < gaugeLength ℓ b L g :=
  mul_pos (Real.exp_pos _) h

section Frames

variable [IsIntegral X]

private theorem cartierValue_gauge (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (ℓ : ℕ) (b L : (Sℂ ⟶ X) → ℝ)
    (g : Sℂ ⟶ X) (f : X.functionField) :
    cartierValue U d cover (gaugeLength ℓ b L) g f =
      (Real.exp (-(ℓ : ℝ) * b g / 4) : ℂ) * cartierValue U d cover L g f := by
  unfold cartierValue
  dsimp only
  split
  · rw [gaugeLength, Complex.ofReal_mul, mul_left_comm]
  · exact (mul_zero _).symm

/-- All Cartier frames acquire the same squared norm multiplier. This
identity holds also for the zero extensions outside the evaluation domain. -/
theorem cartierFrameWeight_gauge (U : κ → X.Opens) (d : κ → X.functionField)
    (cover : ∀ x : X, ∃ j, x ∈ U j) (ℓ : ℕ) (b L : (Sℂ ⟶ X) → ℝ)
    (j : κ) (g : Sℂ ⟶ X) :
    cartierFrameWeight U d cover (gaugeLength ℓ b L) j g =
      Real.exp (-(ℓ : ℝ) * b g / 2) * cartierFrameWeight U d cover L j g := by
  have h : Real.exp (-(ℓ : ℝ) * b g / 4) ^ 2 = Real.exp (-(ℓ : ℝ) * b g / 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  unfold cartierFrameWeight
  rw [cartierValue_gauge, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), mul_pow, h]

/-- The gauge and the original weight can be given in different ambient
embeddings. Lift the coordinates of the second into the first before
forming the exponential product. -/
theorem gaugeWeight_germ {s : X ⟶ Sℂ} [TopologicalSpace (OverPoint s)]
    {β : Type*} [Fintype β] [DecidableEq β] {w : OverPoint s → β → ℂ}
    (U : κ → X.Opens) (d : κ → X.functionField) (cover : ∀ x : X, ∃ j, x ∈ U j)
    (ℓ : ℕ) (b L : (Sℂ ⟶ X) → ℝ) (j : κ) (y : OverPoint s)
    (hb : AmbientSmoothGerm w y (b ∘ Subtype.val))
    (hS : AmbientSmoothGerm w y (cartierFrameWeight U d cover L j ∘ Subtype.val)) :
    AmbientSmoothGerm w y (cartierFrameWeight U d cover (gaugeLength ℓ b L) j ∘ Subtype.val) := by
  obtain ⟨m, C, P, hc, hp, he⟩ := hb
  obtain ⟨n, D, Q, hd, hq, hf⟩ := hS
  obtain ⟨F, hF, hr⟩ := ambient_lift_pi (y := y) C D fun i => hc.2 _ (hd.1 i)
  rw [hr.self_of_nhds] at hq
  refine ⟨m, C, fun z => Real.exp (-(ℓ : ℝ) * P z / 2) * Q (F z), hc, ?_, ?_⟩
  · filter_upwards [hp, hF.eventually (by simp), hF.continuousAt.eventually hq] with z hz ha hQ
    have h : ContDiffAt ℝ ∞ (fun _ : Fin m → ℂ => -(ℓ : ℝ)) z := contDiffAt_const
    exact ((h.mul hz).div_const 2).exp.mul (hQ.comp z ((ha.of_le le_top).restrict_scalars ℝ))
  filter_upwards [he, hf, hr] with t ht hu hv
  rw [← hv, hu, ht]
  exact (cartierFrameWeight_gauge U d cover ℓ b L j t.val).symm

end Frames

/-- A single bound is valid on the whole projective space of points of
the variety, including its singular locus. -/
theorem ambient_bound {Y β : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [Fintype β] [DecidableEq β] {w : Y → β → ℂ} (hw : RatioPatches w)
    (p : Y → ℝ) (hp : ∀ y, AmbientSmoothGerm w y p) : ∃ K, ∀ y, |p y| ≤ K := by
  have h : Continuous p := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨m, C, P, hc, hs, he⟩ := hp y
    have hC : ContinuousAt C y := by
      apply continuousAt_pi.mpr
      intro i
      obtain ⟨a, ha, H, hH, hr⟩ := hc.1 i
      have h := hH.continuousAt.comp (f := fun t => affineRatios a (w t))
        (ratio_continuousAt hw ha)
      exact h.congr_of_eventuallyEq hr
    refine (hs.self_of_nhds.continuousAt.comp hC).congr_of_eventuallyEq ?_
    filter_upwards [he] with t ht
    exact ht.symm
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨K, fun y => by simpa only [Real.norm_eq_abs] using hK y (mem_univ _)⟩

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (grading n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

variable {n : ℕ} {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace V] [ChartedSpace E V]

/-- On the regular locus every normalized coordinate is the evaluation
of a regular section. Include the denominator coordinate in this map. -/
private theorem gauge_coordinates (i : X ⟶ Proj (grading n))
    (r : V → (Sℂ ⟶ X)) (hc : nativeDiscPointCompatible n i E r)
    (a : Fin (n + 1)) (v : V)
    (hv : i (r v (IsLocalRing.closedPoint ℂ)) ∈ Proj.basicOpen (grading n) (MvPolynomial.X a)) :
    let m := fun t => r t (IsLocalRing.closedPoint ℂ)
    let ε := fun t => nativeDiscPointEvaluation (r t)
    let H := MvPolynomial.isHomogeneous_X ℂ (σ := Fin (n + 1))
    let Z := fun t l => nativeDiscPatchEval (grading n) i m ε (MvPolynomial.X a)
      (Away.isLocalizationElem (𝒜 := grading n) (H a) (H l)) t
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ Z v := by
  intro m ε H Z
  let U := Proj.basicOpen (grading n) (MvPolynomial.X a)
  have hz : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, Fin (n + 1) → ℂ) ∞ Z v := by
    apply contMDiffAt_pi_space.mpr
    intro l
    let c := Away.isLocalizationElem (𝒜 := grading n) (H a) (H l)
    apply hc.1.2 (i ⁻¹ᵁ U) _ hv (i.app U (Proj.awayToSection (grading n) (MvPolynomial.X a) c))
    filter_upwards with t ht
    change nativeDiscPatchEval (grading n) i m ε (MvPolynomial.X a) c t = _
    rw [nativeDiscPatchEval, dite_eq_left (show i (m t) ∈ U from ht)]
  rw [contMDiffAt_iff] at hz ⊢
  refine ⟨hz.1, ?_⟩
  simpa only [mfld_simps] using hz.2.restrict_scalars ℝ

/-- Restrict the ambient gauge to the given smooth locus. The projective
representatives need not themselves vary continuously. -/
theorem gauge_restriction (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (i : X ⟶ Proj (grading n)) (hi : i ≫ baseℂ n = s)
    (f : OverPoint s → Projectivization ℂ (Fin (n + 1) → ℂ))
    (hl : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (n + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    (hw : RatioPatches (fun y => (f y).rep)) (r : V → (Sℂ ⟶ X))
    (hr : ∀ v, r v ≫ s = 𝟙 _) (hc : nativeDiscPointCompatible n i E r)
    (b : (Sℂ ⟶ X) → ℝ)
    (hb : ∀ y, AmbientSmoothGerm (fun a => (f a).rep) y (b ∘ Subtype.val)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (b ∘ r) := by
  intro v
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
  obtain ⟨P, hp⟩ := smooth_in_full_chart hw (y := q v) (b := a) ha (hb (q v))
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

end MMPCheck

end
