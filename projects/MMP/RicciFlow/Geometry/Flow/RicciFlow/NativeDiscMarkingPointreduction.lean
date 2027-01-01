/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlocusinput
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointordinary
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlift
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPoints
import Mathlib.Topology.Maps.Proper.Basic

/-! # Reducing the incoming marking inputs by evaluation of regular functions -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter
open scoped Topology
namespace DifferentialGeometry.PDE.RicciFlow

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

/-- Only the absence of a separation on fibers containing two distinct complex points.
No surjectivity or continuity is included. -/
def nativeDiscPointExceptionalInput
    (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s)) : Prop :=
  ∀ {M X : Scheme.{0}} [IsIntegral M] [IsIntegral X]
    (sM : M ⟶ Sℂ) (sX : X ⟶ Sℂ) (p : M ⟶ X) (h : p ≫ sX = sM),
    (∃ (r : ℕ) (j : M ⟶ Proj (gradeℂ r)), IsClosedImmersion j ∧ j ≫ baseℂ r = sM) →
    (∃ (d : ℕ) (i : X ⟶ Proj (gradeℂ d)), IsClosedImmersion i ∧ i ≫ baseℂ d = sX) →
    (∃ (r : ℕ) (k : M ⟶ pullback (baseℂ r) sX),
      IsClosedImmersion k ∧ k ≫ pullback.snd (baseℂ r) sX = p) →
    nativeDiscPointBirational p →
    (∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) →
    letI := τ sM
    let F := fun y : ptsℂ sM => (⟨y.val ≫ p, by
      rw [Category.assoc, h, y.property]⟩ : ptsℂ sX)
    ∀ x, (F ⁻¹' {x}).Nontrivial → IsPreconnected (F ⁻¹' {x})

/-- Projective ratio charts suffice for local evaluations, even on singular spaces.
For a topology family realizing the projective loci, the old marking input is equivalent
to preconnectedness on nonsingleton fibers under the same algebraic hypotheses. -/
def nativeDiscMarkingPointreductionContract : Prop :=
  (∀ {M : Scheme.{0}} (n : ℕ) (j : M ⟶ Proj (gradeℂ n)) [IsClosedImmersion j]
    {Y : Type*} [TopologicalSpace Y] (q : Y → (Sℂ ⟶ M)),
    (∀ y, q y ≫ j ≫ baseℂ n = 𝟙 _) →
    nativeDiscPointRatioEmbedding n j q →
    nativeDiscLocalValues (fun y => q y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (q y))) ∧
  ∀ (τ : ∀ {Z : Scheme.{0}} (s : Z ⟶ Sℂ), TopologicalSpace (ptsℂ s))
    (L : ∀ n : ℕ, Set (MvPolynomial (Fin (n + 1)) ℂ) →
      Set (Projectivization ℂ (Fin (n + 1) → ℂ))),
    nativeDiscPointLocusInput τ L →
    (nativeDiscPointFiberInput τ ↔ nativeDiscPointExceptionalInput τ)

open private patch_coordinates from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointregopen
open private polynomial_smooth from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPieceIdeal
open private lift_transition lift_closed lift_common from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlift

variable {X : Scheme.{0}} {Y : Type*} [TopologicalSpace Y]

-- The continuous version of the regular-section argument also applies on singular charts.
private lemma continuous_section_germ (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    [∀ y, IsLocalHom (ε y)] (p : Y) (U : X.Opens) (hu : IsAffineOpen U)
    (hm : ∀ᶠ y in 𝓝 p, m y ∈ U)
    (hr : ∀ a : Γ(X, U), ∃ f : Y → ℂ, ContinuousAt f p ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ U, f y = ε y (X.presheaf.germ U (m y) hy a))
    (V : X.Opens) (hp : m p ∈ V) :
    (∀ᶠ y in 𝓝 p, m y ∈ V) ∧ ∀ a : Γ(X, V), ∀ f : Y → ℂ,
      (∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V, f y = ε y (X.presheaf.germ V (m y) hy a)) →
      ContinuousAt f p := by
  obtain ⟨d, hsub, hdx⟩ := hu.exists_basicOpen_le (⟨m p, hp⟩ : V) hm.self_of_nhds
  obtain ⟨D, hD, he⟩ := hr d
  have hit (y) (hy : m y ∈ U) (he' : D y = ε y (X.presheaf.germ U (m y) hy d)) :
      D y ≠ 0 ↔ m y ∈ X.basicOpen d := by
    rw [he', ← isUnit_iff_ne_zero, isUnit_map_iff, X.mem_basicOpen d _ hy]
  have hn := (hit p hm.self_of_nhds (he.self_of_nhds _)).mpr hdx
  have hd : ∀ᶠ y in 𝓝 p, D y ≠ 0 := hD.eventually (eventually_ne_nhds hn)
  have hnear : ∀ᶠ y in 𝓝 p, m y ∈ X.basicOpen d := by
    filter_upwards [hm, he, hd] with y hy he' hh
    exact (hit y hy (he' hy)).mp hh
  refine ⟨hnear.mono fun _ hy => hsub hy, ?_⟩
  intro a f hf
  have := hu.isLocalization_basicOpen d
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj d (X.presheaf.map (homOfLE hsub).op a)
  obtain ⟨G, hG, hg⟩ := hr b
  apply (hG.div (hD.pow n) (pow_ne_zero n hn)).congr_of_eventuallyEq
  filter_upwards [hnear, hf, hg, he, hd] with y hy h₁ h₂ h₃ h₄
  rw [Pi.div_apply, Pi.pow_apply, eq_div_iff (pow_ne_zero n h₄), h₁ (hsub hy),
    h₂ (X.basicOpen_le d hy), h₃ (X.basicOpen_le d hy)]
  have eq := congrArg (X.presheaf.germ (X.basicOpen d) (m y) hy) hb
  change X.presheaf.germ (X.basicOpen d) (m y) hy
      (X.presheaf.map (homOfLE hsub).op a *
        (X.presheaf.map (homOfLE (X.basicOpen_le d)).op d) ^ n) =
    X.presheaf.germ (X.basicOpen d) (m y) hy
      (X.presheaf.map (homOfLE (X.basicOpen_le d)).op b) at eq
  simp only [map_mul, map_pow, X.presheaf.germ_res_apply] at eq
  simpa only [map_mul, map_pow] using congrArg (ε y) eq

private lemma values_from_ratios (n : ℕ) (j : X ⟶ Proj (gradeℂ n)) [IsClosedImmersion j]
    (q : Y → (Sℂ ⟶ X)) (hs : ∀ y, q y ≫ j ≫ baseℂ n = 𝟙 _)
    (h : nativeDiscPointRatioEmbedding n j q) :
    nativeDiscLocalValues (fun y => q y (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (q y)) := by
  classical
  let m := fun y => q y (IsLocalRing.closedPoint ℂ)
  let ε := fun y => nativeDiscPointEvaluation (q y)
  have : ∀ y, IsLocalHom (ε y) := fun y => Scheme.isLocalHom_stalkClosedPointTo' (q y)
  let v : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.X
  let hv : ∀ a, v a ∈ gradeℂ n 1 := MvPolynomial.isHomogeneous_X ℂ
  let Z := fun b y a => nativeDiscPatchEval (gradeℂ n) j m ε (v b)
    (HomogeneousLocalization.Away.isLocalizationElem (hv b) (hv a)) y
  have H (V : X.Opens) (p : Y) (hp : m p ∈ V) :
      (∀ᶠ y in 𝓝 p, m y ∈ V) ∧ ∀ a : Γ(X, V), ∀ f : Y → ℂ,
        (∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V, f y = ε y (X.presheaf.germ V (m y) hy a)) →
        ContinuousAt f p := by
    obtain ⟨b, hb⟩ := (native_disc_proj_cover (gradeℂ n) v hv
      (native_disc_marking_pointgrading n).2.1).1 (j (m p))
    let W := Proj.basicOpen (gradeℂ n) (v b)
    let U := j ⁻¹ᵁ W
    let S := {y : Y | m y ∈ U}
    have hu : IsAffineOpen U := (Proj.isAffineOpen_basicOpen (gradeℂ n) (v b)
      (hv b) Nat.one_pos).preimage j
    have ho : IsOpen S := (h b).1
    have hc : ContinuousAt (Z b) p := by
      have hc' : ContinuousOn (Z b) S := continuousOn_iff_continuous_domRestrict.mpr
        (h b).2.continuous
      exact hc'.continuousAt (ho.mem_nhds hb)
    apply continuous_section_germ m ε p U hu (ho.eventually_mem hb) _ V hp
    intro a
    have hρ := patch_coordinates n j q hs b
    obtain ⟨P, rfl⟩ := hρ.1 a
    refine ⟨fun y => MvPolynomial.eval (Z b y) P,
      (polynomial_smooth P).continuous.continuousAt.comp hc, ?_⟩
    exact Eventually.of_forall fun y hy => (DFunLike.congr_fun (hρ.2 y hy) P).symm
  refine ⟨continuous_def.mpr (fun V hV => isOpen_iff_mem_nhds.mpr
    fun p hp => (H ⟨V, hV⟩ p hp).1), ?_⟩
  intro V p hp
  let t (y : Y) (hy : m y ∈ V) : Γ(X, V) →+* ℂ :=
    (ε y).comp (X.presheaf.germ V (m y) hy).hom
  let e (y : Y) := if hy : m y ∈ V then t y hy else t p hp
  have he (y) (hy : m y ∈ V) (a : Γ(X, V)) : e y a = ε y (X.presheaf.germ V (m y) hy a) := by
    rw [show e y = t y hy from dite_eq_left hy]
    rfl
  exact ⟨e, fun a => (H V p hp).2 a (fun y => e y a)
    (Eventually.of_forall fun y hy => he y hy a), he⟩

private lemma compact_target_test (s : X ⟶ Sℂ) [LocallyOfFiniteType s]
    [TopologicalSpace (ptsℂ s)] [CompactSpace (ptsℂ s)]
    (d : ℕ) (i : X ⟶ Proj (gradeℂ d)) [IsClosedImmersion i]
    (g : Y → ptsℂ s)
    (hg : nativeDiscLocalValues (fun y => (g y).val (IsLocalRing.closedPoint ℂ))
      (fun y => nativeDiscPointEvaluation (g y).val))
    (ht : nativeDiscLocalValues (fun x : ptsℂ s => x.val (IsLocalRing.closedPoint ℂ))
      (fun x => nativeDiscPointEvaluation x.val)) : Continuous g := by
  have c := native_disc_marking_pointgrading d
  have hc := lift_closed s (lift_common (gradeℂ d) i _ c.1 c.2.1)
    (fun y => (g y).val) (fun x : ptsℂ s => x.val)
    (fun y => (g y).property) (fun x => x.property) hg ht
  apply continuous_of_isClosed_graph
  have eq : g.graph = {z : Y × ptsℂ s | (g z.1).val = z.2.val} :=
    Set.ext fun _ => Subtype.ext_iff
  rw [eq]
  exact hc

private lemma point_onto {M : Scheme.{0}} [IsIntegral M] [IsIntegral X]
    (s : X ⟶ Sℂ) [IsProper s] (p : M ⟶ X) [IsProper p]
    (hb : nativeDiscPointBirational p) :
    Function.Surjective (fun y : ptsℂ (p ≫ s) => (⟨y.val ≫ p, by
      rw [Category.assoc, y.property]⟩ : ptsℂ s)) := by
  obtain ⟨V, hV, hi⟩ :=
    ((native_disc_marking_pointbirational p).2.1 (inferInstance : IsSeparated p)).2.mp hb
  have hu : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, by simp⟩⟩
  let R := fun u : M ⟶ X =>
    Function.Surjective (fun y : ptsℂ (u ≫ s) => (⟨y.val ≫ u, by
      rw [Category.assoc, y.property]⟩ : ptsℂ s))
  change R p
  suffices h : R (p ≫ 𝟙 X) by rwa [Category.comp_id] at h
  exact (native_disc_marking_points p (𝟙 X) V ⊤ hV hi hu inferInstance
    (fun y : ptsℂ ((p ≫ 𝟙 X) ≫ s) => y.val (IsLocalRing.closedPoint ℂ)) s
    (Equiv.refl _) (Equiv.refl _) (fun _ => rfl)).1

/-- The projective inputs already control evaluation along the marking. Use the
closed graph over the compact target before invoking birationality. On a
birational map, the existing surjectivity theorem supplies actual points. -/
theorem native_disc_marking_pointreduction : nativeDiscMarkingPointreductionContract := by
  constructor
  · intro M n j _ Z _ q hs h
    exact values_from_ratios n j q hs h
  intro τ L hl
  constructor
  · intro hf M X _ _ sM sX p h hm hx hk hb hn F x _
    exact ((hf sM sX p h hm hx).2 hk hb hn x).isPreconnected
  intro he M X _ _ sM sX p h hm hx
  subst sM
  let := τ (p ≫ sX)
  let := τ sX
  obtain ⟨r, j, hj, hs⟩ := hm
  obtain ⟨d, i, hi, ht⟩ := hx
  have := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper sX := by rw [← ht]; infer_instance
  have hp := ((native_disc_marking_pointgrading r).2.2.2.2.2 j p sX hs).2.1
  constructor
  · have hv {Z : Scheme.{0}} (s : Z ⟶ Sℂ) (n : ℕ)
        (k : Z ⟶ Proj (gradeℂ n)) [IsClosedImmersion k] (hk : k ≫ baseℂ n = s) :
        letI := τ s
        nativeDiscLocalValues (fun x : ptsℂ s => x.val (IsLocalRing.closedPoint ℂ))
          (fun x => nativeDiscPointEvaluation x.val) := by
      let := τ s
      have hx (x : ptsℂ s) : x.val ≫ k ≫ baseℂ n = 𝟙 _ := by rw [hk]; exact x.property
      have hline := (native_disc_marking_pointlocusinput τ L hl s n k hk).2.2
      exact values_from_ratios n k _ hx (native_disc_marking_pointlines n k _ hx hline)
    have := (native_disc_marking_pointlocusinput τ L hl sX d i ht).2.1
    exact compact_target_test sX d i _
      (lift_transition p _ (hv (p ≫ sX) r j hs)) (hv sX d i ht)
  · intro hk hb hn x
    refine ⟨point_onto sX p hb x, ?_⟩
    let F := fun y : ptsℂ (p ≫ sX) => (⟨y.val ≫ p, by
      rw [Category.assoc, y.property]⟩ : ptsℂ sX)
    by_cases hnt : (F ⁻¹' {x}).Nontrivial
    · exact he (p ≫ sX) sX p rfl ⟨r, j, hj, hs⟩ ⟨d, i, hi, ht⟩ hk hb hn x hnt
    · exact (Set.not_nontrivial_iff.mp hnt).isPreconnected

end DifferentialGeometry.PDE.RicciFlow
end
