/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgauge

/-! # Local sections on the given resolution -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

open scoped BoundedContinuousFunction

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

/-- The original local ring maps vary continuously. Every local
representative of a regular section is holomorphic at the point
where it represents that section. -/
def nativeDiscPointSections {X : Scheme.{0}} (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ) : Prop :=
  nativeDiscLocalValues m ε ∧
    ∀ (U : X.Opens) (p : Y), m p ∈ U → ∀ (a : Γ(X, U)) (f : Y → ℂ),
      (∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ U, f y = ε y (X.presheaf.germ U (m y) hy a)) →
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f p

/-- At each point it suffices to check the projective coordinates
of the resolution embedding in one complex chart. -/
def nativeDiscMarkingPointsectionsContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}}
    (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] {β : Type*} [Fintype β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F]
      {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
      (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)],
      (∀ p : Y, ∃ (c : OpenPartialHomeomorph Y F) (b : β),
        c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y ∧ p ∈ c.source ∧
        nativeDiscRegularPatch 𝒜 i v hv (m ∘ c.symm) (fun t => ε (c.symm t)) (c p) b) →
      nativeDiscPointSections F m ε

variable {X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]

private lemma section_patch {σ : Type*} {A : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] {β : Type*} [Finite β]
    (v : β → A) (hv : ∀ b, v b ∈ 𝒜 1) (ha : Algebra.adjoin (𝒜 0) (Set.range v) = ⊤)
    (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    (p : Y) (c : OpenPartialHomeomorph Y F) (b : β)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y) (hp : p ∈ c.source)
    (hr : nativeDiscRegularPatch 𝒜 i v hv (m ∘ c.symm) (fun t => ε (c.symm t)) (c p) b) :
    ∃ U : X.Opens, IsAffineOpen U ∧ (∀ᶠ y in 𝓝 p, m y ∈ U) ∧
      ∀ a : Γ(X, U), ∃ f : Y → ℂ, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f p ∧
        ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ U, f y = ε y (X.presheaf.germ U (m y) hy a) := by
  let : Fintype β := Fintype.ofFinite β
  let V := Proj.basicOpen 𝒜 (v b)
  have hV := Proj.isAffineOpen_basicOpen 𝒜 (v b) (hv b) Nat.one_pos
  refine ⟨i ⁻¹ᵁ V, hV.preimage i, ?_, ?_⟩
  · filter_upwards [c.open_source.mem_nhds hp, (c.continuousAt hp).eventually hr.1]
      with y hy ht
    change i (m y) ∈ Proj.basicOpen 𝒜 (v b)
    simpa only [Function.comp_apply, c.left_inv hy] using ht
  intro a
  obtain ⟨s, rfl⟩ := i.app_surjective V hV a
  obtain ⟨d, hd⟩ :=
    (Proj.basicOpenIsoAway 𝒜 (v b) (hv b) Nat.one_pos).commRingCatIsoToRingEquiv.surjective s
  change Proj.awayToSection 𝒜 (v b) d = s at hd
  let f := nativeDiscPatchEval 𝒜 i (m ∘ c.symm) (fun t => ε (c.symm t)) (v b) d
  have h : ContDiffAt ℂ ∞ f (c p) :=
    native_disc_pole_charts 𝒜 i v hv ha (m ∘ c.symm) (fun t => ε (c.symm t)) (c p) b hr d
  refine ⟨f ∘ c, (contMDiffAt_iff_contDiffAt.mpr h).comp p
    (contMDiffAt_of_mem_maximalAtlas hc hp), ?_⟩
  filter_upwards [c.open_source.mem_nhds hp] with y hy
  intro hmem
  have hi : i (m y) ∈ Proj.basicOpen 𝒜 (v b) := hmem
  change nativeDiscPatchEval 𝒜 i m ε (v b) d (c.symm (c y)) = _
  rw [c.left_inv hy, nativeDiscPatchEval, dite_eq_left hi, hd]

private lemma section_germ (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    [∀ y, IsLocalHom (ε y)] (p : Y) (U : X.Opens) (hu : IsAffineOpen U)
    (hm : ∀ᶠ y in 𝓝 p, m y ∈ U)
    (hr : ∀ a : Γ(X, U), ∃ f : Y → ℂ, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f p ∧
      ∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ U, f y = ε y (X.presheaf.germ U (m y) hy a))
    (V : X.Opens) (hp : m p ∈ V) :
    (∀ᶠ y in 𝓝 p, m y ∈ V) ∧ ∀ a : Γ(X, V), ∀ f : Y → ℂ,
      (∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V, f y = ε y (X.presheaf.germ V (m y) hy a)) →
      ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f p := by
  obtain ⟨d, hsub, hdx⟩ := hu.exists_basicOpen_le (⟨m p, hp⟩ : V) hm.self_of_nhds
  obtain ⟨D, hD, he⟩ := hr d
  have hit (y) (hy : m y ∈ U) (he' : D y = ε y (X.presheaf.germ U (m y) hy d)) :
      D y ≠ 0 ↔ m y ∈ X.basicOpen d := by
    rw [he', ← isUnit_iff_ne_zero, isUnit_map_iff, X.mem_basicOpen d _ hy]
  have hn := (hit p hm.self_of_nhds (he.self_of_nhds _)).mpr hdx
  have hd : ∀ᶠ y in 𝓝 p, D y ≠ 0 := hD.continuousAt.eventually (eventually_ne_nhds hn)
  have hnear : ∀ᶠ y in 𝓝 p, m y ∈ X.basicOpen d := by
    filter_upwards [hm, he, hd] with y hy he' hh
    exact (hit y hy (he' hy)).mp hh
  refine ⟨hnear.mono fun _ hy => hsub hy, ?_⟩
  intro a f hf
  have := hu.isLocalization_basicOpen d
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj d (X.presheaf.map (homOfLE hsub).op a)
  obtain ⟨G, hG, hg⟩ := hr b
  apply (hG.div₀ (hD.pow n) (pow_ne_zero n hn)).congr_of_eventuallyEq
  filter_upwards [hnear, hf, hg, he, hd] with y hy h₁ h₂ h₃ h₄
  rw [Pi.div_apply, eq_div_iff (pow_ne_zero n h₄), h₁ (hsub hy), h₂ (X.basicOpen_le d hy),
    h₃ (X.basicOpen_le d hy)]
  have eq := congrArg (X.presheaf.germ (X.basicOpen d) (m y) hy) hb
  change X.presheaf.germ (X.basicOpen d) (m y) hy
      (X.presheaf.map (homOfLE hsub).op a *
        (X.presheaf.map (homOfLE (X.basicOpen_le d)).op d) ^ n) =
    X.presheaf.germ (X.basicOpen d) (m y) hy
      (X.presheaf.map (homOfLE (X.basicOpen_le d)).op b) at eq
  simp only [map_mul, map_pow, X.presheaf.germ_res_apply] at eq
  simpa only [map_mul, map_pow] using congrArg (ε y) eq

/-- Detect an arbitrary open by a nonzero affine function. The
same nonvanishing denominator gives a smooth local quotient for
each regular section, so no continuity of the stalk family is needed. -/
theorem native_disc_marking_pointsections : nativeDiscMarkingPointsectionsContract := by
  classical
  intro σ A _ _ _ 𝒜 _ X i _ β _ v hv ha F _ _ Y _ _ m ε _ h
  have H (V : X.Opens) (p : Y) (hp : m p ∈ V) :
      (∀ᶠ y in 𝓝 p, m y ∈ V) ∧ ∀ a : Γ(X, V), ∀ f : Y → ℂ,
        (∀ᶠ y in 𝓝 p, ∀ hy : m y ∈ V, f y = ε y (X.presheaf.germ V (m y) hy a)) →
        ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ f p := by
    obtain ⟨c, b, hc, hp', hr⟩ := h p
    obtain ⟨U, hu, hm, hU⟩ := section_patch 𝒜 i v hv ha m ε p c b hc hp' hr
    exact section_germ m ε p U hu hm hU V hp
  refine ⟨⟨?_, ?_⟩, fun V p hp => (H V p hp).2⟩
  · apply continuous_def.mpr
    intro V hV
    exact isOpen_iff_mem_nhds.mpr fun p hp => (H ⟨V, hV⟩ p hp).1
  intro V p hp
  let t (y : Y) (hy : m y ∈ V) : Γ(X, V) →+* ℂ :=
    (ε y).comp (X.presheaf.germ V (m y) hy).hom
  let e (y : Y) := if hy : m y ∈ V then t y hy else t p hp
  have he (y) (hy : m y ∈ V) (a : Γ(X, V)) : e y a = ε y (X.presheaf.germ V (m y) hy a) := by
    rw [show e y = t y hy from dite_eq_left hy]
    rfl
  exact ⟨e, fun a => ((H V p hp).2 a (fun y => e y a)
    (Eventually.of_forall fun y hy => he y hy a)).continuousAt, he⟩

end DifferentialGeometry.PDE.RicciFlow
end
