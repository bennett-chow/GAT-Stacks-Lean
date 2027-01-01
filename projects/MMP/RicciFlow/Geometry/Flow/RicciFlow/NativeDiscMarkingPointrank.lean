/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpatch

/-! # Resolution coordinates from the rank at each center -/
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

/-- A local expression of a resolution chart in terms of values
of finitely many regular functions on one scheme neighborhood. -/
def nativeDiscPointParameters {X : Scheme.{0}} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {Y : Type*} [TopologicalSpace Y]
    (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    (c : OpenPartialHomeomorph Y F) (z : F) : Prop :=
  ∃ (V : X.Opens) (hV : m (c.symm z) ∈ V)
    (d : ℕ) (u : Fin d → Γ(X, V)) (G : (Fin d → ℂ) → F),
    let t := fun y => c.symm y
    let ξ := fun y (hy : m (t y) ∈ V) l =>
      ε (t y) (X.presheaf.germ V (m (t y)) hy (u l))
    DifferentiableAt ℂ G (ξ z hV) ∧
      ∀ᶠ y in 𝓝 z, ∀ hy : m (t y) ∈ V, G (ξ y hy) = y

/-- Rank in one standard projective patch per center is equivalent
to the old coordinate condition there. It also gives the coordinate
condition throughout every other complex chart. -/
def nativeDiscMarkingPointrankContract : Prop :=
  ∀ {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] {X : Scheme.{0}} [IsIntegral X]
    (i : X ⟶ Proj 𝒜) [IsClosedImmersion i] {l : ℕ}
    (v : Fin l → A) (hv : ∀ b, v b ∈ 𝒜 1),
    Algebra.adjoin (𝒜 0) (Set.range v) = ⊤ →
    ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
      {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
      (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ) [∀ y, IsLocalHom (ε y)]
      (c : Y → OpenPartialHomeomorph Y F) (k : Y → Fin l),
      (∀ p, c p ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y ∧ p ∈ (c p).source) →
      (∀ p, nativeDiscRegularPatch 𝒜 i v hv (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (c p p) (k p)) →
      let Z := fun p z j => nativeDiscPatchEval 𝒜 i (m ∘ (c p).symm)
        (fun y => ε ((c p).symm y)) (v (k p))
        (Away.isLocalizationElem (hv (k p)) (hv j)) z
      let R := ∀ p, Function.Injective (fderiv ℂ (Z p) (c p p))
      (R ↔ ∀ p, nativeDiscPointParameters m ε (c p) (c p p)) ∧
      (R → ∀ b : OpenPartialHomeomorph Y F, b ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y →
        ∀ z ∈ b.target, nativeDiscPointParameters m ε b z)

variable {X : Scheme.{0}} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]

private lemma rank_inverse [FiniteDimensional ℂ F] {l : ℕ} (Z : F → Fin l → ℂ) (x : F)
    (hs : ContDiffAt ℂ ∞ Z x) (hr : Function.Injective (fderiv ℂ Z x)) :
    ∃ G : (Fin l → ℂ) → F, DifferentiableAt ℂ G (Z x) ∧ G ∘ Z =ᶠ[𝓝 x] id := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨L, hL⟩ := (fderiv ℂ Z x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hr)
  let A := L.toContinuousLinearMap
  let H := A ∘ Z
  have hH : ContDiffAt ℂ ∞ H x := A.contDiff.contDiffAt.comp x hs
  have hD : HasFDerivAt H ((ContinuousLinearEquiv.refl ℂ F) : F →L[ℂ] F) x := by
    have h := A.hasFDerivAt.comp x (hs.differentiableAt (by simp)).hasFDerivAt
    have hid : A.comp (fderiv ℂ Z x) = (ContinuousLinearEquiv.refl ℂ F : F →L[ℂ] F) :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hL v
    rw [hid] at h
    exact h
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hH.toOpenPartialHomeomorph H hD hn
  have he : x ∈ e.source := hH.mem_toOpenPartialHomeomorph_source hD hn
  have hi : ContDiffAt ℂ ∞ e.symm (H x) := hH.to_localInverse hD hn
  refine ⟨e.symm ∘ A, (hi.differentiableAt (by simp)).comp (Z x) A.differentiableAt, ?_⟩
  exact (e.open_source.eventually_mem he).mono fun _ hy => e.left_inv hy

private lemma rank_move (m : Y → X) (ε : ∀ y, X.presheaf.stalk (m y) →+* ℂ)
    (b c : OpenPartialHomeomorph Y F) (z : F)
    (hb : b ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y) (hz : z ∈ b.target)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y) (hp : b.symm z ∈ c.source)
    (hr : nativeDiscPointParameters m ε c (c (b.symm z))) :
    nativeDiscPointParameters m ε b z := by
  let p := b.symm z
  obtain ⟨V, hV, d, u, G, hG, he⟩ := hr
  have hx : c.symm (c p) = p := c.left_inv hp
  have hm : m (b.symm z) ∈ V := by rw [← show c.symm (c p) = b.symm z from hx]; exact hV
  let T := b ∘ c.symm
  have hT : ContDiffAt ℂ ∞ T (c p) := by
    have h₁ := contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hp)
    have h₂ := contMDiffAt_of_mem_maximalAtlas hb (b.map_target hz)
    apply contMDiffAt_iff_contDiffAt.mp
    apply ContMDiffAt.comp _ _ h₁
    rwa [hx]
  let W := fun y (hy : m y ∈ V) l => ε y (X.presheaf.germ V (m y) hy (u l))
  have hW (y : Y) (hy : y ∈ c.source) (hy' : m y ∈ V)
      (h : m (c.symm (c y)) ∈ V) : W (c.symm (c y)) h = W y hy' := by
    exact congrArg (fun s : {a | m a ∈ V} => W s.val s.property)
      (show (⟨c.symm (c y), h⟩ : {a | m a ∈ V}) = ⟨y, hy'⟩ from Subtype.ext (c.left_inv hy))
  have hG' : DifferentiableAt ℂ G (W p hm) :=
    (hW p hp hm hV) ▸ (show DifferentiableAt ℂ G (W (c.symm (c p)) hV) from hG)
  have h₀ : G (W p hm) = c p := (congrArg G (hW p hp hm hV).symm).trans
    (he.self_of_nhds hV)
  refine ⟨V, hm, d, u, T ∘ G, DifferentiableAt.comp _ ?_ hG', ?_⟩
  · rw [h₀]
    exact hT.differentiableAt (by simp)
  have ht : ContinuousAt (c ∘ b.symm) z := (c.continuousAt hp).comp (b.continuousAt_symm hz)
  filter_upwards [ht.eventually he, b.open_target.mem_nhds hz,
    (b.continuousAt_symm hz).eventually (c.open_source.eventually_mem hp)] with y hy hy' hy''
  intro hv
  have hh : m (c.symm (c (b.symm y))) ∈ V := by rw [c.left_inv hy'']; exact hv
  have h : G (W (b.symm y) hv) = c (b.symm y) :=
    (congrArg G (hW (b.symm y) hy'' hv hh).symm).trans (hy hh)
  change b (c.symm (G (W (b.symm y) hv))) = y
  rw [h, c.left_inv hy'', b.right_inv hy']

/-- Split the differential at the center and take an ordinary
local inverse. The reverse implication differentiates the coordinate
left inverse obtained by lifting regular functions. -/
theorem native_disc_marking_pointrank : nativeDiscMarkingPointrankContract := by
  intro σ A _ _ _ 𝒜 _ X _ i _ l v hv ha F _ _ _ Y _ _ m ε _ c k hc hw Z R
  have hs (p) : ContDiffAt ℂ ∞ (Z p) (c p p) := contDiffAt_pi.mpr (hw p).2.2
  have hforward (h : R) (p) : nativeDiscPointParameters m ε (c p) (c p p) := by
    let V := Proj.basicOpen 𝒜 (v (k p))
    let U := i ⁻¹ᵁ V
    let u := fun j => i.app V (Proj.awayToSection 𝒜 (v (k p))
      (Away.isLocalizationElem (hv (k p)) (hv j)))
    have hp : m ((c p).symm (c p p)) ∈ U := (hw p).1.self_of_nhds
    obtain ⟨G, hG, hg⟩ := rank_inverse (Z p) (c p p) (hs p) (h p)
    have he (y) (hy : m ((c p).symm y) ∈ U) :
        (fun j => ε ((c p).symm y) (X.presheaf.germ U (m ((c p).symm y)) hy (u j))) =
          Z p y := by
      funext j
      have hmem : i ((m ∘ (c p).symm) y) ∈ Proj.basicOpen 𝒜 (v (k p)) := hy
      unfold Z nativeDiscPatchEval
      rw [dite_eq_left hmem]
      rfl
    refine ⟨U, hp, l, u, G, ?_, ?_⟩
    · rw [← he _ hp] at hG
      exact hG
    filter_upwards [hg] with y hy
    exact fun hy' => (congrArg G (he _ hy')).trans hy
  refine ⟨⟨hforward, ?_⟩, ?_⟩
  · intro h p
    have hm := native_disc_marking_pointsections 𝒜 i v hv ha F m ε fun y =>
      ⟨c y, k y, (hc y).1, (hc y).2, hw y⟩
    obtain ⟨U, hu, n, u, G, hG, hg⟩ := h p
    have hx := (c p).map_source (hc p).2
    obtain ⟨L, hL, he⟩ := native_disc_regular_coordinates 𝒜 i v hv ha (m ∘ (c p).symm)
      (fun t => ε ((c p).symm t)) (c p p) (k p)
      (hm.1.1.continuousAt.comp ((c p).continuousAt_symm hx)) (hw p) U hu n u G hG hg
    have hl : DifferentiableAt ℂ L (Z p (c p p)) := hL
    have hd : fderiv ℂ (L ∘ Z p) (c p p) = fderiv ℂ id (c p p) := he.fderiv_eq
    rw [fderiv_comp _ hl ((hs p).differentiableAt (by simp)), fderiv_id] at hd
    have hi : Function.LeftInverse (fderiv ℂ L (Z p (c p p))) (fderiv ℂ (Z p) (c p p)) :=
      fun u => DFunLike.congr_fun hd u
    exact hi.injective
  intro h b hb z hz
  exact rank_move m ε b (c (b.symm z)) z hb hz (hc _).1 (hc _).2 (hforward h _)

end DifferentialGeometry.PDE.RicciFlow
end
