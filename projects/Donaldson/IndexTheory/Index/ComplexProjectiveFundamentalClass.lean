import IndexTheory.Index.ComplexProjectiveHomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Linter

/-!
# The integral fundamental class of complex projective space

Every generator of the actual top integral homology `H_{2m}(CP m) ≅ ℤ` restricts to a
generator of the local homology `H_{2m}(CP m, CP m ∖ {y})` at EVERY point `y`. It is thus
a fundamental class in the sense of the original Donaldson target (local generator at
every point), and the fundamental classes of `CP m` are exactly the two generators.

At the center of the top cell this follows from the top-degree absolute-to-relative
bijection and the pinned punctured-neighborhood quasi-isomorphism of the cell
attachment. Linear transvections act transitively on projective space by
homeomorphisms, which moves the center to any point. The same holds for the actual
reducible link `CircleQuotient K`.

No cohomology class, cap product or hyperplane recurrence is asserted here.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ComplexProjectiveFundamentalClass
open Topology Set CategoryTheory DifferentialGeometry.Topology DifferentialGeometry.ProjectiveSpace
open Convexity.StdSimplex DifferentialGeometry.Simplex
open IndexTheory.Donaldson IndexTheory.Donaldson.ComplexProjectiveLink
open IndexTheory.Index.ComplexProjectiveDiskAttachment IndexTheory.Index.ComplexProjectiveCellHomology
open IndexTheory.Index.ComplexProjectiveHomology

section Transitive
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A functional equal to one at `v` and nonzero at `w`, for nonzero `v` and `w`. -/
theorem exists_dual_eq_one_ne_zero {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ f : Module.Dual ℂ V, f v = 1 ∧ f w ≠ 0 := by
  obtain ⟨f₁, hf₁⟩ : ∃ f : Module.Dual ℂ V, f v ≠ 0 := by
    by_contra h
    push Not at h
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).mp h)
  have hg : ((f₁ v)⁻¹ • f₁) v = 1 := by
    rw [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hf₁]
  by_cases hw1 : ((f₁ v)⁻¹ • f₁) w = 0
  · have hnot : w ∉ ℂ ∙ v := by
      intro hmem
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem
      rw [map_smul, hg, smul_eq_mul, mul_one] at hw1
      exact hw (by rw [hw1, zero_smul])
    obtain ⟨f₂, hf₂w, hf₂p⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hf₂v : f₂ v = 0 := by
      have : f₂ v ∈ (ℂ ∙ v).map f₂ := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v)
      rw [hf₂p] at this
      exact (Submodule.mem_bot ℂ).mp this
    refine ⟨(f₁ v)⁻¹ • f₁ + f₂, ?_, ?_⟩
    · rw [LinearMap.add_apply, hg, hf₂v, add_zero]
    · rw [LinearMap.add_apply, hw1, zero_add]
      exact hf₂w
  · exact ⟨_, hg, hw1⟩

/-- The transvection `x ↦ x + f x • (w - v)`; it sends `v` to `w` when `f v = 1`. -/
def transvection (f : Module.Dual ℂ V) (v w : V) (hv : f v = 1) (hw : f w ≠ 0) :
    V ≃ₗ[ℂ] V where
  toFun x := x + f x • (w - v)
  invFun y := y - (f y / f w) • (w - v)
  map_add' x y := by rw [map_add, add_smul]; abel
  map_smul' c x := by rw [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply, smul_add]
  left_inv x := by
    have h1 : f (x + f x • (w - v)) = f x * f w := by
      rw [map_add, map_smul, map_sub, hv, smul_eq_mul]; ring
    change x + f x • (w - v) - (f (x + f x • (w - v)) / f w) • (w - v) = x
    rw [h1, mul_div_cancel_right₀ _ hw]
    abel
  right_inv y := by
    have h2 : f (y - (f y / f w) • (w - v)) = f y / f w := by
      rw [map_sub, map_smul, map_sub, hv, smul_eq_mul]
      field_simp
      ring
    change y - (f y / f w) • (w - v) + f (y - (f y / f w) • (w - v)) • (w - v) = y
    rw [h2]
    abel

theorem transvection_apply_self (f : Module.Dual ℂ V) (v w : V) (hv : f v = 1) (hw : f w ≠ 0) :
    transvection f v w hv hw v = w := by
  change v + f v • (w - v) = w
  rw [hv, one_smul]
  abel

end Transitive

/-- Linear automorphisms act transitively on finite-dimensional complex projective space. -/
theorem exists_homeomorphMap_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (p q : Projectivization ℂ V) :
    ∃ e : V ≃L[ℂ] V, homeomorphMap e p = q := by
  induction p using Projectivization.ind with
  | h v hv =>
    induction q using Projectivization.ind with
    | h w hw =>
      obtain ⟨f, hfv, hfw⟩ := exists_dual_eq_one_ne_zero hv hw
      refine ⟨(transvection f v w hfv hfw).toContinuousLinearEquiv, ?_⟩
      rw [homeomorphMap_mk]
      congr 1
      exact transvection_apply_self f v w hfv hfw

section LocalGenerator
universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- `c` restricts to a generator of local homology at `x`. -/
def IsLocalGenerator (n : ℕ) (c : integralSingularHomology n X) (x : X) : Prop :=
  Function.Bijective (fun z : ℤ => z • integralAbsoluteToRelative n ({x}ᶜ : Set X) c)

/-- Homeomorphisms transport local generators. -/
theorem isLocalGenerator_map_homeomorph (n : ℕ) (e : X ≃ₜ Y) {c : integralSingularHomology n X}
    {x : X} (hc : IsLocalGenerator n c x) :
    IsLocalGenerator n (integralSingularHomologyMap n e c) (e x) := by
  have hmaps : MapsTo e ({x}ᶜ : Set X) ({e x}ᶜ : Set Y) := fun _ hy => e.injective.ne hy
  have hmaps' : MapsTo e.symm ({e x}ᶜ : Set Y) ({x}ᶜ : Set X) := fun y hy h => hy (by
    rw [← h]; simp)
  have hnat := LinearMap.congr_fun (integralAbsoluteToRelative_natural n (e : C(X, Y)) hmaps) c
  simp only [LinearMap.comp_apply] at hnat
  let T := (integralRelativeHomologyHomeomorphIso n e _ _ hmaps hmaps').toLinearEquiv
  have hT : ∀ r, T r = integralRelativeHomologyMap n (e : C(X, Y)) hmaps r := fun _ => rfl
  unfold IsLocalGenerator
  rw [hnat]
  simpa only [Function.comp_def, ← hT, map_zsmul] using T.bijective.comp hc

end LocalGenerator

section TopCell
variable (m : ℕ)

local notation "Eₘ" => (Fin (m + 1) → ℂ)

/-- The center of the attached top cell. -/
def cellCenter : Projectivization ℂ (Eₘ × ℂ) :=
  (simplexCellMap Eₘ) coordinateBarycenter

/-- In the top degree, absolute homology maps bijectively to local homology at the
center of the top cell. -/
theorem absoluteToRelative_cellCenter_bijective :
    Function.Bijective (integralAbsoluteToRelative (2 * m + 1 + 1)
      ({cellCenter m}ᶜ : Set (Projectivization ℂ (Eₘ × ℂ)))) := by
  have h := simplexAttachment_isPushout Eₘ
  have hq := Attachment.quasiIso_neighborhoodRelativeChainMap integralSingularCoefficients h
  let iso := isoOfQuasiIsoAt (Attachment.neighborhoodRelativeChainMap integralSingularCoefficients h)
    (2 * m + 1 + 1)
  have hcomp : integralAbsoluteToRelative (2 * m + 1 + 1)
      ({cellCenter m}ᶜ : Set (Projectivization ℂ (Eₘ × ℂ))) =
      iso.hom.hom.comp (integralAbsoluteToRelative (2 * m + 1 + 1)
        (Set.range (hyperplaneMap Eₘ))) := by
    have hp := DifferentialGeometry.Homology.relativeProjection_chainMap integralSingularCoefficients
      (𝟙 (TopCat.of (Projectivization ℂ (Eₘ × ℂ)))) (Attachment.mapsTo_range_inr_neighborhood h)
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at hp
    have h2 := congrArg (fun k => HomologicalComplex.homologyMap k (2 * m + 1 + 1)) hp
    simp only [HomologicalComplex.homologyMap_comp] at h2
    have h3 := congrArg ModuleCat.Hom.hom h2
    rw [ModuleCat.hom_comp] at h3
    rw [isoOfQuasiIsoAt_hom]
    exact h3.symm
  rw [hcomp]
  exact iso.toLinearEquiv.bijective.comp (absoluteToRelative_top_bijective m)

/-- Every generator of the top homology of `ℙ(ℂ^{m+1} × ℂ)` is a local generator at
every point. -/
theorem isLocalGenerator_of_generator {c : integralSingularHomology (2 * m + 1 + 1)
      (Projectivization ℂ (Eₘ × ℂ))} (hc : Function.Bijective (fun z : ℤ => z • c))
    (y : Projectivization ℂ (Eₘ × ℂ)) : IsLocalGenerator (2 * m + 1 + 1) c y := by
  obtain ⟨e, he⟩ := exists_homeomorphMap_eq (cellCenter m) y
  let g := homeomorphMap e
  let G := homologyEquivOfHomeomorph (2 * m + 1 + 1) g
  have hb : IsLocalGenerator (2 * m + 1 + 1) (G.symm c) (cellCenter m) := by
    unfold IsLocalGenerator
    simpa only [Function.comp_def, map_zsmul] using
      (absoluteToRelative_cellCenter_bijective m).comp (G.symm.bijective.comp hc)
  have := isLocalGenerator_map_homeomorph (2 * m + 1 + 1) g hb
  rwa [show integralSingularHomologyMap (2 * m + 1 + 1) g (G.symm c) = G (G.symm c) from rfl,
    LinearEquiv.apply_symm_apply, he] at this

end TopCell

/-- Every generator of the top integral homology of `CP m` is a fundamental class:
it restricts to a generator of local homology at every point. -/
theorem CP_isLocalGenerator_of_generator (m : ℕ) {c : integralSingularHomology (2 * m) (CP m)}
    (hc : Function.Bijective (fun z : ℤ => z • c)) (y : CP m) : IsLocalGenerator (2 * m) c y := by
  cases m with
  | zero =>
    have hy : ({y}ᶜ : Set (CP 0)) = ∅ := by
      ext q
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_not]
      exact (homeomorphMap (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ)).injective
        (Subsingleton.elim _ _)
    unfold IsLocalGenerator
    rw [hy]
    have hfun : (fun z : ℤ => z • integralAbsoluteToRelative (2 * 0) (∅ : Set (CP 0)) c) =
        (fun z : ℤ => integralAbsoluteToRelative 0 (∅ : Set (CP 0)) (z • c)) := by
      funext z
      rw [map_zsmul]
    rw [hfun]
    exact (integralAbsoluteToRelativeEmptyEquiv 0 (CP 0)).bijective.comp hc
  | succ m =>
    let φ := extensionHomeomorph m
    let Φ := homologyEquivOfHomeomorph (2 * m + 1 + 1) φ
    have hb : Function.Bijective (fun z : ℤ => z • Φ.symm c) := by
      simpa only [Function.comp_def, map_zsmul] using Φ.symm.bijective.comp hc
    have h := isLocalGenerator_map_homeomorph (2 * m + 1 + 1) φ
      (isLocalGenerator_of_generator m hb (φ.symm y))
    rwa [show integralSingularHomologyMap (2 * m + 1 + 1) φ (Φ.symm c) = Φ (Φ.symm c) from rfl,
      LinearEquiv.apply_symm_apply, Homeomorph.apply_symm_apply] at h

/-- `CP m` has an integral fundamental class: a generator of `H_{2m}` that is a local
generator at every point. -/
theorem exists_fundamentalClass_CP (m : ℕ) :
    ∃ c : integralSingularHomology (2 * m) (CP m),
      Function.Bijective (fun z : ℤ => z • c) ∧ ∀ y, IsLocalGenerator (2 * m) c y := by
  obtain ⟨c, hc⟩ := (homology_CP m).2
  exact ⟨c, hc, CP_isLocalGenerator_of_generator m hc⟩

/-- Two fundamental classes of `CP m` agree up to sign. -/
theorem fundamentalClass_CP_eq_or_eq_neg (m : ℕ) {c d : integralSingularHomology (2 * m) (CP m)}
    (hc : Function.Bijective (fun z : ℤ => z • c)) (hd : Function.Bijective (fun z : ℤ => z • d)) :
    d = c ∨ d = -c := by
  obtain ⟨k, hk⟩ := hc.2 d
  obtain ⟨l, hl⟩ := hd.2 c
  have hkl : (l * k) • c = (1 : ℤ) • c := by
    simp only at hk hl
    rw [mul_smul, hk, hl, one_smul]
  have h1 : l * k = 1 := hc.1 hkl
  simp only at hk
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact Or.inl (by rw [← hk, one_smul])
  · exact Or.inr (by rw [← hk]; simp)

end IndexTheory.Index.ComplexProjectiveFundamentalClass
#lint- only unusedArguments simpNF checkType synTaut
