import Continuation.DeterminantThom.Calibration.Primitivity.IntegralCoordinateSimplex
import Continuation.DeterminantThom.Calibration.IntegralModelSimplex
import Continuation.DeterminantThom.Calibration.Primitivity.SimplexLocalHomology

/-! Original integral model-simplex primitivity and positive Thom normalization. -/


noncomputable section
open CategoryTheory Set ContinuousMap
open DifferentialGeometry DifferentialGeometry.Topology Convexity.StdSimplex IndexTheory.DeRham
namespace IndexTheory.SpinCIndex.IntegralCoordinateModelComparison
open IntegralSingularRelativeSimplex IntegralCoordinateSimplex IntegralModelSimplex

private def tauHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun := tauMap n
  invFun x := ((n : ℝ) + 1)⁻¹ • (x + fun _ => 1)
  left_inv x := by
    ext i
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [tauMap, hn]
  right_inv x := by
    ext i
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    simp [tauMap, hn]
  continuous_toFun := (contDiff_tauMap n).continuous
  continuous_invFun := by fun_prop

def coordinateModelMap (n : ℕ) :
    C(coordinateSet ℝ (Fin (n + 2)), Fin (n + 1) → ℝ) :=
  (⟨tauHomeomorph (n + 1), (tauHomeomorph (n + 1)).continuous⟩ : C(_, _)).comp
    (simplexCoordinateInclusion (n + 1))

theorem coordinateModelMap_barycenter (n : ℕ) : coordinateModelMap n coordinateBarycenter = 0 := by
  ext i
  change ((((n + 1 : ℕ) : ℝ) + 1) * (Fintype.card (Fin (n + 2)) : ℝ)⁻¹ - 1) = 0
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  field_simp [hn]
  ring

theorem coordinateModelMap_pointComplement (n : ℕ) :
    MapsTo (coordinateModelMap n) ({coordinateBarycenter}ᶜ : Set _) ({0}ᶜ : Set _) := by
  intro x hx h
  apply hx
  apply simplexCoordinateInclusion_injective (n + 1)
  apply (tauHomeomorph (n + 1)).injective
  exact h.trans (coordinateModelMap_barycenter n).symm

theorem coordinateModelMap_localHomology_bijective (n k : ℕ) :
    Function.Bijective (integralRelativeHomologyMap k (coordinateModelMap n)
      (coordinateModelMap_pointComplement n)) := by
  let p : coordinateSet ℝ (Fin (n + 2)) := coordinateBarycenter
  let y := simplexCoordinateInclusion (n + 1) p
  let e := tauHomeomorph (n + 1)
  have hy : e y = 0 := coordinateModelMap_barycenter n
  have he : MapsTo e ({y}ᶜ : Set _) ({0}ᶜ : Set _) := by
    intro x hx h
    exact hx (e.injective (h.trans hy.symm))
  have he' : MapsTo e.symm ({0}ᶜ : Set _) ({y}ᶜ : Set _) := by
    intro x hx h
    have h' := congrArg e h
    rw [e.apply_symm_apply, hy] at h'
    exact hx h'
  have hp : p ∈ Simplex.openCell (Fin (n + 2)) := by
    intro i
    change 0 < (Fintype.card (Fin (n + 2)) : ℝ)⁻¹
    positivity
  have hi := integralRelativeHomologyMap_simplexCoordinateInclusion_bijective (n + 1) k p hp
  have ht := (integralRelativeHomologyHomeomorphIso k e ({y}ᶜ : Set _) ({0}ᶜ : Set _) he
    he').toLinearEquiv.bijective
  have hc := ht.comp hi
  change Function.Bijective ((integralRelativeHomologyMap k ⟨e, e.continuous⟩ he).comp
    (integralRelativeHomologyMap k (simplexCoordinateInclusion (n + 1))
      (simplexCoordinateInclusion_mapsTo_pointComplement (n + 1) p))) at hc
  rw [← integralRelativeHomologyMap_comp] at hc
  exact hc

theorem coordinateModelMap_simplex (n : ℕ) :
    integralSingularSimplexMap (n + 1) (coordinateModelMap n) (coordinateSimplex (n + 1)) =
      (tauSimplex (n + 1)).toSingularSimplex := by
  apply (integralSingularSimplexEquiv (n + 1) _).injective
  apply ContinuousMap.ext
  intro t
  rfl

theorem coordinateModelMap_class (n : ℕ) :
    integralRelativeHomologyMap (n + 1) (coordinateModelMap n)
      (coordinateModelMap_pointComplement n) (coordinatePointClass n) = integralModelSimplex n := by
  have hσ : ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n
      (coordinateSet ℝ (Fin (n + 2)))
      ((TopCat.toSSet.obj (TopCat.of (coordinateSet ℝ (Fin (n + 2))))).δ i
        (coordinateSimplex (n + 1)))) ⊆ ({coordinateBarycenter}ᶜ : Set _) := by
    intro i _ hx
    obtain ⟨t, rfl⟩ := hx
    rw [coordinateSimplex_face_apply]
    exact Simplex.boundary_ne_barycenter ⟨i, Simplex.map_succAbove_apply_pivot i _⟩
  have hτ : ∀ i : Fin (n + 2), range (integralSingularSimplexEquiv n (Fin (n + 1) → ℝ)
      ((TopCat.toSSet.obj (TopCat.of (Fin (n + 1) → ℝ))).δ i
        (tauSimplex (n + 1)).toSingularSimplex)) ⊆ ({0}ᶜ : Set _) := by
    intro i _ hx
    obtain ⟨t, rfl⟩ := hx
    rw [← coordinateModelMap_simplex, simplexMap_face, integralSingularSimplexMap_apply]
    exact coordinateModelMap_pointComplement n (hσ i ⟨t, rfl⟩)
  exact relativeSimplexClass_map n (coordinateModelMap n) (coordinateModelMap_pointComplement n)
    (coordinateSimplex (n + 1)) (tauSimplex (n + 1)).toSingularSimplex hσ hτ
    (coordinateModelMap_simplex n)

theorem coordinatePointClass_generator_iff_model (n : ℕ) :
    Function.Bijective (fun z : ℤ => z • coordinatePointClass n) ↔
      Function.Bijective (fun z : ℤ => z • integralModelSimplex n) := by
  let e := LinearEquiv.ofBijective
    (integralRelativeHomologyMap (n + 1) (coordinateModelMap n) (coordinateModelMap_pointComplement
      n))
    (coordinateModelMap_localHomology_bijective n (n + 1))
  have he (z : ℤ) : e (z • coordinatePointClass n) = z • integralModelSimplex n := by
    rw [map_zsmul]
    exact congrArg (fun a => z • a) (coordinateModelMap_class n)
  have hfun : (e ∘ (fun z : ℤ => z • coordinatePointClass n)) =
      (fun z : ℤ => z • integralModelSimplex n) := funext he
  have hiff := e.bijective.of_comp_iff' (fun z : ℤ => z • coordinatePointClass n)
  rw [hfun] at hiff
  exact hiff.symm

end IndexTheory.SpinCIndex.IntegralCoordinateModelComparison
