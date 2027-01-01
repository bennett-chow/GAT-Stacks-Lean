import Continuation.SignatureHodgeAlgebra.All

/-! Actual Hodge, volume, inverse, normalization and degenerate-degree consumers. -/

noncomputable section

open scoped RealInnerProductSpace
open ContinuousAlternatingMap IndexTheory

private abbrev V := EuclideanSpace ℝ (Fin 4)
private def e : OrthonormalBasis (Fin 4) ℝ V := EuclideanSpace.basisFun (Fin 4) ℝ

private theorem inner_bijective : Function.Bijective (innerₗ V) := by
  have hi : Function.Injective (innerₗ V) := by
    intro x y h
    apply ext_inner_right ℝ
    intro z
    exact congrArg (fun f : V →ₗ[ℝ] ℝ => f z) h
  exact (LinearMap.IsPerfPair.of_injective hi (by simpa using hi)).bijective_left

private def star : (⋀[ℝ]^2 V) ≃ₗ[ℝ] (⋀[ℝ]^2 V) :=
  exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) inner_bijective
    e.toBasis.exteriorVolume (by simp [V])

example (u : ⋀[ℝ]^2 V) : star (star u) = u :=
  hodgeStar_apply_twice_of_volume_basis e _ e.toBasis.exteriorVolume_topVector u

example : Isometry star :=
  hodgeStar_isometry_of_volume_basis e _ e.toBasis.exteriorVolume_topVector

example : LinearMap.trace ℝ (⋀[ℝ]^2 V) star.toLinearMap = 0 :=
  hodgeStar_trace_eq_zero_of_volume_basis e _ e.toBasis.exteriorVolume_topVector

example (u v : ⋀[ℝ]^2 V) :
    wedgeProduct (exteriorPower.musicalEquiv 2 u) (exteriorPower.musicalEquiv 2 (star v))
      (ContinuousLinearMap.mul ℝ ℝ) e = ⟪u, v⟫ :=
  wedge_musical_hodgeStar_eq_inner e _ e.toBasis.exteriorVolume_topVector u v

example (a : Fin 6 → ℝ) :
    twoFormCoordinates (exteriorPower.musicalEquiv 2
      (star ((exteriorPower.musicalEquiv 2).symm (twoFormOfCoordinates e.toBasis a)))) e =
      ![a 5, -a 4, a 3, a 2, -a 1, a 0] := by
  rw [show star = exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) inner_bijective
    e.toBasis.exteriorVolume
      (by simp [V]) from rfl]
  rw [hodgeStar_twoFormCoordinates e _ e.toBasis.exteriorVolume_topVector,
    ContinuousLinearEquiv.apply_symm_apply]
  change (let c := twoFormCoordinates (twoFormOfCoordinates e.toBasis a) e.toBasis
    ; ![c 5, -c 4, c 3, c 2, -c 1, c 0]) = _
  rw [twoFormCoordinates_ofCoordinates]

private def u : ⋀[ℝ]^2 V :=
  (exteriorPower.musicalEquiv 2).symm (twoFormOfCoordinates e.toBasis ![1, 0, 0, 0, 0, 1])

private theorem inner_u : ⟪u, u⟫ = 2 := by
  rw [show u = (exteriorPower.musicalEquiv 2).symm
    (twoFormOfCoordinates e.toBasis ![1, 0, 0, 0, 0, 1]) from rfl]
  rw [← twoFormCoordinates_inner e]
  change (∑ p, twoFormCoordinates (twoFormOfCoordinates e.toBasis ![1, 0, 0, 0, 0, 1])
    e.toBasis p * twoFormCoordinates (twoFormOfCoordinates e.toBasis ![1, 0, 0, 0, 0, 1])
      e.toBasis p) = 2
  rw [twoFormCoordinates_ofCoordinates]
  norm_num [Fin.sum_univ_succ]

example : Module.finrank ℝ (V [⋀^Fin 0]→L[ℝ] ℝ) = 1 := by
  rw [finrank_continuousAlternatingMap]
  simp

example : Module.finrank ℝ (V [⋀^Fin 5]→L[ℝ] ℝ) = 0 := by
  rw [finrank_continuousAlternatingMap]
  norm_num [V]

example (k : ℕ) (v : ⋀[ℝ]^k V) :
    (exteriorPower.musicalEquiv k).symm (exteriorPower.musicalEquiv k v) = v :=
  (exteriorPower.musicalEquiv k).symm_apply_apply v

example (k : ℕ) (α : V [⋀^Fin k]→L[ℝ] ℝ) :
    exteriorPower.musicalEquiv k ((exteriorPower.musicalEquiv k).symm α) = α :=
  (exteriorPower.musicalEquiv k).apply_symm_apply α

example : (∑ j : Fin 2 → Fin 4,
    exteriorPower.musicalEquiv 2 u (fun i => e (j i)) *
      exteriorPower.musicalEquiv 2 u (fun i => e (j i))) = 4 := by
  rw [exteriorPower.sum_mul_eq_factorial_mul_inner,
    ContinuousLinearEquiv.symm_apply_apply, inner_u]
  norm_num

example : star u = u := by
  apply (exteriorPower.musicalEquiv 2).injective
  apply (twoFormCoordinatesEquiv e.toBasis).injective
  change twoFormCoordinates (exteriorPower.musicalEquiv 2 (star u)) e =
    twoFormCoordinates (exteriorPower.musicalEquiv 2 u) e
  rw [show star = exteriorPower.hodgeStar (k := 2) (l := 2) (innerₗ V) inner_bijective
    e.toBasis.exteriorVolume (by simp [V]) from rfl]
  rw [hodgeStar_twoFormCoordinates e _ e.toBasis.exteriorVolume_topVector]
  simp only [u, ContinuousLinearEquiv.apply_symm_apply]
  let a : Fin 6 → ℝ := ![1, 0, 0, 0, 0, 1]
  change (let c := twoFormCoordinates (twoFormOfCoordinates e.toBasis a) e.toBasis
    ; ![c 5, -c 4, c 3, c 2, -c 1, c 0]) =
    twoFormCoordinates (twoFormOfCoordinates e.toBasis a) e.toBasis
  rw [twoFormCoordinates_ofCoordinates]
  norm_num [a]
