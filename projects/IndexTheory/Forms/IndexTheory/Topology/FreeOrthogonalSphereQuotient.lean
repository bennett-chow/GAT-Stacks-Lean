import DifferentialGeometry.Topology.Manifold.Quotient
import DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction
import Mathlib.Data.Set.Card

/-!
# Quotient spheres from an actual finite free orthogonal representation

The action and quotient projection are constructed from the supplied linear
isometries. Quotient smoothness and covering are consequences, not inputs.
-/

namespace IndexTheory

open Metric Manifold Set
open scoped Manifold ContDiff

noncomputable section

variable {Γ E : Type*} [Group Γ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The action on the unit sphere induced by an orthogonal representation. -/
@[instance_reducible]
def orthogonalSphereAction (ρ : Γ →* (E ≃ₗᵢ[ℝ] E)) :
    MulAction Γ (sphere (0 : E) 1) where
  smul a x := ⟨ρ a x, by
    rw [mem_sphere_zero_iff_norm, (ρ a).norm_map]
    exact mem_sphere_zero_iff_norm.mp x.2⟩
  one_smul x := Subtype.ext (by
    change ρ 1 (x : E) = (x : E)
    rw [map_one]
    rfl)
  mul_smul a b x := Subtype.ext (by
    change ρ (a * b) (x : E) = ρ a (ρ b (x : E))
    rw [map_mul]
    rfl)

variable [FiniteDimensional ℝ E] {n : ℕ} [Fact (Module.finrank ℝ E = n + 1)]

/-- A finite free orthogonal representation supplies a smooth atlas on its actual orbit
quotient. The actual quotient projection is locally a diffeomorphism, is a covering,
and has exactly the order of the acting group in every fiber. -/
theorem exists_smooth_orthogonalSphereQuotient [Finite Γ]
    (ρ : Γ →* (E ≃ₗᵢ[ℝ] E))
    (hfree : ∀ a : Γ, ∀ x : sphere (0 : E) 1, ρ a (x : E) = x → a = 1) :
    letI := orthogonalSphereAction ρ
    ∃ c : ChartedSpace (EuclideanSpace ℝ (Fin n))
        (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)),
      letI := c
      IsManifold (𝓡 n) ∞ (MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1)) ∧
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞
        (Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1))) ∧
      IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1))) ∧
      ∀ q : MulAction.orbitRel.Quotient Γ (sphere (0 : E) 1),
        {x : sphere (0 : E) 1 |
          Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)) x = q}.encard =
            (Nat.card Γ : ℕ∞) := by
  let := orthogonalSphereAction ρ
  let : IsCancelSMul Γ (sphere (0 : E) 1) := {
    right_cancel' := fun a b x hab => by
      have hh : (b⁻¹ * a) • x = x := by rw [mul_smul, hab, inv_smul_smul]
      have hid : b⁻¹ * a = 1 := hfree (b⁻¹ * a) x (congrArg Subtype.val hh)
      exact (inv_mul_eq_one.mp hid).symm }
  let : ContMDiffConstSMul (𝓡 n) ∞ Γ (sphere (0 : E) 1) := {
    contMDiff_const_smul := fun a =>
      DifferentialGeometry.Geometry.sphereMap_contMDiff (n := n) (ρ a) }
  let : ContinuousConstSMul Γ (sphere (0 : E) 1) := {
    continuous_const_smul := fun a =>
      (DifferentialGeometry.Geometry.sphereMap_contMDiff (n := n) (ρ a)).continuous }
  refine ⟨inferInstance, inferInstance,
    MulAction.isLocalDiffeomorph_quotientMk_of_properlyDiscontinuousSMul (𝓡 n),
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap, ?_⟩
  intro q
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  let h := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Γ) (E := sphere (0 : E) 1)
  have he := h.fiberEquivGroup ⟨x, rfl⟩
  have hset : {z : sphere (0 : E) 1 |
      Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)) z =
        Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)) x} =
      Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)) ⁻¹'
        {Quotient.mk (MulAction.orbitRel Γ (sphere (0 : E) 1)) x} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
  rw [hset]
  exact (ENat.card_congr he).trans (ENat.card_eq_coe_natCard Γ)

end
end IndexTheory
