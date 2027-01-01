import IndexTheory.Geometry.WhitneyFormSection

noncomputable section
open Set Filter Function Manifold Bundle
open DifferentialGeometry
open scoped Topology ContDiff Manifold

namespace IndexTheory

/-! ### Pointwise form operators in Whitney coordinates (APS step A2.4(a))

A linear operator `S` on smooth forms which acts pointwise (the value of `S α` at `y` depends only on
`α(y)`, e.g. a Hodge star) induces a continuous family of linear maps on the Whitney fibres,
`opCoord S y : Λᵏ V* → Λˡ V*`, `β ↦ ι_y ((S (e^* β))(y))`, with `opCoord S y (ι_y α(y)) = ι_y (S α)(y)`
for every smooth form `α`. Continuity in `y` comes from the continuity of `formVec` applied to the
smooth forms `S (e^* β)`. -/

namespace Whitney
namespace Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (W : Data E M)

private local instance wopFinDim (k : ℕ) :
    FiniteDimensional ℝ (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ (EuclideanSpace ℝ (Fin W.n)))).finiteDimensional_of_finite

/-- The pullback of the constant form `β ∈ Λᵏ V*` along the Whitney embedding. -/
def constForm (k : ℕ) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :
    DifferentialForm 𝓘(ℝ, E) M k :=
  DifferentialForm.pullback W.e W.smooth_e (DifferentialForm.constant β)

theorem constForm_apply (k : ℕ) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) (y : M) :
    W.constForm k β y = W.ρ k y β := rfl

theorem constForm_add (k : ℕ) (β γ : EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :
    W.constForm k (β + γ) = W.constForm k β + W.constForm k γ := by
  ext y v
  rfl

theorem constForm_smul (k : ℕ) (c : ℝ) (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :
    W.constForm k (c • β) = c • W.constForm k β := by
  ext y v
  rfl

/-- A pointwise linear form operator in Whitney coordinates. -/
def opCoord {k l : ℕ} (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l)
    (y : M) :
    (EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin W.n) [⋀^Fin l]→L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun β => W.formVec l (S (W.constForm k β)) y
      map_add' := fun β γ => by
        rw [constForm_add, map_add]
        exact map_add (W.ι l y) _ _
      map_smul' := fun c β => by
        rw [constForm_smul, map_smul]
        exact map_smul (W.ι l y) c _ }

theorem opCoord_apply {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l) (y : M)
    (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin k]→L[ℝ] ℝ) :
    W.opCoord S y β = W.formVec l (S (W.constForm k β)) y := rfl

theorem continuous_opCoord {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l) :
    Continuous (W.opCoord S) := by
  rw [continuous_clm_apply]
  intro β
  exact W.continuous_formVec l (S (W.constForm k β))

/-- For a pointwise operator, `opCoord S y (ι_y α(y)) = ι_y (S α)(y)`. -/
theorem opCoord_formVec {k l : ℕ}
    (S : DifferentialForm 𝓘(ℝ, E) M k →ₗ[ℝ] DifferentialForm 𝓘(ℝ, E) M l)
    (hS : ∀ (α α' : DifferentialForm 𝓘(ℝ, E) M k) (y : M), α y = α' y → S α y = S α' y)
    (α : DifferentialForm 𝓘(ℝ, E) M k) (y : M) :
    W.opCoord S y (W.formVec k α y) = W.formVec l (S α) y := by
  rw [opCoord_apply]
  unfold formVec
  congr 1
  exact hS _ _ y (by rw [constForm_apply]; exact W.ρ_ι k y (α y))

end Data
end Whitney

end IndexTheory
