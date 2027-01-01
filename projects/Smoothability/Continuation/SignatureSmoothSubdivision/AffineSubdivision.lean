import Continuation.SignatureSmoothSubdivision.AffineChains

/-! Barycentric subdivision and the chain homotopy on real vertex lists. -/

noncomputable section
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

variable {F : Type*} {G : Type*}

section Barycentric

variable [AddCommGroup F] [Module ℝ F]

/-- The barycenter of a vertex list. -/
def affBary {m : ℕ} (v : Fin (m + 1) → F) : F :=
  ∑ i, ((m : ℝ) + 1)⁻¹ • v i

variable (F) in
/-- Barycentric subdivision of affine chains: the cone from the barycenter over the subdivided
boundary. -/
def affSd : (m : ℕ) → AffChain F m →ₗ[ℝ] AffChain F m
  | 0 => LinearMap.id
  | m + 1 => Finsupp.linearCombination ℝ fun v : Fin (m + 2) → F =>
      affCone (affBary v) m (affSd m (affBoundary F m (Finsupp.single v 1)))

theorem affSd_zero (c : AffChain F 0) : affSd F 0 c = c :=
  rfl

theorem affSd_succ_single {m : ℕ} (v : Fin (m + 2) → F) :
    affSd F (m + 1) (Finsupp.single v 1) =
      affCone (affBary v) m (affSd F m (affBoundary F m (Finsupp.single v 1))) := by
  simp only [affSd, Finsupp.linearCombination_single, one_smul]

/-- Subdivision commutes with the boundary. -/
theorem affBoundary_affSd : ∀ (m : ℕ) (c : AffChain F (m + 1)),
    affBoundary F m (affSd F (m + 1) c) = affSd F m (affBoundary F m c)
  | 0, c => by
    have h : affBoundary F 0 ∘ₗ affSd F 1 = affSd F 0 ∘ₗ affBoundary F 0 :=
      affChain_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, affSd_succ_single,
          affBoundary_affCone_zero, affSd_zero, affAug_affBoundary, zero_smul,
          sub_zero]
    exact LinearMap.congr_fun h c
  | m + 1, c => by
    have h : affBoundary F (m + 1) ∘ₗ affSd F (m + 2) = affSd F (m + 1) ∘ₗ affBoundary F (m + 1) :=
      affChain_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, affSd_succ_single, affBoundary_affCone,
          affBoundary_affSd m, affBoundary_affBoundary, map_zero, map_zero, sub_zero]
    exact LinearMap.congr_fun h c

variable (F) in
/-- The subdivision homotopy: the cone from the barycenter over
`σ - Sd σ - T (∂ σ)`. -/
def affHt : (m : ℕ) → AffChain F m →ₗ[ℝ] AffChain F (m + 1)
  | 0 => 0
  | m + 1 => Finsupp.linearCombination ℝ fun v : Fin (m + 2) → F =>
      affCone (affBary v) (m + 1) (Finsupp.single v 1 - affSd F (m + 1) (Finsupp.single v 1) -
        affHt m (affBoundary F m (Finsupp.single v 1)))

theorem affHt_zero (c : AffChain F 0) : affHt F 0 c = 0 :=
  rfl

theorem affHt_succ_single {m : ℕ} (v : Fin (m + 2) → F) :
    affHt F (m + 1) (Finsupp.single v 1) =
      affCone (affBary v) (m + 1) (Finsupp.single v 1 - affSd F (m + 1) (Finsupp.single v 1) -
        affHt F m (affBoundary F m (Finsupp.single v 1))) := by
  simp only [affHt, Finsupp.linearCombination_single, one_smul]

/-- The homotopy identity `∂ T + T ∂ = 1 - Sd` in positive degree. -/
theorem affBoundary_affHt : ∀ (m : ℕ) (c : AffChain F (m + 1)),
    affBoundary F (m + 1) (affHt F (m + 1) c) =
      c - affSd F (m + 1) c - affHt F m (affBoundary F m c)
  | 0, c => by
    have h : affBoundary F 1 ∘ₗ affHt F 1 =
        LinearMap.id - affSd F 1 - affHt F 0 ∘ₗ affBoundary F 0 :=
      affChain_ext fun v => by
        have hx : affBoundary F 0 (Finsupp.single v 1 - affSd F 1 (Finsupp.single v 1) -
            affHt F 0 (affBoundary F 0 (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, affBoundary_affSd 0, affSd_zero, affHt_zero, map_zero, sub_self,
            sub_zero]
        rw [LinearMap.comp_apply, affHt_succ_single, affBoundary_affCone, hx, map_zero, sub_zero]
        rfl
    exact LinearMap.congr_fun h c
  | m + 1, c => by
    have h : affBoundary F (m + 2) ∘ₗ affHt F (m + 2) =
        LinearMap.id - affSd F (m + 2) - affHt F (m + 1) ∘ₗ affBoundary F (m + 1) :=
      affChain_ext fun v => by
        have hx : affBoundary F (m + 1) (Finsupp.single v 1 - affSd F (m + 2) (Finsupp.single v 1) -
            affHt F (m + 1) (affBoundary F (m + 1) (Finsupp.single v 1))) = 0 := by
          rw [map_sub, map_sub, affBoundary_affSd (m + 1), affBoundary_affHt m,
            affBoundary_affBoundary, map_zero, sub_zero, sub_self]
        rw [LinearMap.comp_apply, affHt_succ_single, affBoundary_affCone, hx, map_zero, sub_zero]
        rfl
    exact LinearMap.congr_fun h c

/-! ### Naturality under maps preserving barycenters -/

variable [AddCommGroup G] [Module ℝ G]

/-- Subdivision is natural under maps preserving barycenters. -/
theorem affMap_affSd (L : F → G)
    (hL : ∀ (n : ℕ) (v : Fin (n + 1) → F), L (affBary v) = affBary (L ∘ v)) :
    ∀ (m : ℕ) (c : AffChain F m), affMap L m (affSd F m c) = affSd G m (affMap L m c)
  | 0, c => rfl
  | m + 1, c => by
    have h : affMap L (m + 1) ∘ₗ affSd F (m + 1) = affSd G (m + 1) ∘ₗ affMap L (m + 1) :=
      affChain_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, affSd_succ_single, affMap_affCone,
          affMap_affSd L hL m, affMap_affBoundary, affMap_single, affSd_succ_single, hL]
    exact LinearMap.congr_fun h c

/-- The subdivision homotopy is natural under maps preserving barycenters. -/
theorem affMap_affHt (L : F → G)
    (hL : ∀ (n : ℕ) (v : Fin (n + 1) → F), L (affBary v) = affBary (L ∘ v)) :
    ∀ (m : ℕ) (c : AffChain F m), affMap L (m + 1) (affHt F m c) = affHt G m (affMap L m c)
  | 0, c => by
    rw [affHt_zero, affHt_zero, map_zero]
  | m + 1, c => by
    have h : affMap L (m + 2) ∘ₗ affHt F (m + 1) = affHt G (m + 1) ∘ₗ affMap L (m + 1) :=
      affChain_ext fun v => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, affHt_succ_single, affMap_affCone,
          affMap_single, affHt_succ_single, hL]
        congr 1
        simp only [map_sub, affMap_single, affMap_affSd L hL, affMap_affHt L hL m,
          affMap_affBoundary]
    exact LinearMap.congr_fun h c

end Barycentric

end IndexTheory.DeRham
