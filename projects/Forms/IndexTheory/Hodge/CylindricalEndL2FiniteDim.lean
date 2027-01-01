import IndexTheory.Hodge.CylindricalEndL2Index
import IndexTheory.Topology.LefschetzDualityFour
import IndexTheory.DeRham.BoundarySignatureDeRham
import IndexTheory.Topology.SingularRelativeFiniteDimension

/-!
# Finite-dimensionality of `L²` harmonic functions on `int K`

* `finiteDimensional_ssetCohomology_zero`/`_one`: `H⁰(K; ℝ)`, `H¹(K; ℝ)` are finite-dimensional for a
  compact oriented four-manifold with boundary (Lefschetz duality with `H⁴, H³(K, ∂K; ℝ)`).
* `finiteDimensional_deRhamCohomology_zero`/`_one`: the same for `H⁰_dR`, `H¹_dR` of `int K`.
* `finiteDimensional_l2ClosedFunctions`: the `L²` harmonic functions on `int K` (any metric) form a
  finite-dimensional space; this discharges one hypothesis of
  `CylindricalEnd.boundarySig_eq_l2DiracIndex`.
-/

noncomputable section

open Set Function Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff _root_.Topology

namespace IndexTheory

section FiniteDim

open DeRham IndexTheory.Topology DifferentialGeometry.Topology.SingularPair

variable {K : Type} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 4) K]
  [IsManifold (𝓡∂ 4) ∞ K] [T2Space K] [CompactSpace K]

/-- **`H⁰(K; ℝ)` is finite-dimensional** for a compact oriented four-manifold with boundary
(Lefschetz duality with `H⁴(K, ∂K; ℝ)`). -/
theorem finiteDimensional_ssetCohomology_zero (o : ManifoldOrientation (𝓡∂ 4) K 4) :
    FiniteDimensional ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).right 0) := by
  obtain ⟨c, hc, hclass, hcℝ⟩ := exists_integralRelativeCycle_rep ((𝓡∂ 4).boundary K) 3
    (IndexTheory.Topology.integralRelativeFundamentalClass (n := 3) o)
  have hker := ker_flip_ssetLefschetzPairing_boundary_eq_bot (n := 3) (M := K) 4 0 rfl c hc hcℝ
    (by
      intro p hp
      have h := IndexTheory.Topology.integralRelativeFundamentalClass_localGenerator (n := 3) o p hp
      rw [← hclass] at h
      exact h)
  have := DifferentialGeometry.Homology.finiteDimensional_singularRelativeCohomology_boundary
    (n := 4) (M := K) 4
  exact FiniteDimensional.of_injective _ (LinearMap.ker_eq_bot.mp hker)

/-- **`H¹(K; ℝ)` is finite-dimensional** (Lefschetz duality with `H³(K, ∂K; ℝ)`). -/
theorem finiteDimensional_ssetCohomology_one (o : ManifoldOrientation (𝓡∂ 4) K 4) :
    FiniteDimensional ℝ (ssetCohomology (pair (TopCat.of K) ((𝓡∂ 4).boundary K)).right 1) := by
  obtain ⟨c, hc, hclass, hcℝ⟩ := exists_integralRelativeCycle_rep ((𝓡∂ 4).boundary K) 3
    (IndexTheory.Topology.integralRelativeFundamentalClass (n := 3) o)
  have hker := ker_flip_ssetLefschetzPairing_boundary_eq_bot (n := 3) (M := K) 3 1 rfl c hc hcℝ
    (by
      intro p hp
      have h := IndexTheory.Topology.integralRelativeFundamentalClass_localGenerator (n := 3) o p hp
      rw [← hclass] at h
      exact h)
  have := DifferentialGeometry.Homology.finiteDimensional_singularRelativeCohomology_boundary
    (n := 4) (M := K) 3
  exact FiniteDimensional.of_injective _ (LinearMap.ker_eq_bot.mp hker)

attribute [local instance] interiorOpensChartedSpace DeRham.interiorOpens_isManifoldSig
  DeRham.interiorOpens_sigmaCompactSig

/-- `H⁰_dR(int K)` is finite-dimensional. -/
theorem finiteDimensional_deRhamCohomology_zero (o : ManifoldOrientation (𝓡∂ 4) K 4) :
    FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K)) 0) := by
  have : FiniteDimensional ℝ (ssetCohomology (TopCat.toSSet.obj (TopCat.of K)) 0) :=
    finiteDimensional_ssetCohomology_zero o
  exact LinearEquiv.finiteDimensional (interiorDeRhamEquiv K 0).symm

/-- `H¹_dR(int K)` is finite-dimensional. -/
theorem finiteDimensional_deRhamCohomology_one (o : ManifoldOrientation (𝓡∂ 4) K 4) :
    FiniteDimensional ℝ (deRhamCohomology (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K)) 1) := by
  have : FiniteDimensional ℝ (ssetCohomology (TopCat.toSSet.obj (TopCat.of K)) 1) :=
    finiteDimensional_ssetCohomology_one o
  exact LinearEquiv.finiteDimensional (interiorDeRhamEquiv K 1).symm

/-- **`L²` harmonic functions on `int K` form a finite-dimensional space**: they are closed
zero-forms, which inject into `H⁰_dR(int K)`. -/
theorem finiteDimensional_l2ClosedFunctions (o : ManifoldOrientation (𝓡∂ 4) K 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (interiorOpens (n := 3) (M := K))) :
    FiniteDimensional ℝ (l2ClosedFunctions g) := by
  have : FiniteDimensional ℝ ((deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K))).homology 0) :=
    finiteDimensional_deRhamCohomology_zero o
  have hle : l2ClosedFunctions g ≤ cocomplexCycles (deRhamCochainComplex
      (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := interiorOpens (n := 3) (M := K))) 0 := by
    intro f hf
    show ((deRhamCochainComplex (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)))
      (M := interiorOpens (n := 3) (M := K))).d 0 (0 + 1)).hom f = 0
    rw [deRhamCochainComplex_d]
    exact (Submodule.mem_inf.mp hf).2
  exact FiniteDimensional.of_injective ((cocomplexCycleClass (deRhamCochainComplex
      (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := interiorOpens (n := 3) (M := K))) 0).comp
      (Submodule.inclusion hle))
    ((cocomplexCycleClass_zero_injective (deRhamCochainComplex
      (IM := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))) (M := interiorOpens (n := 3) (M := K)))).comp
      (Submodule.inclusion_injective hle))

end FiniteDim

end IndexTheory
