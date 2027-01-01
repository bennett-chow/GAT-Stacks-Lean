import Continuation.SignatureSmoothHomology.Forgetful
import Continuation.SignatureSmoothHomology.Duality
import Continuation.DeterminantComparison.Topology.SingularToSmoothCohomology
import Continuation.SignatureRealCupDescent.Kronecker

/-! Smooth cochain restriction is dual to forgetting smoothness on actual chains. -/
noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- Kronecker compatibility at chain level: `⟨f|smooth, c⟩ = ⟨f, c as continuous chain⟩`. -/
theorem kroneckerChain_singularToSmoothCochain (k : ℕ)
    (f : SSetCochain (TopCat.toSSet.obj (TopCat.of M)) k) (c : SmoothChain I M k) :
    kroneckerChain I M k (singularToSmoothCochain I M k f) c =
      ssetKronecker _ k f (smoothToSingularChain k c) := by
  have h : kroneckerChain I M k (singularToSmoothCochain I M k f) =
      (ssetKronecker _ k f).comp (smoothToSingularChain k) := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [kroneckerChain_single, LinearMap.comp_apply, smoothToSingularChain_single, map_smul,
      SmoothSimplex.toSingularChain, ssetKronecker_ι, singularToSmoothCochain_apply,
      smul_eq_mul, one_mul]
  exact LinearMap.congr_fun h c

theorem smoothToSingularChain_mem_ssetCycles (k : ℕ) (z : smoothCycles I M k) :
    smoothToSingularChain k (z : SmoothChain I M k) ∈
      ssetCycles (TopCat.toSSet.obj (TopCat.of M)) k := by
  have h := congrArg (fun φ => φ.hom (z : SmoothChain I M k))
    ((smoothToSingularChainMap (I := I) (M := M)).comm k ((ComplexShape.down ℕ).next k))
  change ((ssetChains (TopCat.toSSet.obj (TopCat.of M))).d k
    ((ComplexShape.down ℕ).next k)).hom (smoothToSingularChain k (z : SmoothChain I M k)) =
      (smoothToSingularChain _) (((smoothChainComplex I M).d k
        ((ComplexShape.down ℕ).next k)).hom (z : SmoothChain I M k)) at h
  change ((ssetChains (TopCat.toSSet.obj (TopCat.of M))).d k
    ((ComplexShape.down ℕ).next k)).hom (smoothToSingularChain k (z : SmoothChain I M k)) = 0
  rw [h]
  have hz : ((smoothChainComplex I M).d k ((ComplexShape.down ℕ).next k)).hom
      (z : SmoothChain I M k) = 0 := z.2
  exact (congrArg (smoothToSingularChain (I := I) (M := M) ((ComplexShape.down ℕ).next k))
    hz).trans (map_zero _)

theorem smoothToSingularHomologyMap_smoothCycleClass (k : ℕ) (z : smoothCycles I M k) :
    smoothToSingularHomologyMap k (smoothCycleClass k z) =
      ssetCycleClass k ⟨smoothToSingularChain k (z : SmoothChain I M k),
        smoothToSingularChain_mem_ssetCycles k z⟩ := by
  apply (ModuleCat.mono_iff_injective
    ((ssetChains (TopCat.toSSet.obj (TopCat.of M))).homologyι k)).mp inferInstance
  rw [ssetCycleClass_homologyι]
  exact smoothToSingularHomologyMap_homologyι k z

/-- **Kronecker compatibility**: `⟨x|smooth, h⟩ = ⟨x, h as continuous class⟩`. -/
theorem kroneckerPairing_singularToSmoothCohomology (k : ℕ)
    (x : ssetCohomology (TopCat.toSSet.obj (TopCat.of M)) k)
    (h : smoothSingularHomology I M k) :
    kroneckerPairing I M k (singularToSmoothCohomology I M k x) h =
      ssetKroneckerPairing _ k x (smoothToSingularHomologyMap k h) := by
  obtain ⟨α, rfl⟩ := ssetCocycleClass_surjective k x
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [singularToSmoothCohomology_ssetCocycleClass, kroneckerPairing_apply,
    smoothToSingularHomologyMap_smoothCycleClass, ssetKroneckerPairing_apply,
    singularToSmoothCocycle_coe, kroneckerChain_singularToSmoothCochain]

end IndexTheory.DeRham
