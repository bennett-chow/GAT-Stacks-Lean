import Continuation.SignatureSmoothHomology.Forgetful
import Continuation.SignatureSmoothHomology.Duality
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Point classes and the canonical comparison on totally disconnected targets. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- The constant smooth singular simplex at a point. -/
def SmoothSimplex.const (c : M) (k : ℕ) : SmoothSimplex I M k :=
  SmoothSimplex.ofContMDiff (fun _ => c) contMDiff_const

theorem SmoothSimplex.const_face (c : M) (k : ℕ) (i : Fin (k + 2)) :
    (SmoothSimplex.const (I := I) c (k + 1)).face i = SmoothSimplex.const c k :=
  SmoothSimplex.ext fun _ => rfl

/-- A degree-zero constant cochain is a cocycle. -/
theorem smoothCoboundary_zero_const (b : ℝ) :
    smoothCoboundary (I := I) (M := M) 0 (fun _ => b) = 0 := by
  funext σ
  rw [smoothCoboundary_apply, Fin.sum_univ_two]
  simp

/-- The degree-zero smooth homology class of a point, with coefficient one. -/
def smoothPointClass (p : M) : smoothSingularHomology I M 0 :=
  smoothCycleClass 0 ⟨Finsupp.single (SmoothSimplex.const p 0) 1,
    by rw [smoothCycles_zero]; exact Submodule.mem_top⟩

/-- Evaluation on a point class is evaluation on its constant zero-simplex. -/
theorem kroneckerPairing_smoothPointClass
    (α : (smoothCoboundary (I := I) (M := M) 0).ker) (p : M) :
    kroneckerPairing I M 0 (smoothCocycleClass 0 α) (smoothPointClass p) =
      (α : SmoothCochain I M 0) (SmoothSimplex.const p 0) := by
  rw [smoothPointClass, kroneckerPairing_apply, kroneckerChain_single, one_mul]

/-- A point always determines a nonzero degree-zero class. -/
theorem smoothPointClass_ne_zero (p : M) : smoothPointClass (I := I) p ≠ 0 := by
  intro hp
  have h := kroneckerPairing_smoothPointClass
    (I := I) ⟨fun _ => 1, LinearMap.mem_ker.mpr (smoothCoboundary_zero_const 1)⟩ p
  rw [hp, map_zero] at h
  exact zero_ne_one h

/-- The comparison takes the point class to the actual continuous coefficient-one zero-simplex. -/
theorem smoothToSingularHomologyMap_smoothPointClass (p : M) :
    ((TopCat.toSSet.obj (TopCat.of M)).chainComplex
        (ModuleCat.of ℝ (ULift.{u} ℝ))).homologyι 0
        (smoothToSingularHomologyMap 0 (smoothPointClass (I := I) p)) =
      ((TopCat.toSSet.obj (TopCat.of M)).chainComplex
        (ModuleCat.of ℝ (ULift.{u} ℝ))).pOpcycles 0
          (SmoothSimplex.const (I := I) p 0).toSingularChain := by
  rw [smoothPointClass, smoothToSingularHomologyMap_homologyι,
    smoothToSingularChain_single, one_smul]

/-- On a totally disconnected target, every continuous simplex is a constant smooth simplex. -/
theorem SmoothSimplex.toSingularSimplex_surjective [TotallyDisconnectedSpace M] (k : ℕ) :
    Function.Surjective (SmoothSimplex.toSingularSimplex (I := I) (M := M) (k := k)) := by
  intro σ
  let f := (TopCat.of M).toSSetObjEquiv (Opposite.op ⦋k⦌) σ
  refine ⟨SmoothSimplex.const (f Convexity.StdSimplex.barycenter) k, ?_⟩
  apply ((TopCat.of M).toSSetObjEquiv (Opposite.op ⦋k⦌)).injective
  apply ContinuousMap.ext
  intro x
  exact (TotallyDisconnectedSpace.eq_of_continuous f f.continuous x
    Convexity.StdSimplex.barycenter).symm

/-- On a totally disconnected target, the inclusion of smooth chains is surjective. -/
theorem smoothToSingularChain_surjective [TotallyDisconnectedSpace M] (k : ℕ) :
    Function.Surjective (smoothToSingularChain (I := I) (M := M) k) := by
  let P := (smoothToSingularChain (I := I) (M := M) k).range
  have hq : ModuleCat.ofHom P.mkQ = 0 := by
    apply SSet.chainComplex_hom_ext
    intro σ
    obtain ⟨τ, rfl⟩ := SmoothSimplex.toSingularSimplex_surjective (I := I) k σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change P.mkQ ((TopCat.toSSet.obj (TopCat.of M)).ιChainComplex
      (R := ModuleCat.of ℝ (ULift.{u} ℝ)) τ.toSingularSimplex a) = 0
    apply (Submodule.Quotient.mk_eq_zero P).mpr
    refine ⟨Finsupp.single τ a.down, ?_⟩
    rw [smoothToSingularChain_single]
    change a.down • ((TopCat.toSSet.obj (TopCat.of M)).ιChainComplex
      (R := ModuleCat.of ℝ (ULift.{u} ℝ)) τ.toSingularSimplex (ULift.up 1)) = _
    rw [← map_smul]
    congr 1
    apply ULift.ext
    exact mul_one a.down
  rw [← LinearMap.range_eq_top]
  apply top_unique
  intro z _
  exact (Submodule.Quotient.mk_eq_zero P).mp
    (congrArg (fun f => f z) hq)

/-- Forgetting smoothness is an isomorphism of chain complexes on totally disconnected targets. -/
theorem isIso_smoothToSingularChainMap [TotallyDisconnectedSpace M] :
    IsIso (smoothToSingularChainMap (I := I) (M := M)) := by
  have (k : ℕ) : IsIso ((smoothToSingularChainMap (I := I) (M := M)).f k) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨smoothToSingularChain_injective k, smoothToSingularChain_surjective k⟩
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The induced homology comparison is bijective on totally disconnected targets. -/
theorem smoothToSingularHomologyMap_bijective_of_totallyDisconnected
    [TotallyDisconnectedSpace M] (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k) := by
  have := isIso_smoothToSingularChainMap (I := I) (M := M)
  exact (ConcreteCategory.isIso_iff_bijective
    (HomologicalComplex.homologyMap (smoothToSingularChainMap (I := I) (M := M)) k)).mp
      inferInstance

end IndexTheory.DeRham
