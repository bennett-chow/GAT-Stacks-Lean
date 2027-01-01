import IndexTheory.DeRham.SmoothContinuousChainMap
import IndexTheory.DeRham.SmoothSingularHomotopy
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Smooth-to-continuous comparison on locally elementary targets

On a totally disconnected target, every continuous singular simplex is constant, so the
canonical comparison is already an isomorphism of chain complexes. Smooth contractions then
give a comparison isomorphism on homology. No global comparison theorem is assumed.
-/

noncomputable section

open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial

namespace IndexTheory.DeRham

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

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

private theorem homCohomologyMap_eq_smoothCohomologyMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    (f : M → N) (hf : ContMDiff I J ∞ f) (k : ℕ) :
    homCohomologyMap f hf k = smoothCohomologyMap f hf k := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := smoothCocycleClass_surjective k x
  rw [homCohomologyMap_smoothCocycleClass, smoothCohomologyMap_smoothCocycleClass]
  rfl

private theorem smoothHomologyMap_eq_of_homotopy
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
    {f g : M → N} (hf : ContMDiff I J ∞ f) (hg : ContMDiff I J ∞ g)
    {T : ℝ × M → N} (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ T)
    (h0 : ∀ x, T (0, x) = f x) (h1 : ∀ x, T (1, x) = g x) (k : ℕ) :
    smoothHomologyMap f hf k = smoothHomologyMap g hg k := by
  apply LinearMap.ext
  intro z
  apply Module.eval_apply_injective ℝ
  apply LinearMap.ext
  intro φ
  obtain ⟨c, rfl⟩ := kroneckerPairing_surjective (I := J) (M := N) k φ
  change kroneckerPairing J N k c (smoothHomologyMap f hf k z) =
    kroneckerPairing J N k c (smoothHomologyMap g hg k z)
  rw [← kroneckerPairing_smoothCohomologyMap, ← kroneckerPairing_smoothCohomologyMap,
    homCohomologyMap_eq_smoothCohomologyMap, homCohomologyMap_eq_smoothCohomologyMap,
    smoothCohomologyMap_eq_of_homotopy hf hg hT h0 h1]

section Contraction

variable {c : M} {T : ℝ × M → M}
  (hT : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ T)
  (h0 : ∀ x, T (0, x) = c) (h1 : ∀ x, T (1, x) = x)

include hT h0 h1

private theorem smoothHomologyMap_toPoint_bijective (k : ℕ) :
    Function.Bijective (smoothHomologyMap (I := I) (J := 𝓘(ℝ, PUnit.{u + 1}))
      (fun _ : M => PUnit.unit) contMDiff_const k) := by
  let p : M → PUnit.{u + 1} := fun _ => PUnit.unit
  let q : PUnit.{u + 1} → M := fun _ => c
  have hp : ContMDiff I 𝓘(ℝ, PUnit.{u + 1}) ∞ p := contMDiff_const
  have hq : ContMDiff 𝓘(ℝ, PUnit.{u + 1}) I ∞ q := contMDiff_const
  have hl : Function.LeftInverse (smoothHomologyMap q hq k) (smoothHomologyMap p hp k) := by
    intro z
    rw [smoothHomologyMap_comp]
    have h := smoothHomologyMap_eq_of_homotopy (hq.comp hp) contMDiff_id hT h0 h1 k
    exact (LinearMap.congr_fun h z).trans (smoothHomologyMap_id k z)
  have hr : Function.RightInverse (smoothHomologyMap q hq k) (smoothHomologyMap p hp k) := by
    intro z
    rw [smoothHomologyMap_comp]
    have hqp : p ∘ q = id := funext fun _ => Subsingleton.elim _ _
    have hm : smoothHomologyMap (p ∘ q) (hp.comp hq) k =
        smoothHomologyMap (I := 𝓘(ℝ, PUnit.{u + 1})) id contMDiff_id k := by
      congr 1
    exact (LinearMap.congr_fun hm z).trans (smoothHomologyMap_id k z)
  exact ⟨hl.injective, hr.surjective⟩

private theorem singularHomologyMap_toPoint_bijective (k : ℕ) :
    Function.Bijective
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).map
          (TopCat.ofHom (ContinuousMap.const M (PUnit.unit : PUnit.{u + 1})))) : _ → _) := by
  let C := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
    (ModuleCat.of ℝ (ULift.{u} ℝ))
  let p : TopCat.of M ⟶ TopCat.of PUnit.{u + 1} :=
    TopCat.ofHom (ContinuousMap.const M PUnit.unit)
  let q : TopCat.of PUnit.{u + 1} ⟶ TopCat.of M :=
    TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} c)
  let H : TopCat.Homotopy (p ≫ q) (𝟙 (TopCat.of M)) :=
    { toFun := fun x => T (x.1, x.2)
      continuous_toFun := hT.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := h0
      map_one_left := h1 }
  have hpq : q ≫ p = 𝟙 (TopCat.of PUnit.{u + 1}) := by
    ext x
  have : IsIso (C.map p) := by
    refine ⟨⟨C.map q, ?_, ?_⟩⟩
    · rw [← C.map_comp]
      exact (H.congr_homologyMap_singularChainComplexFunctor
        (ModuleCat.of ℝ (ULift.{u} ℝ)) k).trans (C.map_id _)
    · rw [← C.map_comp, hpq, C.map_id]
  exact (ConcreteCategory.isIso_iff_bijective (C.map p)).mp this

/-- A specified smooth contraction makes the canonical smooth-to-continuous homology map
bijective in every degree. -/
theorem smoothToSingularHomologyMap_bijective_of_contraction (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := I) (M := M) k) := by
  let p : M → PUnit.{u + 1} := fun _ => PUnit.unit
  have hp : ContMDiff I 𝓘(ℝ, PUnit.{u + 1}) ∞ p := contMDiff_const
  have hS := smoothHomologyMap_toPoint_bijective hT h0 h1 k
  have hC := singularHomologyMap_toPoint_bijective hT h0 h1 k
  have hP := smoothToSingularHomologyMap_bijective_of_totallyDisconnected
    (I := 𝓘(ℝ, PUnit.{u + 1})) (M := PUnit.{u + 1}) k
  constructor
  · intro x y hxy
    apply hS.1
    apply hP.1
    rw [smoothToSingularHomologyMap_natural p hp, smoothToSingularHomologyMap_natural p hp,
      hxy]
  · intro y
    obtain ⟨z, hz⟩ := hP.2
      ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).map
          (TopCat.ofHom (ContinuousMap.const M (PUnit.unit : PUnit.{u + 1})))) y)
    obtain ⟨x, hx⟩ := hS.2 z
    refine ⟨x, hC.1 ?_⟩
    exact (smoothToSingularHomologyMap_natural p hp k x).symm.trans
      ((congrArg (smoothToSingularHomologyMap k) hx).trans hz)

/-- The canonical comparison equivalence on a smoothly contractible manifold. -/
def smoothToSingularHomologyEquivOfContraction (k : ℕ) :
    smoothSingularHomology I M k ≃ₗ[ℝ]
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℝ) k).obj
        (ModuleCat.of ℝ (ULift.{u} ℝ))).obj (TopCat.of M)) :=
  LinearEquiv.ofBijective (smoothToSingularHomologyMap k)
    (smoothToSingularHomologyMap_bijective_of_contraction hT h0 h1 k)

@[simp] theorem smoothToSingularHomologyEquivOfContraction_apply (k : ℕ)
    (z : smoothSingularHomology I M k) :
    smoothToSingularHomologyEquivOfContraction hT h0 h1 k z =
      smoothToSingularHomologyMap k z := rfl

/-- Degree-zero smooth homology of a smoothly contractible manifold is the coefficient field,
normalized by the coefficient-one point class. -/
def smoothSingularHomologyZeroEquivOfContraction : smoothSingularHomology I M 0 ≃ₗ[ℝ] ℝ :=
  let α₁ : (smoothCoboundary (I := I) (M := M) 0).ker :=
    ⟨fun _ => 1, LinearMap.mem_ker.mpr (smoothCoboundary_zero_const 1)⟩
  { toFun := kroneckerPairing I M 0 (smoothCocycleClass 0 α₁)
    map_add' := map_add _
    map_smul' := map_smul _
    invFun := fun a => a • smoothPointClass c
    left_inv := fun z => by
      apply Module.eval_apply_injective ℝ
      apply LinearMap.ext
      intro φ
      obtain ⟨β, rfl⟩ := kroneckerPairing_surjective (I := I) (M := M) 0 φ
      obtain ⟨α, rfl⟩ := smoothCocycleClass_surjective 0 β
      change kroneckerPairing I M 0 (smoothCocycleClass 0 α)
        (kroneckerPairing I M 0 (smoothCocycleClass 0 α₁) z • smoothPointClass c) =
          kroneckerPairing I M 0 (smoothCocycleClass 0 α) z
      rw [map_smul, kroneckerPairing_smoothPointClass]
      have hα : α = (α : SmoothCochain I M 0) (SmoothSimplex.const c 0) • α₁ := by
        apply Subtype.ext
        rw [smoothCocycle_zero_eq_const_of_contraction hT h0 h1 α
          (LinearMap.mem_ker.mp α.property)]
        funext σ
        exact (mul_one _).symm
      conv_rhs => rw [hα, map_smul, map_smul, LinearMap.smul_apply]
      exact mul_comm _ _
    right_inv := fun a => by
      rw [map_smul, kroneckerPairing_smoothPointClass]
      exact mul_one a }

/-- The inverse degree-zero equivalence sends a scalar to that multiple of the point class. -/
@[simp] theorem smoothSingularHomologyZeroEquivOfContraction_symm_apply (a : ℝ) :
    (smoothSingularHomologyZeroEquivOfContraction hT h0 h1).symm a =
      a • smoothPointClass c := rfl

/-- The base point is the normalized degree-zero generator. -/
@[simp] theorem smoothSingularHomologyZeroEquivOfContraction_smoothPointClass :
    smoothSingularHomologyZeroEquivOfContraction hT h0 h1 (smoothPointClass c) = 1 := by
  exact kroneckerPairing_smoothPointClass _ _

end Contraction

section StarShaped

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : TopologicalSpace.Opens E} {c : E}

/-- On a star-shaped open set the canonical smooth-to-continuous map is bijective in every degree. -/
theorem smoothToSingularHomologyMap_bijective_of_starConvex
    (hU : StarConvex ℝ c (U : Set E)) (hc : c ∈ U) (k : ℕ) :
    Function.Bijective (smoothToSingularHomologyMap (I := 𝓘(ℝ, E)) (M := U) k) :=
  smoothToSingularHomologyMap_bijective_of_contraction (contMDiff_starContraction hU)
    (starContraction_zero hU hc) (starContraction_one hU) k

end StarShaped

end IndexTheory.DeRham
