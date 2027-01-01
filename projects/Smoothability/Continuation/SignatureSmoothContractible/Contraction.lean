import Continuation.SignatureSmoothContractible.Homotopy
import Continuation.SignatureSmoothContractible.PointComparison
import Continuation.SignatureSmoothNaturality.Composition
import Continuation.SignatureSmoothNaturality.ForgetfulMap
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

/-! The actual forgetful homology map is an equivalence on a smoothly contractible space. -/

noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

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

end Contraction

end IndexTheory.DeRham
