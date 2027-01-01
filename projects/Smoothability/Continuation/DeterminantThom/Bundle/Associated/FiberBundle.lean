import Continuation.DeterminantThom.Bundle.Principal.Defs
import Continuation.DeterminantThom.Bundle.Associated.Topology
import Mathlib.Topology.VectorBundle.Basic

/-! # Principal and associated-bundle constructions
Selected original declarations with fixed source provenance. -/

noncomputable section

open Set Bundle
open scoped Topology

namespace Bundle.Pretrivialization

variable {k G B W : Type*} [Semiring k] [Group G]
  [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace W]
  [AddCommMonoid W] [Module k W]
  {P : B → Type*} [∀ x, Torsor G (P x)] [TopologicalSpace (TotalSpace G P)]

def associated (ρ : Representation k G W) (e : Trivialization G (π G P)) :
    Pretrivialization W (π W (fun x => P x →ₑ[ρ] W)) where
  toFun z := (z.1, z.2 (e.principalSection z.1))
  invFun z := ⟨z.1, (ρ.evalLinearEquiv (e.principalSection z.1)).symm z.2⟩
  source := TotalSpace.proj ⁻¹' e.baseSet
  target := e.baseSet ×ˢ univ
  map_source' := fun _ h => ⟨h, mem_univ _⟩
  map_target' := fun _ h => h.1
  left_inv' := fun ⟨x, v⟩ _ => by
    simp only [TotalSpace.mk_inj]
    exact (ρ.evalLinearEquiv (e.principalSection x)).symm_apply_apply v
  right_inv' := fun ⟨x, w⟩ _ => by
    simp only [Prod.mk_right_inj]
    exact (ρ.evalLinearEquiv (e.principalSection x)).apply_symm_apply w
  open_target := e.open_baseSet.prod isOpen_univ
  baseSet := e.baseSet
  open_baseSet := e.open_baseSet
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance associated.isLinear (ρ : Representation k G W) (e : Trivialization G (π G P)) :
    (associated ρ e).IsLinear k where
  linear _ _ :=
    { map_add _ _ := rfl
      map_smul _ _ := rfl }

@[simp]
theorem associated_apply (ρ : Representation k G W) (e : Trivialization G (π G P))
    (z : TotalSpace W (fun x => P x →ₑ[ρ] W)) :
    associated ρ e z = (z.1, z.2 (e.principalSection z.1)) := rfl

@[simp]
theorem associated_symm_apply (ρ : Representation k G W) (e : Trivialization G (π G P))
    (z : B × W) :
    (associated ρ e).toPartialEquiv.symm z =
      ⟨z.1, (ρ.evalLinearEquiv (e.principalSection z.1)).symm z.2⟩ := rfl

theorem associated_coordChange (ρ : Representation k G W)
    (e e' : Trivialization G (π G P)) (z : B × W) :
    associated ρ e ((associated ρ e').toPartialEquiv.symm z) =
      (z.1, ρ (e.principalSection z.1 /ₛ e'.principalSection z.1) z.2) := rfl

end Bundle.Pretrivialization

namespace Representation

variable {k G B W : Type*} [Semiring k] [Group G]
  [TopologicalSpace G] [TopologicalSpace B]
  [AddCommMonoid W] [TopologicalSpace W] [Module k W]
  {P : B → Type*} [∀ x, Torsor G (P x)] [∀ x, TopologicalSpace (P x)]
  [TopologicalSpace (TotalSpace G P)] [FiberBundle G P] [IsPrincipalBundle P]

def associatedFiberPrebundle (ρ : Representation k G W)
    (hρ : Continuous (fun z : G × W => ρ z.1 z.2)) :
    FiberPrebundle W (fun x => P x →ₑ[ρ] W) where
  pretrivializationAtlas :=
    {e | ∃ (p : Trivialization G (π G P)), MemTrivializationAtlas p ∧
      e = Pretrivialization.associated ρ p}
  pretrivializationAt x :=
    Pretrivialization.associated ρ (trivializationAt G P x)
  mem_base_pretrivializationAt x := mem_baseSet_trivializationAt G P x
  pretrivialization_mem_atlas x := ⟨trivializationAt G P x, inferInstance, rfl⟩
  continuous_trivChange := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    let := he
    let := he'
    rw [Pretrivialization.target_inter_preimage_symm_source_eq]
    have h := e'.continuousOn_principalSection_sdiv e
    have hg : ContinuousOn
        (fun z : B × W => e.principalSection z.1 /ₛ e'.principalSection z.1)
        ((e.baseSet ∩ e'.baseSet) ×ˢ univ) :=
      h.comp continuousOn_fst (fun z hz => ⟨hz.1.2, hz.1.1⟩)
    have ha := hρ.comp_continuousOn (hg.prodMk continuousOn_snd)
    exact (continuousOn_fst.prodMk ha).congr
      (fun z _ => Pretrivialization.associated_coordChange ρ e e' z)
  totalSpaceMk_isInducing := by
    intro x
    let e := ρ.evalContinuousLinearEquiv (fun g => hρ.comp (continuous_const.prodMk continuous_id))
      ((trivializationAt G P x).principalSection x)
    exact Topology.isInducing_const_prod.mpr e.toHomeomorph.isInducing

def associatedTrivialization (ρ : Representation k G W)
    (hρ : Continuous (fun z : G × W => ρ z.1 z.2))
    (e : Trivialization G (π G P)) [MemTrivializationAtlas e] :
    @Trivialization B W _ _ _ (ρ.associatedFiberPrebundle (P := P) hρ).totalSpaceTopology
      (π W (fun x => P x →ₑ[ρ] W)) :=
  (ρ.associatedFiberPrebundle hρ).trivializationOfMemPretrivializationAtlas
    ⟨e, inferInstance, rfl⟩

instance associatedTrivialization.isLinear (ρ : Representation k G W)
    (hρ : Continuous (fun z : G × W => ρ z.1 z.2))
    (e : Trivialization G (π G P)) [MemTrivializationAtlas e] :
    letI := (ρ.associatedFiberPrebundle (P := P) hρ).totalSpaceTopology
    (ρ.associatedTrivialization hρ e).IsLinear k := by
  let := (ρ.associatedFiberPrebundle (P := P) hρ).totalSpaceTopology
  exact { linear := fun _ _ => { map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl } }

@[simp]
theorem associatedTrivialization_apply (ρ : Representation k G W)
    (hρ : Continuous (fun z : G × W => ρ z.1 z.2))
    (e : Trivialization G (π G P)) [MemTrivializationAtlas e]
    (z : TotalSpace W (fun x => P x →ₑ[ρ] W)) :
    ρ.associatedTrivialization hρ e z = (z.1, z.2 (e.principalSection z.1)) := rfl

theorem associatedTrivialization_coordChangeL_apply (ρ : Representation k G W)
    (hρ : Continuous (fun z : G × W => ρ z.1 z.2))
    (e e' : Trivialization G (π G P)) [MemTrivializationAtlas e] [MemTrivializationAtlas e']
    {x : B} (hx : x ∈ e.baseSet ∩ e'.baseSet) (w : W) :
    let _ := (ρ.associatedFiberPrebundle (P := P) hρ).totalSpaceTopology
    (Trivialization.coordChangeL k (ρ.associatedTrivialization hρ e)
      (ρ.associatedTrivialization hρ e') x) w =
      ρ (e'.principalSection x /ₛ e.principalSection x) w := by
  let _ := (ρ.associatedFiberPrebundle (P := P) hρ).totalSpaceTopology
  have hx' : x ∈ (ρ.associatedTrivialization hρ e).baseSet ∩
      (ρ.associatedTrivialization hρ e').baseSet := by
    change x ∈ e.baseSet ∩ e'.baseSet
    exact hx
  rw [Bundle.Trivialization.coordChangeL_apply' _ _ hx']
  change ((ρ.associatedTrivialization hρ e')
      ((ρ.associatedTrivialization hρ e).toOpenPartialHomeomorph.symm (x, w))).2 = _
  convert congrArg Prod.snd
      (Bundle.Pretrivialization.associated_coordChange ρ e' e (x, w)) using 1
  rfl

end Representation
