/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic

/-! Joint local-coordinate regularity of kernels between two varying
bundle fibers, detected by their action on actual smooth sections. -/

noncomputable section
open Bundle Manifold Set FiberBundle DifferentialGeometry
open scoped Manifold Topology ContDiff

namespace RicciFlow.Geometry.Bundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable {F G B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace B] [ChartedSpace G B]

/-- Relative smoothness in operator coordinates, detected by smooth section images.
The parameter point belongs to the specified domain, which need not be open. -/
theorem contMDiffWithinAt_kernelCoordinates_of_apply
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
    [ContMDiffVectorBundle ∞ F₁ V₁ I]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    (amap bmap : B → M) (S : Set B) (p₀ : B) (hp₀ : p₀ ∈ S)
    (ha : ContMDiffWithinAt J I ∞ amap S p₀) (hb : ContMDiffWithinAt J I ∞ bmap S p₀)
    (φ : ∀ p : B, V₁ (amap p) →L[ℝ] V₂ (bmap p))
    (h : ∀ (Y : Cₛ^∞⟮I; F₁, V₁⟯),
      ContMDiffWithinAt J (I.prod 𝓘(ℝ, F₂)) ∞
        (fun p : B => TotalSpace.mk' F₂ (E := V₂) (bmap p) (φ p (Y (amap p)))) S p₀) :
    ContMDiffWithinAt J 𝓘(ℝ, F₁ →L[ℝ] F₂) ∞
      (fun p : B => ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂
        (amap p₀) (amap p) (bmap p₀) (bmap p) (φ p)) S p₀ := by
  let x₀ := amap p₀
  let y₀ := bmap p₀
  apply contMDiffWithinAt_clm_of_pointwise (IB := J) (X := B)
  intro v
  let e₁ := trivializationAt F₁ V₁ x₀
  let e₂ := trivializationAt F₂ V₂ y₀
  let b := Module.finBasis ℝ F₁
  have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt F₁ V₁ x₀
  have he₂ : y₀ ∈ e₂.baseSet := mem_baseSet_trivializationAt F₂ V₂ y₀
  have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
  have hφY : ∀ i, ContMDiffWithinAt J (I.prod 𝓘(ℝ, F₂)) ∞
      (fun p : B => TotalSpace.mk' F₂ (E := V₂) (bmap p) (φ p (Y i (amap p)))) S p₀ :=
    fun i => h (Y i)
  have hφY_fiber : ∀ i, ContMDiffWithinAt J 𝓘(ℝ, F₂) ∞
      (fun p : B => (e₂ ⟨bmap p, φ p (Y i (amap p))⟩).2) S p₀ := fun i => by
    have hi := (Bundle.contMDiffWithinAt_totalSpace (F := F₂) (E := V₂)).mp (hφY i)
    exact hi.2
  have hsum : ContMDiffWithinAt J 𝓘(ℝ, F₂) ∞
      (fun p : B => ∑ i, b.repr v i • (e₂ ⟨bmap p, φ p (Y i (amap p))⟩).2) S p₀ := by
    apply ContMDiffWithinAt.sum
    intro i _
    exact
      (contMDiffWithinAt_const (I := J) (I' := 𝓘(ℝ, ℝ))
        (c := (b.repr v i : ℝ))).smul (hφY_fiber i)
  refine hsum.congr_of_eventuallyEq_of_mem ?_ hp₀
  have h_base₁ : ∀ᶠ p : B in 𝓝[S] p₀, amap p ∈ e₁.baseSet :=
    ha.continuousWithinAt (e₁.open_baseSet.mem_nhds he₁)
  have h_base₂ : ∀ᶠ p : B in 𝓝[S] p₀, bmap p ∈ e₂.baseSet :=
    hb.continuousWithinAt (e₂.open_baseSet.mem_nhds he₂)
  have h_frame : ∀ᶠ p : B in 𝓝[S] p₀, ∀ i, (Y i) (amap p) = e₁.localFrame b i (amap p) := by
    have hYnhd : ∀ᶠ x in 𝓝 x₀, ∀ i, (Y i) x = e₁.localFrame b i x := hY
    exact ha.continuousWithinAt hYnhd
  filter_upwards [h_base₁, h_base₂, h_frame] with p hx₁ hx₂ hYp
  have hv_decomp : v = ∑ i, b.repr v i • b i := (b.sum_repr v).symm
  have h_inCoord : (ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂ x₀ (amap p) y₀ (bmap p) (φ p)) v =
      e₂.continuousLinearMapAt ℝ (bmap p) ((φ p) (e₁.symmL ℝ (amap p) v)) := rfl
  rw [h_inCoord]
  have h₁ : e₁.symmL ℝ (amap p) v = ∑ i, (b.repr v) i • e₁.symmL ℝ (amap p) (b i) := by
    conv_lhs => rw [hv_decomp]
    rw [map_sum]; congr 1; ext i; rw [map_smul]
  have h₂ : (φ p) (∑ i, (b.repr v) i • e₁.symmL ℝ (amap p) (b i)) =
      ∑ i, (b.repr v) i • (φ p) (e₁.symmL ℝ (amap p) (b i)) := by
    rw [map_sum]; congr 1; ext i; rw [map_smul]
  have h₃ : e₂.continuousLinearMapAt ℝ (bmap p)
        (∑ i, (b.repr v) i • (φ p) (e₁.symmL ℝ (amap p) (b i))) =
      ∑ i, (b.repr v) i • e₂.continuousLinearMapAt ℝ (bmap p)
        ((φ p) (e₁.symmL ℝ (amap p) (b i))) := by
    rw [map_sum]; congr 1; ext i; rw [map_smul]
  rw [h₁, h₂, h₃]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  have h_lf : e₁.symmL ℝ (amap p) (b i) = (Y i) (amap p) := by
    rw [hYp i]
    rw [Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
    exact e₁.symmL_apply hx₁ (b i)
  rw [h_lf]
  rw [Trivialization.continuousLinearMapAt_apply]
  exact congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e₂) hx₂) _

/-- Local smoothness of a two-point bundle kernel is detected by its action
on smooth initial sections. The parameter maps and all section images need
only be smooth at the point in question. Both endpoints may vary independently. -/
theorem contMDiffAt_kernelCoordinates_of_applyAt
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
    [ContMDiffVectorBundle ∞ F₁ V₁ I]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    (amap bmap : B → M) (p₀ : B)
    (ha : ContMDiffAt J I ∞ amap p₀) (hb : ContMDiffAt J I ∞ bmap p₀)
    (φ : ∀ p : B, V₁ (amap p) →L[ℝ] V₂ (bmap p))
    (h : ∀ (Y : Cₛ^∞⟮I; F₁, V₁⟯),
      ContMDiffAt J (I.prod 𝓘(ℝ, F₂)) ∞
        (fun p : B => TotalSpace.mk' F₂ (E := V₂) (bmap p) (φ p (Y (amap p)))) p₀) :
    ContMDiffAt J 𝓘(ℝ, F₁ →L[ℝ] F₂) ∞
      (fun p : B => ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂
        (amap p₀) (amap p) (bmap p₀) (bmap p) (φ p)) p₀ := by
  exact contMDiffWithinAt_univ.mp
    (contMDiffWithinAt_kernelCoordinates_of_apply amap bmap univ p₀ (mem_univ _)
      ha.contMDiffWithinAt hb.contMDiffWithinAt φ
      (fun Y => (h Y).contMDiffWithinAt))

/-- Smoothness of a two-point bundle kernel in operator coordinates follows
from smoothness of its action on every smooth initial section. Both endpoints
may vary independently; the conclusion includes all mixed parameter derivatives. -/
theorem contMDiffAt_kernelCoordinates_of_apply
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    {V₁ : M → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]
    [ContMDiffVectorBundle ∞ F₁ V₁ I]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {V₂ : M → Type*} [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)]
    [TopologicalSpace (TotalSpace F₂ V₂)] [∀ x, TopologicalSpace (V₂ x)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂]
    (amap bmap : B → M) (ha : ContMDiff J I ∞ amap) (hb : ContMDiff J I ∞ bmap)
    (φ : ∀ p : B, V₁ (amap p) →L[ℝ] V₂ (bmap p))
    (h : ∀ (Y : Cₛ^∞⟮I; F₁, V₁⟯),
      ContMDiff J (I.prod 𝓘(ℝ, F₂)) ∞
        (fun p : B => TotalSpace.mk' F₂ (E := V₂) (bmap p) (φ p (Y (amap p))))) :
    ∀ p₀ : B, ContMDiffAt J 𝓘(ℝ, F₁ →L[ℝ] F₂) ∞
      (fun p : B => ContinuousLinearMap.inCoordinates F₁ V₁ F₂ V₂
        (amap p₀) (amap p) (bmap p₀) (bmap p) (φ p)) p₀ := by
  intro p₀
  exact contMDiffAt_kernelCoordinates_of_applyAt amap bmap p₀ ha.contMDiffAt
    hb.contMDiffAt φ (fun Y => (h Y).contMDiffAt)

end RicciFlow.Geometry.Bundle
