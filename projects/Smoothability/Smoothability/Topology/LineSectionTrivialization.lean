/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.LineSectionCoordinates

/-! # A nonzero continuous section trivializes the actual topological line bundle -/

public section
noncomputable section

open Bundle Filter Topology

namespace Smoothability

variable {K B F : Type*} [NontriviallyNormedField K] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace K F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module K (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle K F E]
variable (e₀ : F ≃L[K] K) (s : ∀ x, E x) (hs : ∀ x, s x ≠ 0)
  (hsC : Continuous fun x => TotalSpace.mk' F x (s x))

include hsC

/-- The coefficient of a vector in the actual nonzero section varies continuously on the
original total space; fixed local bundle charts prove continuity of the normalized ratio. -/
theorem continuous_lineSectionCoefficient :
    Continuous fun v : TotalSpace F E => lineSectionFiberEquiv e₀ s hs v.proj v.2 := by
  apply continuous_iff_continuousAt.mpr
  intro v
  let e := trivializationAt F E v.proj
  have hv : v ∈ e.source := FiberBundle.mem_trivializationAt_proj_source
  have hb : v.proj ∈ e.baseSet := e.mem_source.mp hv
  have hvs : TotalSpace.mk' F v.proj (s v.proj) ∈ e.source := e.mem_source.mpr hb
  have heC : ContinuousAt e v :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hv)
  have hesC : ContinuousAt e (TotalSpace.mk' F v.proj (s v.proj)) :=
    e.continuousOn.continuousAt (e.open_source.mem_nhds hvs)
  have hsec : Continuous (fun z : TotalSpace F E => TotalSpace.mk' F z.proj (s z.proj)) :=
    hsC.comp (FiberBundle.continuous_proj F E)
  have hn : e₀ (e ⟨v.proj, s v.proj⟩).2 ≠ 0 := by
    exact ((e.continuousLinearEquivAt K v.proj hb).trans e₀).map_ne_zero_iff.mpr (hs v.proj)
  have hc : ContinuousAt (fun z : TotalSpace F E =>
      e₀ (e z).2 / e₀ (e ⟨z.proj, s z.proj⟩).2) v :=
    (e₀.continuous.continuousAt.comp heC.snd).div
      (e₀.continuous.continuousAt.comp
        (hesC.comp (f := fun z : TotalSpace F E =>
          TotalSpace.mk' F z.proj (s z.proj)) hsec.continuousAt).snd) hn
  apply hc.congr
  filter_upwards [e.open_source.mem_nhds hv] with z hz
  exact (lineSectionFiberEquiv_chart e₀ s hs e z.proj (e.mem_source.mp hz) z.2).symm

/-- A nowhere-zero continuous section gives a global homeomorphism of the original total
space with the product of the base and the scalar field. -/
@[expose] def lineSectionTotalHomeomorph : TotalSpace F E ≃ₜ B × K where
  toFun v := (v.proj, lineSectionFiberEquiv e₀ s hs v.proj v.2)
  invFun p := ⟨p.1, p.2 • s p.1⟩
  left_inv v := by
    cases v with
    | mk x v =>
      change (⟨x, lineSectionFiberEquiv e₀ s hs x v • s x⟩ : TotalSpace F E) = ⟨x, v⟩
      rw [lineSectionFiberEquiv_smul_section]
  right_inv p := by
    change (p.1, lineSectionFiberEquiv e₀ s hs p.1 (p.2 • s p.1)) = p
    apply Prod.ext
    · rfl
    exact (lineSectionFiberEquiv e₀ s hs p.1).apply_symm_apply p.2
  continuous_toFun := (FiberBundle.continuous_proj F E).prodMk
    (continuous_lineSectionCoefficient e₀ s hs hsC)
  continuous_invFun := continuous_snd.smul_totalSpace (hsC.comp continuous_fst)

/-- The global trivialization retains the original base projection. -/
theorem lineSectionTotalHomeomorph_fst (v : TotalSpace F E) :
    (lineSectionTotalHomeomorph e₀ s hs hsC v).1 = v.proj := rfl

/-- Its second coordinate is the actual normalized fibrewise continuous linear isomorphism. -/
theorem lineSectionTotalHomeomorph_snd (v : TotalSpace F E) :
    (lineSectionTotalHomeomorph e₀ s hs hsC v).2 = lineSectionFiberEquiv e₀ s hs v.proj v.2 := rfl

end Smoothability
