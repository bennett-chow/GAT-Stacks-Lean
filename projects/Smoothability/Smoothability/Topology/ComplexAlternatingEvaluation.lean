/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.BundleAlternatingEvaluation
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-! # Real smooth evaluation of complex alternating bundle forms -/

public section
open Bundle Filter
open scoped Manifold Topology ContDiff
namespace Smoothability
variable {ι B F : Type*} [Fintype ι]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {E : B → Type*} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
  {EB HB EM HM M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace B] [ChartedSpace HB B] [FiberBundle F E] [VectorBundle ℂ F E]
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
  {b : M → B} {s : Set M} {x₀ : M} {n : ℕ∞ω}
  {η : ∀ x, E (b x) [⋀^ι]→L[ℂ] ℂ} {v : ι → ∀ x, E (b x)}

/-- A complex alternating form and its arguments may vary smoothly over a real base. -/
theorem contMDiffWithinAt_complexBundleAlternating_eval
    (hη : ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F [⋀^ι]→L[ℂ] ℂ)) n
      (fun x => TotalSpace.mk' (F [⋀^ι]→L[ℂ] ℂ)
        (E := fun y => E y [⋀^ι]→L[ℂ] ℂ) (b x) (η x)) s x₀)
    (hv : ∀ i, ContMDiffWithinAt IM (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F (b x) (v i x)) s x₀) :
    ContMDiffWithinAt IM 𝓘(ℝ, ℂ) n (fun x => η x (fun i => v i x)) s x₀ := by
  have hη' := contMDiffWithinAt_totalSpace.mp hη
  have hv' i := (contMDiffWithinAt_totalSpace.mp (hv i)).2
  have heval : ContDiffAt ℝ n
      (fun p : (F [⋀^ι]→L[ℂ] ℂ) × (ι → F) => p.1 p.2)
      (ContinuousAlternatingMap.inCoordinates F ℂ (E₁ := E) (E₂ := Bundle.Trivial B ℂ)
        (b x₀) (b x₀) (b x₀) (b x₀) (η x₀),
          fun i => (trivializationAt F E (b x₀) ⟨b x₀, v i x₀⟩).2) :=
    ContinuousAlternatingMap.cpolynomialAt_apply.contDiffAt.restrict_scalars ℝ
  have h := heval.comp_contMDiffWithinAt (f := fun x =>
    (ContinuousAlternatingMap.inCoordinates F ℂ (E₁ := E) (E₂ := Bundle.Trivial B ℂ)
      (b x₀) (b x) (b x₀) (b x) (η x),
        fun i => (trivializationAt F E (b x₀) ⟨b x, v i x⟩).2))
      (hη'.2.prodMk_space (contMDiffWithinAt_pi_module_iff.mpr hv'))
  let e := trivializationAt F E (b x₀)
  have heq : (fun x => η x (fun i => v i x)) =ᶠ[𝓝[s] x₀]
      (fun x => ContinuousAlternatingMap.inCoordinates F ℂ
        (E₁ := E) (E₂ := Bundle.Trivial B ℂ)
        (b x₀) (b x) (b x₀) (b x) (η x)
          (fun i => (e ⟨b x, v i x⟩).2)) := by
    filter_upwards [hη'.1.continuousWithinAt (e.open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt F E (b x₀)))] with x hx
    simp only [ContinuousAlternatingMap.inCoordinates,
      Bundle.Trivial.eq_trivialization B ℂ (trivializationAt ℂ (Bundle.Trivial B ℂ) (b x₀)),
      Bundle.Trivial.continuousLinearMapAt_trivialization,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
      ContinuousLinearMap.id_apply]
    congr 1
    funext i
    change v i x = e.symmL ℂ (b x) ((e ⟨b x, v i x⟩).2)
    rw [e.symmL_apply hx, e.symm_apply_apply_mk hx]
  apply h.congr_of_eventuallyEq heq
  simp only [ContinuousAlternatingMap.inCoordinates,
    Bundle.Trivial.eq_trivialization B ℂ (trivializationAt ℂ (Bundle.Trivial B ℂ) (b x₀)),
    Bundle.Trivial.continuousLinearMapAt_trivialization,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.compContinuousAlternatingMap_coe, Function.comp_apply,
    ContinuousLinearMap.id_apply]
  congr 1
  funext i
  change v i x₀ = e.symmL ℂ (b x₀) ((e ⟨b x₀, v i x₀⟩).2)
  rw [e.symmL_apply (mem_baseSet_trivializationAt F E (b x₀)),
    e.symm_apply_apply_mk (mem_baseSet_trivializationAt F E (b x₀))]

/-- Real smooth complex alternating-bundle evaluation on any set and over any base map. -/
theorem contMDiffOn_complexBundleAlternating_eval
    (hη : ContMDiffOn IM (IB.prod 𝓘(ℝ, F [⋀^ι]→L[ℂ] ℂ)) n
      (fun x => TotalSpace.mk' (F [⋀^ι]→L[ℂ] ℂ)
        (E := fun y => E y [⋀^ι]→L[ℂ] ℂ) (b x) (η x)) s)
    (hv : ∀ i, ContMDiffOn IM (IB.prod 𝓘(ℝ, F)) n
      (fun x => TotalSpace.mk' F (b x) (v i x)) s) :
    ContMDiffOn IM 𝓘(ℝ, ℂ) n (fun x => η x (fun i => v i x)) s :=
  fun x hx => contMDiffWithinAt_complexBundleAlternating_eval (hη x hx) (fun i => hv i x hx)

end Smoothability
