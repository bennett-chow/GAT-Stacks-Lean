/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic

/-! # Covariant differentiation of finite weighted sections

The supplied connection and actual finite family are retained.
-/
noncomputable section

open Bundle
open scoped Manifold ContDiff Topology BigOperators

namespace CovariantDerivative

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [∀ x, IsTopologicalAddGroup (W x)]
  [∀ x, ContinuousSMul 𝕜 (W x)] [FiberBundle F W] [VectorBundle 𝕜 F W]

/-- Differentiate a finite weighted sum of actual sections at one point.
Only the finitely many summands must be differentiable; the sum's
differentiability follows from the existing section operations. -/
theorem apply_finset_sum_smul (cov : CovariantDerivative I F W)
    {ι : Type*} (s : Finset ι) (φ : ι → M → 𝕜) (V : ι → (x : M) → W x)
    {x : M} (X : TangentSpace I x)
    (hφ : ∀ i ∈ s, MDifferentiableAt I 𝓘(𝕜, 𝕜) (φ i) x)
    (hV : ∀ i ∈ s, MDifferentiableAt I (I.prod 𝓘(𝕜, F))
      (fun y => (⟨y, V i y⟩ : TotalSpace F W)) x) :
    cov (fun y => ∑ i ∈ s, φ i y • V i y) x X =
      ∑ i ∈ s, (mvfderiv I (φ i) x X • V i x + φ i x • cov (V i) x X) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      change cov (0 : (y : M) → W y) x X = 0
      simp only [cov.isCovariantDerivativeOnUniv.zero, zero_apply]
  | @insert i s hi ih =>
      have hφi := hφ i (Finset.mem_insert_self i s)
      have hVi := hV i (Finset.mem_insert_self i s)
      have hφs : ∀ j ∈ s, MDifferentiableAt I 𝓘(𝕜, 𝕜) (φ j) x :=
        fun j hj => hφ j (Finset.mem_insert_of_mem hj)
      have hVs : ∀ j ∈ s, MDifferentiableAt I (I.prod 𝓘(𝕜, F))
          (fun y => (⟨y, V j y⟩ : TotalSpace F W)) x :=
        fun j hj => hV j (Finset.mem_insert_of_mem hj)
      have hterm : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
          (fun y => (⟨y, φ i y • V i y⟩ : TotalSpace F W)) x :=
        hφi.smul_section hVi
      have hsum : MDifferentiableAt I (I.prod 𝓘(𝕜, F))
          (fun y => (⟨y, ∑ j ∈ s, φ j y • V j y⟩ : TotalSpace F W)) x :=
        MDifferentiableAt.sum_section fun j hj => (hφs j hj).smul_section (hVs j hj)
      have hsplit : (fun y => ∑ j ∈ insert i s, φ j y • V j y) =
          (fun y => φ i y • V i y) + (fun y => ∑ j ∈ s, φ j y • V j y) := by
        funext y
        simp only [Finset.sum_insert hi, Pi.add_apply]
      have hleib : cov (fun y => φ i y • V i y) x X =
          mvfderiv I (φ i) x X • V i x + φ i x • cov (V i) x X := by
        have h := congrArg (fun A : TangentSpace I x →L[𝕜] W x => A X)
          (cov.isCovariantDerivativeOnUniv.leibniz hVi hφi)
        simpa only [Pi.smul_def', add_apply, smul_apply,
          ContinuousLinearMap.smulRight_apply, add_comm] using h
      rw [hsplit, cov.isCovariantDerivativeOnUniv.add hterm hsum,
        add_apply, hleib, ih hφs hVs, Finset.sum_insert hi]

end CovariantDerivative
end
