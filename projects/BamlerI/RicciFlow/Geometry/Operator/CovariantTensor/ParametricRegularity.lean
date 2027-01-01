/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Tensor.RSTensor.Coordinates.BundleBasis
import DifferentialGeometry.Tensor.Multilinear.Bundle.Basis
/-! # Smoothness criteria for actual tensor families -/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.TensorLieDeriv
open DifferentialGeometry.Tensor.Multilinear
namespace RicciFlow.Geometry.Operator
variable {E H M F G P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace P] [ChartedSpace G P]


/-- Local smooth tensor evaluations reconstruct smoothness over a varying base. -/
theorem contMDiffAt_tensorFamily_of_local_evaluations
    {s : ℕ} {b : P → M} (A : (p : P) → Tensor0SSpace s I (b p)) {p₀ : P}
    (hb : ContMDiffAt J I ∞ b p₀)
    (heval : ∀ v : Fin s → E,
      ContMDiffAt J 𝓘(ℝ) ∞
        (fun p => A p (fun i => (trivializationAt E (TangentSpace I) (b p₀)).symmL ℝ
          (b p) (v i))) p₀) :
    ContMDiffAt J (I.prod 𝓘(ℝ, Tensor0SModel s ℝ E)) ∞
      (fun p => (⟨b p, A p⟩ : TotalSpace (Tensor0SModel s ℝ E)
        (fun x => Tensor0SSpace s I x))) p₀ := by
  classical
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hb, ?_⟩
  let e := trivializationAt (Tensor0SModel s ℝ E) (fun x : M => Tensor0SSpace s I x) (b p₀)
  let B := DifferentialGeometry.Tensor.Multilinear.continuousMultilinearMapBasis
    (Module.finBasis ℝ E) s
  have hc : ContMDiffAt J 𝓘(ℝ, (Fin s → Fin (Module.finrank ℝ E)) → ℝ) ∞
      (fun p => B.equivFunL (e ⟨b p, A p⟩).2) p₀ := by
    rw [contMDiffAt_pi_space]
    intro σ
    change ContMDiffAt J 𝓘(ℝ) ∞
      (fun p => B.repr (e ⟨b p, A p⟩).2 σ) p₀
    simpa only [B, e, DifferentialGeometry.Tensor.Multilinear.continuousMultilinearMap_basis_repr,
      Tensor0SSpace.trivializationAt_apply] using heval (fun i => (Module.finBasis ℝ E) (σ i))
  have hs := (B.equivFunL.symm.toContinuousLinearMap.contMDiffAt).comp p₀ hc
  apply hs.congr_of_eventuallyEq
  filter_upwards with p
  simp only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem contMDiffOn_of_basis_coordinates
    {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Finite ι]
    (B : Module.Basis ι ℝ V) {S : Set P} (A : P → V)
    (hA : ∀ i, ContMDiffOn J 𝓘(ℝ) ∞ (fun p => B.repr (A p) i) S) :
    ContMDiffOn J 𝓘(ℝ,V) ∞ A S := by
  let : Fintype ι := Fintype.ofFinite ι
  have hs : ContMDiffOn J 𝓘(ℝ,V) ∞ (fun p => ∑ i, B.repr (A p) i • B i) S :=
    contMDiffOn_finsetSum (fun i _ => (hA i).smul contMDiffOn_const)
  simpa only [B.sum_repr] using hs

/-- All actual fiber evaluations detect smoothness of a tensor-valued parameter family. -/
theorem contMDiffOn_tensorFiber_of_eval {q : ℕ} {x : M} {S : Set P}
    (A : P → Tensor0SSpace q I x)
    (hA : ∀ slots : Fin q → TangentSpace I x,
      ContMDiffOn J 𝓘(ℝ) ∞ (fun p => A p slots) S) :
    @ContMDiffOn ℝ _ F _ _ G _ J P _ _
      (Tensor0SSpace q I x) (tensor0SSpaceNormedAddCommGroup q x)
      (tensor0SSpaceNormedSpace q x) (Tensor0SSpace q I x) _
      (𝓘(ℝ, Tensor0SSpace q I x)) (Tensor0SSpace q I x) _ (chartedSpaceSelf _) ∞ A S := by
  classical
  let B := tensor0SBasis (I := I) (Module.finBasis ℝ (TangentSpace I x)) q
  apply contMDiffOn_of_basis_coordinates B
  intro σ
  simpa only [B, tensor0SBasis_repr, component0S_apply] using
    hA (fun i => (Module.finBasis ℝ (TangentSpace I x)) (σ i))
end RicciFlow.Geometry.Operator
