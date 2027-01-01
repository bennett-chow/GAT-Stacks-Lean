/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.SmoothCurvature

/-! Local scalar expressions for the actual native curvature. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry
open FCapacityPotentialRicciFlowProof FCapacityReferenceVolumeRicciProof

namespace HermitianCurvatureCandidates
universe uE uM uF uV
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]
/-- The compatible real smooth structure of the original complex manifold. -/
local instance localFormulaRealManifold : IsManifold 𝓘(ℝ, E) ∞ M := compatibleRealIsManifold


variable [FiniteDimensional ℂ E]

/-- The approved canonical dC is the same native one-form as the metric-free chart API. -/
theorem compatibleDdc_local (φ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    DifferentialForm.exteriorDerivative (compatibleDC φ) x ![v, w] =
      localDdc φ x v w := by
  have heq := eq_manifoldDc_of_apply (canonicalRealTangentJ (E := E) (M := M))
    φ.contMDiff (fun y u => compatibleDC_apply φ y u)
  rw [heq]
  exact manifoldDdc_eq_localDdc φ φ.contMDiff x v w

variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]


omit [IsScalarTower ℝ ℂ F] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, Module ℂ (V x)]
  [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] in
/-- Any genuine local nonzero holomorphic frame computes the same native curvature. -/
theorem curvature_localDdc_of_frame (h : Metric (E := E) (F := F) (V := V))
    (R : DifferentialForm 𝓘(ℝ, E) M 2) (hR : FrameLaw h R)
    {U : Set M} (hU : IsOpen U) (s : ∀ x, V x)
    (hs : ContMDiffOn 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞
      (fun y => TotalSpace.mk' F y (s y)) U)
    (hsn : ∀ y ∈ U, s y ≠ 0) {x : M} (hxU : x ∈ U)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    R x ![v, w] = localDdc (fun y => -Real.log (h.inner y (s y) (s y))) x v w := by
  let qE := modelIso E
  let e := linearChart qE x
  let W := e.target ∩ e.symm ⁻¹' U
  have hW := e.isOpen_inter_preimage_symm hU
  have hx := mem_linearChart_source qE x
  have hz : e x ∈ W := ⟨e.map_source hx, by
    simpa only [mem_preimage, e.left_inv hx] using hxU⟩
  have ha := (linearChart_symm_complex qE x).mono (inter_subset_left : W ⊆ e.target)
  have ht := hs.comp ha (fun y hy => hy.2)
  have heq := hR _ W hW e.symm ha (fun y => s (e.symm y)) ht
    (fun y hy => hsn (e.symm y) hy.2) (e x) hz
  rw [e.left_inv hx] at heq
  have hd : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) :=
    ⟨(isStandardChartFor_linearChart qE x).1.mdifferentiableOn (by simp),
      (isStandardChartFor_linearChart qE x).2.1.mdifferentiableOn (by simp)⟩
  have hinv := hd.symm_comp_deriv hx
  let t : Fin 2 → TangentSpace 𝓘(ℝ, E) x := ![v, w]
  have hval := congrArg (fun T : RealForm (Module.finrank ℂ E) 2 =>
    T (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x (t i))) heq
  have hv : (fun i => mfderiv 𝓘(ℝ, Model (Module.finrank ℂ E)) 𝓘(ℝ, E) e.symm (e x)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x (t i))) = t := by
    funext i
    exact congrArg (fun A : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x => A (t i)) hinv
  have hcoords : (fun i => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) e x (t i)) =
      ![qE v, qE w] := by
    funext i
    fin_cases i
    · exact mfderiv_linearChart_self qE x v
    · exact mfderiv_linearChart_self qE x w
  exact (congrArg (R x) hv).symm.trans (hval.trans
    (congrArg (ddC (fun y => -Real.log (h.inner (e.symm y) (s (e.symm y))
      (s (e.symm y)))) (e x)) hcoords))
end HermitianCurvatureCandidates
