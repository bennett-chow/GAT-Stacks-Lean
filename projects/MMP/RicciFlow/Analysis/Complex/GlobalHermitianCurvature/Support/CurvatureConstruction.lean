/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Complex.GlobalHermitianCurvature.Support.OriginalContract

/-! Uncompiled proof candidates. Every lemma below has an actual proof body;
no theorem depending on an unresolved construction is claimed as proved. -/
noncomputable section
open Bundle Set Manifold DifferentialGeometry ComplexManifold
open scoped TensorProduct ContDiff Manifold Topology BigOperators
open DifferentialGeometry.ComplexDifferential
open GlobalHermitianTensorPower GlobalHermitianTensorMetric
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open HermitianCurvatureGeometry

namespace HermitianCurvatureCandidates

/-! This is the actual local-to-global construction engine. It glues RAW native
alternating sections. Its overlap input is discharged by FrameDescent in the
geometric construction, never copied into CanonicalContract as a premise. -/
universe uE uM uI
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Native curvature-valued sections with the original tangent topology. -/
abbrev RawTwoForm := ∀ x : M, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ

/-- Smooth compatible local sections glue without paracompactness, compactness,
partitions of unity, a global frame, or a metric on the base. -/
def glueNativeForms {ι : Type uI} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (cover : ∀ x, ∃ i, x ∈ U i) (r : ι → RawTwoForm (E := E) (M := M))
    (hr : ∀ i, ContMDiffOn 𝓘(ℝ, E)
      ((𝓘(ℝ, E)).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x (r i x)) (U i))
    (compatible : ∀ i j x, x ∈ U i → x ∈ U j → r i x = r j x) :
    DifferentialForm 𝓘(ℝ, E) M 2 := by
  classical
  let chosen := fun x => Classical.choose (cover x)
  let t : RawTwoForm (E := E) (M := M) := fun x => r (chosen x) x
  refine ⟨t, ?_⟩
  intro x
  have hx : x ∈ U (chosen x) := Classical.choose_spec (cover x)
  apply ((hr (chosen x)).contMDiffAt ((hU (chosen x)).mem_nhds hx)).congr_of_eventuallyEq
  filter_upwards [(hU (chosen x)).mem_nhds hx] with y hy
  exact congrArg (fun v : TangentSpace 𝓘(ℝ, E) y [⋀^Fin 2]→L[ℝ] ℝ =>
    TotalSpace.mk' (E := fun y : M => TangentSpace 𝓘(ℝ, E) y [⋀^Fin 2]→L[ℝ] ℝ)
      (E [⋀^Fin 2]→L[ℝ] ℝ) y v)
      (compatible _ _ y (Classical.choose_spec (cover y)) hy)

/-- The glued form agrees with EVERY compatible chart, not just the selected one. -/
theorem glueNativeForms_apply {ι : Type uI} (U : ι → Set M) (hU : ∀ i, IsOpen (U i))
    (cover : ∀ x, ∃ i, x ∈ U i) (r : ι → RawTwoForm (E := E) (M := M))
    (hr : ∀ i, ContMDiffOn 𝓘(ℝ, E)
      ((𝓘(ℝ, E)).prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) x (r i x)) (U i))
    (compatible : ∀ i j x, x ∈ U i → x ∈ U j → r i x = r j x)
    (i : ι) {x : M} (hx : x ∈ U i) :
    glueNativeForms U hU cover r hr compatible x = r i x := by
  exact compatible _ i x (Classical.choose_spec (cover x)) hx

/-- Uniqueness is a cover argument in the original tangent fibres. -/
theorem form_unique_of_local {ι : Type uI} (U : ι → Set M)
    (cover : ∀ x, ∃ i, x ∈ U i) (R S : DifferentialForm 𝓘(ℝ, E) M 2)
    (h : ∀ i x, x ∈ U i → R x = S x) : R = S := by
  apply ContMDiffSection.ext
  intro x
  obtain ⟨i, hi⟩ := cover x
  exact h i x hi

section ActualChartFormula
universe uF uV
variable [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type uV} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)]

/-- Actual local nonzero frame vector from the ORIGINAL bundle trivialization.
The extension outside the baseSet is junk and no regularity there is used. -/
def chartFrame (qF : F ≃L[ℂ] ℂ) (x : M) (y : M) : V y :=
  (trivializationAt F V x).symmL ℂ y (qF.symm 1)

omit [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [VectorBundle ℝ F V] [∀ x, Module ℝ (V x)] in
/-- Nonvanishing holds on the genuine frame domain. -/
theorem chartFrame_ne_zero (qF : F ≃L[ℂ] ℂ) (x y : M)
    (hy : y ∈ (trivializationAt F V x).baseSet) : chartFrame (V := V) qF x y ≠ 0 := by
  have h := (trivializationAt F V x).continuousLinearMapAt_symmL (R := ℂ) hy (qF.symm 1)
  intro hz
  change (trivializationAt F V x).continuousLinearMapAt ℂ y
    (chartFrame (V := V) qF x y) = _ at h
  rw [hz, map_zero] at h
  have hz1 := congrArg qF h
  simp at hz1

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [∀ x, ContinuousConstSMul ℝ (V x)]
  [VectorBundle ℝ F V] [∀ x, Module ℝ (V x)] in
/-- The original holomorphic trivialization supplies a holomorphic nonzero frame. -/
theorem chartFrame_contMDiffOn (qF : F ≃L[ℂ] ℂ) (x : M) :
    ContMDiffOn 𝓘(ℂ, E) ((𝓘(ℂ, E)).prod 𝓘(ℂ, F)) ∞
      (fun y => TotalSpace.mk' F y (chartFrame (V := V) qF x y))
      (trivializationAt F V x).baseSet := by
  let e := trivializationAt F V x
  rw [e.contMDiffOn_iff (fun y hy => e.mem_source.mpr hy)]
  refine ⟨contMDiffOn_id, (contMDiffOn_const (c := qF.symm 1)).congr ?_⟩
  intro y hy
  change (e ⟨y, e.symmL ℂ y (qF.symm 1)⟩).2 = qF.symm 1
  rw [e.symmL_apply hy, e.apply_mk_symm hy]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [FiniteDimensional ℂ F] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The same original frame is real smooth with the actual compatible real structures. -/
theorem chartFrame_contMDiffOn_real (qF : F ≃L[ℂ] ℂ) (x : M) :
    ContMDiffOn 𝓘(ℝ, E) ((𝓘(ℝ, E)).prod 𝓘(ℝ, F)) ∞
      (fun y => TotalSpace.mk' F y (chartFrame (V := V) qF x y))
      (trivializationAt F V x).baseSet := by
  let := native_contMDiffVectorBundle_real (E := E) (F := F) V
  let e := trivializationAt F V x
  rw [e.contMDiffOn_iff (fun y hy => e.mem_source.mpr hy)]
  refine ⟨contMDiffOn_id, (contMDiffOn_const (c := qF.symm 1)).congr ?_⟩
  intro y hy
  change (e ⟨y, e.symmL ℂ y (qF.symm 1)⟩).2 = qF.symm 1
  rw [e.symmL_apply hy, e.apply_mk_symm hy]

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [FiniteDimensional ℂ F] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The physical metric weight of a holomorphic frame is real smooth on its domain. -/
theorem chartFrame_inner_contMDiffOn (h : Metric (E := E) (F := F) (V := V))
    (qF : F ≃L[ℂ] ℂ) (x : M) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => h.inner y (chartFrame qF x y) (chartFrame qF x y))
      (trivializationAt F V x).baseSet := by
  let := native_contMDiffVectorBundle_real (E := E) (F := F) V
  have hs := chartFrame_contMDiffOn_real (V := V) (E := E) qF x
  have ht := ContMDiffOn.clm_bundle_apply₂ (E₁ := V) (E₂ := V)
    (E₃ := fun _ : M => ℝ) (b := fun y : M => y) (ψ := h.inner)
    (v := chartFrame qF x) (w := chartFrame qF x) h.contMDiff.contMDiffOn hs hs
  intro y hy
  exact (contMDiffWithinAt_totalSpace.mp (ht y hy)).2

omit [IsManifold 𝓘(ℝ, E) ∞ M] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℂ, E)] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- Positivity is inherited from the native metric on the nonzero local frame. -/
theorem chartFrame_inner_pos (h : Metric (E := E) (F := F) (V := V))
    (qF : F ≃L[ℂ] ℂ) (x y : M) (hy : y ∈ (trivializationAt F V x).baseSet) :
    0 < h.inner y (chartFrame qF x y) (chartFrame qF x y) :=
  h.pos y _ (chartFrame_ne_zero qF x y hy)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  [FiniteDimensional ℂ F] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] in
/-- The true logarithmic frame weight is smooth on the frame domain. -/
theorem frameLogWeight_contMDiffOn (h : Metric (E := E) (F := F) (V := V))
    (qF : F ≃L[ℂ] ℂ) (x : M) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (fun y => -Real.log (h.inner y (chartFrame qF x y) (chartFrame qF x y)))
      (trivializationAt F V x).baseSet := by
  intro y hy
  have hl : ContDiffAt ℝ ∞ Real.log
      (h.inner y (chartFrame qF x y) (chartFrame qF x y)) :=
    Real.contDiffAt_log.mpr (chartFrame_inner_pos h qF x y hy).ne'
  exact (hl.contMDiffAt.comp_contMDiffWithinAt y
    (chartFrame_inner_contMDiffOn h qF x y hy)).neg

/-- Actual complex chart into the chosen finite-dimensional standard model.
qE is an auxiliary coordinate choice, not a curvature hypothesis. -/
def nativeChart (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (x : M) :
    M → Model (Module.finrank ℂ E) := fun y => qE (chartAt E x y)

/-- Actual inverse chart, used only on its chart target. -/
def nativeChartInv (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (x : M) :
    Model (Module.finrank ℂ E) → M := fun z => (chartAt E x).symm (qE.symm z)

/-- The local metric weight is calculated from original fibres and the true frame. -/
def chartWeight (h : Metric (E := E) (F := F) (V := V))
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) (x : M)
    (z : Model (Module.finrank ℂ E)) : ℝ :=
  let y := nativeChartInv qE x z
  (-Real.log (h.inner y (chartFrame qF x y) (chartFrame qF x y)))

/-- The proposed GLOBAL raw form has a literal value at every point.
Smoothness/frame independence/closedness are subsequent proof obligations,
not fields of this definition and not inputs to CanonicalContract. -/
def rawCurvature (h : Metric (E := E) (F := F) (V := V))
    (qE : E ≃L[ℂ] Model (Module.finrank ℂ E)) (qF : F ≃L[ℂ] ℂ) :
    RawTwoForm (E := E) (M := M) := fun x =>
  (ddC (chartWeight h qE qF x) (nativeChart qE x x)).compContinuousLinearMap
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Model (Module.finrank ℂ E)) (nativeChart qE x) x)
end ActualChartFormula
end HermitianCurvatureCandidates
