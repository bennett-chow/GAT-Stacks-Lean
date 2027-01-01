/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ConnectionForm
import DifferentialGeometry.Bundle.TangentOpenRestriction
import DifferentialGeometry.Topology.Manifold.OpenSubtype

/-! # The connection form on an open subset of a vector space

In the uniformizing vector coordinates the tangent trivialization is the
identity. Consequently both the coefficients and the ordinary derivative of
a parallel field can be read in a fixed vector space.
-/
noncomputable section
open Set Filter TopologicalSpace Bundle Manifold DifferentialGeometry
open scoped Topology Manifold ContDiff
namespace RicciFlow.Geometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local notation "IE" => 𝓘(ℝ, E)
variable (U : Opens E) (o : U)
private abbrev frame := trivializationAt E (TangentSpace IE : U → Type _) o

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
private theorem openModel_mem_chart (x : U) : x ∈ (chartAt E o).source := by
  rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  exact mem_univ _

omit [FiniteDimensional ℝ E] in
private theorem openModel_mem_frame (x : U) : x ∈ (frame U o).baseSet := by
  rw [frame, TangentBundle.trivializationAt_baseSet]
  exact openModel_mem_chart U o x

omit [FiniteDimensional ℝ E] in
private theorem openModel_frame_eq_id (x : U) :
    (frame U o).continuousLinearMapAt ℝ x = (1 : E →L[ℝ] E) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core
    (openModel_mem_chart U o x),
    tangentCoordChange_opens (I := IE) _ _ _ (mem_univ _), TangentBundle.coordChange_model_space]

omit [FiniteDimensional ℝ E] in
private theorem openModel_frame_apply (x : U) (v : E) :
    ((frame U o) (⟨x,v⟩ : TangentBundle IE U)).2 = v := by
  have h := (frame U o).continuousLinearMapAt_apply_of_mem ℝ (openModel_mem_frame U o x)
    (v : TangentSpace IE x)
  rw [openModel_frame_eq_id] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
/-- Smoothness of a section on the open linear chart is ordinary smoothness
of its coordinate vector at every interior point. -/
theorem contDiffAt_extend_openModelField {n : ℕ∞ω}
    (σ : (y : U) → TangentSpace IE y) (x : U)
    (hσ : ContMDiffAt IE (ModelWithCorners.prod IE IE) n (T% σ) x) :
    ContDiffAt ℝ n (Function.extend Subtype.val (fun z : U => (σ z : E)) 0) (x : E) := by
  apply contMDiffAt_iff_contDiffAt.mp
  apply (contMDiffAt_subtype_iff (I := IE) (I' := IE) (U := U) (x := x)).mp
  have h := ((frame U x).contMDiffAt_section_iff (openModel_mem_frame U x x)).1 hσ
  have heq : (fun y : U => ((frame U x) (⟨y, σ y⟩ : TangentBundle IE U)).2) =
      (fun y : U => Function.extend Subtype.val (fun z : U => (σ z : E)) 0 (y : E)) := by
    funext y
    exact (openModel_frame_apply U x y (σ y)).trans (Subtype.val_injective.extend_apply _ _ y).symm
  rwa [← heq]

/-- The coefficients of a connection in the given open linear coordinates. -/
def openModelConnectionForm (D : CovariantDerivative IE E (TangentSpace IE : U → Type _))
    (x : U) : E →L[ℝ] E →L[ℝ] E :=
  (D.connectionForm (frame U o) x).comp
    (tangentSpaceModelContinuousLinearEquiv (I := IE) x).symm.toContinuousLinearMap

/-- The bilinear connection coefficients in the given vector coordinates
are smooth through the center of the uniformizer. -/
theorem contMDiffAt_openModelConnectionForm
    (D : CovariantDerivative IE E (TangentSpace IE : U → Type _))
    (hD : D.ContMDiffCovariantDerivative ∞) (x : U) :
    ContMDiffAt IE 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ (openModelConnectionForm U o D) x := by
  apply contMDiffAt_clm_of_pointwise
  intro v
  have hv : ContMDiffAt IE (ModelWithCorners.prod IE IE) ∞
      (fun y : U => (⟨y,v⟩ : TangentBundle IE U)) x := by
    apply ((frame U o).contMDiffAt_section_iff (openModel_mem_frame U o x)).2
    simpa only [openModel_frame_apply] using (contMDiffAt_const (c := v) (x := x))
  have hp := FiberBundle.continuous_proj E (TangentSpace IE : U → Type _)
  have ha := (D.contMDiffOn_connectionForm hD (frame U o)).contMDiffAt
    (((frame U o).open_baseSet.preimage hp).mem_nhds
      (show (⟨x,v⟩ : TangentBundle IE U).proj ∈ (frame U o).baseSet from openModel_mem_frame U o x))
  exact ha.comp x hv

/-- For a field in vector coordinates on an open subset, intrinsic
parallelism at a point gives its ordinary Fréchet derivative there. -/
theorem fderiv_eq_neg_openModelConnectionForm
    (D : CovariantDerivative IE E (TangentSpace IE : U → Type _)) (W : E → E) (x : U)
    (hW : DifferentiableAt ℝ W (x : E)) (hpar : D (fun y : U => W y) x = 0) :
    fderiv ℝ W (x : E) = -(openModelConnectionForm U o D x).flip (W x) := by
  let σ : (y : U) → TangentSpace IE y := fun y => W y
  have hval := (contMDiff_subtype_val (I := IE) (U := U) (n := ∞)).contMDiffAt
    (x := x) |>.mdifferentiableAt (by simp)
  have hd := hW.mdifferentiableAt.comp x hval
  have hσ : MDifferentiableAt IE (ModelWithCorners.prod IE IE) (T% σ) x := by
    apply ((frame U o).mdifferentiableAt_section_iff IE σ (openModel_mem_frame U o x)).2
    simpa only [openModel_frame_apply, σ, Function.comp_def] using hd
  ext v
  have h := D.covariant_derivative_coord (frame U o) (openModel_mem_frame U o x) hσ v
  simp only [openModel_frame_eq_id, σ, hpar] at h
  change 0 = mvfderiv IE (fun y : U => W y) x v + D.connectionForm (frame U o) x v (W x) at h
  have de : mvfderiv IE (fun y : U => W y) x v = fderiv ℝ W (x : E) v := by
    change mfderiv IE IE (W ∘ Subtype.val) x v = _
    rw [mfderiv_comp x hW.mdifferentiableAt hval]
    change mfderiv IE IE W (x : E) (mfderiv IE IE (Subtype.val : U → E) x v) = _
    exact (congrArg (mfderiv IE IE W (x : E))
      (mfderiv_subtype_val_apply (I := IE) U x v)).trans (DFunLike.congr_fun mfderiv_eq_fderiv v)
  change fderiv ℝ W (x : E) v = -(D.connectionForm (frame U o) x v (W x))
  rw [de] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end RicciFlow.Geometry
