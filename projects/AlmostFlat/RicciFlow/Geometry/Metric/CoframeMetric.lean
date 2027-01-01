/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Construction.Existence
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Bundle.ContinuousLinearMapSection.Basic
import DifferentialGeometry.Bundle.Hom

/-! # The smooth metric defined by a smooth coframe

Pointwise smoothness of every inverse frame field suffices to make the coframe
smooth as a bundle map. The induced metric uses the specified coefficient
inner product, with no change to its norm or the manifold's smooth structure.
-/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [FiniteDimensional ℝ L]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A coframe whose inverse constant fields are smooth is a smooth bundle map. -/
theorem contMDiff_coframe_of_inverse_fields
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (hX : ∀ v : L, ContMDiff I I.tangent ∞
      (fun x => (⟨x, (omega x).symm v⟩ : TangentBundle I M))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] L)) ∞
      (fun x => (⟨x, (omega x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] L)
        (fun x => TangentSpace I x →L[ℝ] L))) := by
  have hframe : ContMDiff I (I.prod 𝓘(ℝ, L →L[ℝ] E)) ∞
      (fun x => (⟨x, (omega x).symm.toContinuousLinearMap⟩ : TotalSpace (L →L[ℝ] E)
        (fun x => L →L[ℝ] TangentSpace I x))) := by
    intro p
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    apply contMDiffAt_clm_of_pointwise
    intro v
    have hh := (contMDiffAt_section (F := E) (E := TangentSpace I) p).mp (hX v p)
    simp only [ContinuousLinearMap.inCoordinates, Trivial.fiberBundle_trivializationAt',
      Trivial.symmL_trivialization, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    apply hh.congr_of_eventuallyEq
    filter_upwards [(trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I) p)] with x hx
    exact congrArg (fun f => f ((omega x).symm v))
      ((trivializationAt E (TangentSpace I) p).coe_linearMapAt_of_mem (R := ℝ) hx)
  have hi := hframe.clm_bundle_inverse
    (fun x => show (omega x).symm.toContinuousLinearMap.IsInvertible from ⟨_, rfl⟩)
  simpa only [ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.symm_symm] using hi

private def coframeInner
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  (ContinuousLinearMap.precomp ℝ (omega x).toContinuousLinearMap).comp
    ((innerSL ℝ).comp (omega x).toContinuousLinearMap)

omit [FiniteDimensional ℝ L] in
private theorem contMDiff_coframeInner
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] L)) ∞
      (fun x => (⟨x, (omega x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] L)
        (fun x => TangentSpace I x →L[ℝ] L)))) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => (⟨x, coframeInner omega x⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) := by
  apply contMDiff_continuousLinearMap_section_of_apply
    (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
  intro Y
  apply contMDiff_continuousLinearMap_section_of_apply (V₂ := fun _ : M => ℝ)
  intro Z
  have hY := homega.clm_bundle_apply Y.contMDiff
  have hZ := homega.clm_bundle_apply Z.contMDiff
  have hY' : ContMDiff I 𝓘(ℝ, L) ∞ (fun x => omega x (Y x)) := by
    intro x
    exact ((contMDiffAt_totalSpace.mp (hY x)).2)
  have hZ' : ContMDiff I 𝓘(ℝ, L) ∞ (fun x => omega x (Z x)) := by
    intro x
    exact ((contMDiffAt_totalSpace.mp (hZ x)).2)
  have hh : ContMDiff I 𝓘(ℝ) ∞ (fun x => inner ℝ (omega x (Y x)) (omega x (Z x))) :=
    ((innerSL ℝ).contMDiff.comp hY').clm_apply hZ'
  intro x
  rw [contMDiffAt_section]
  exact hh x

/-- The metric for which the specified coframe is a fiberwise isometry. -/
def SmoothRiemannianMetric.ofCoframe
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] L)) ∞
      (fun x => (⟨x, (omega x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] L)
        (fun x => TangentSpace I x →L[ℝ] L)))) : SmoothRiemannianMetric I M where
  inner := coframeInner omega
  symm x v w := real_inner_comm (omega x w) (omega x v)
  pos x _ hv := real_inner_self_pos.mpr ((omega x).map_ne_zero_iff.mpr hv)
  isVonNBounded x := Geometry.posDef_isVonNBounded (E := E) (coframeInner omega x)
    (fun _ hv => real_inner_self_pos.mpr ((omega x).map_ne_zero_iff.mpr hv))
  contMDiff := contMDiff_coframeInner omega homega

omit [FiniteDimensional ℝ L] in
@[simp]
theorem SmoothRiemannianMetric.ofCoframe_inner
    (omega : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (homega : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] L)) ∞
      (fun x => (⟨x, (omega x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] L)
        (fun x => TangentSpace I x →L[ℝ] L))))
    (x : M) (v w : TangentSpace I x) :
    (SmoothRiemannianMetric.ofCoframe omega homega).inner x v w =
      inner ℝ (omega x v) (omega x w) := rfl

end DifferentialGeometry
