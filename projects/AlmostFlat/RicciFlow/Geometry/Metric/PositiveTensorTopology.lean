/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.SmoothMetricTensorEquiv
import DifferentialGeometry.Analysis.FiniteDimensional.BilinearPositivity

/-!
# The positive quadratic locus in the actual covariant two-tensor bundle

Positive diagonal evaluation is open in the existing tensor total-space topology.
The proof uses model bilinear positivity and invertible local tangent trivializations.
It does not impose symmetry, compactness, or a globally chosen tangent-space norm.
-/

noncomputable section
open Set Bundle Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Tensors with positive evaluation on every nonzero diagonal in their actual tangent fiber. -/
def positiveTotalSpace : Set (TotalSpace (Tensor0SModel 2 ℝ E)
    (fun x : M => Tensor0SSpace 2 I x)) :=
  {p | ∀ v : TangentSpace I p.proj, v ≠ 0 → 0 < p.snd ![v, v]}

private def positiveModel : Set (Tensor0SModel 2 ℝ E) :=
  {A | ∀ v : E, v ≠ 0 → 0 < A ![v, v]}

private theorem isOpen_positiveModel : IsOpen (positiveModel (E := E)) := by
  have h := (DifferentialGeometry.Analysis.isOpen_pos_diagonal (E := E)).preimage
    (bilinearCurry (E := E)).continuous
  simpa [positiveModel] using h


private theorem mem_positiveTotalSpace_iff (x₀ : M)
    (p : TotalSpace (Tensor0SModel 2 ℝ E) (fun x : M => Tensor0SSpace 2 I x))
    (hp : p.proj ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) :
    letI := tensor0SBundleTopology (I := I) (M := M) 2
    p ∈ positiveTotalSpace ↔
      ((trivializationAt (Tensor0SModel 2 ℝ E)
        (fun x => Tensor0SSpace 2 I x) x₀) p).2 ∈ positiveModel := by
  let := tensor0SBundleTopology (I := I) (M := M) 2
  let e := trivializationAt E (TangentSpace I) x₀
  have heq (v : E) :
      ((trivializationAt (Tensor0SModel 2 ℝ E)
        (fun x => Tensor0SSpace 2 I x) x₀) p).2 ![v, v] =
        p.snd ![e.symmL ℝ p.proj v, e.symmL ℝ p.proj v] := by
    rw [Tensor0SSpace.trivializationAt_apply]
    congr 1
    ext i
    fin_cases i <;> rfl
  constructor
  · intro h v hv
    rw [heq]
    apply h
    intro hz
    have hh := congrArg (e.continuousLinearMapAt ℝ p.proj) hz
    rw [e.continuousLinearMapAt_symmL hp, map_zero] at hh
    exact hv hh
  · intro h v hv
    have hne : e.continuousLinearMapAt ℝ p.proj v ≠ 0 := by
      intro hz
      have hh := congrArg (e.symmL ℝ p.proj) hz
      rw [e.symmL_continuousLinearMapAt hp, map_zero] at hh
      exact hv hh
    have hh := h _ hne
    rw [heq, e.symmL_continuousLinearMapAt hp] at hh
    exact hh

/-- Positive definiteness is open in the actual covariant two-tensor total space. -/
theorem isOpen_positiveTotalSpace :
    letI := tensor0SBundleTopology (I := I) (M := M) 2
    IsOpen (positiveTotalSpace (I := I) (M := M)) := by
  let := tensor0SBundleTopology (I := I) (M := M) 2
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  let e := trivializationAt (Tensor0SModel 2 ℝ E) (fun x : M => Tensor0SSpace 2 I x) p.proj
  have hpbase : p.proj ∈ (trivializationAt E (TangentSpace I) p.proj).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) p.proj
  have hpsource : p ∈ e.source := e.mem_source.mpr
    (mem_baseSet_trivializationAt (Tensor0SModel 2 ℝ E) _ p.proj)
  have hc : ContinuousAt (fun q => (e q).2) p :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds hpsource)).snd
  have hmodel : (e p).2 ∈ positiveModel :=
    (mem_positiveTotalSpace_iff p.proj p hpbase).mp hp
  have hnb := hc (isOpen_positiveModel.mem_nhds hmodel)
  have hbase := (FiberBundle.continuous_proj (Tensor0SModel 2 ℝ E)
    (fun x : M => Tensor0SSpace 2 I x)).continuousAt
    ((trivializationAt E (TangentSpace I) p.proj).open_baseSet.mem_nhds hpbase)
  filter_upwards [hnb, hbase] with q hq hqbase
  exact (mem_positiveTotalSpace_iff p.proj q hqbase).mpr hq
end DifferentialGeometry.Tensor0SBundle
