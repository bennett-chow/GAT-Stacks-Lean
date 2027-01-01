/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Smooth tangent-field lifts through a local diffeomorphism

The lift uses the actual inverse differential. Local inverse maps and their
smooth tangent maps prove regularity; no smoothness of the inverse family is
assumed separately.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace IsLocalDiffeomorph
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N}

/-- A smooth tangent field along a local diffeomorphism lifts to a smooth
vector field by its actual inverse differential. -/
theorem contMDiff_inverse_mfderiv_field (hf : IsLocalDiffeomorph I J ∞ f)
    (W : ∀ x : M, TangentSpace J (f x))
    (hW : ContMDiff I J.tangent ∞ (fun x => (⟨f x, W x⟩ : TangentBundle J N))) :
    ContMDiff I I.tangent ∞ (fun x =>
      (⟨x, (hf.mfderivToContinuousLinearEquiv (by simp) x).symm (W x)⟩ : TangentBundle I M)) := by
  intro x
  let b := (hf x).localInverse
  have hb := (hf x).contMDiffOn_localInverse
  have ht := hb.contMDiffOn_tangentMapWithin (m := ∞) (by simp)
    b.open_source.uniqueMDiffOn
  have htx : ContMDiffAt J.tangent I.tangent ∞
      (tangentMapWithin J I b b.source) (⟨f x, W x⟩ : TangentBundle J N) :=
    (ht _ (hf x).localInverse_mem_source).contMDiffAt
      ((b.open_source.preimage (FiberBundle.continuous_proj F (TangentSpace J))).mem_nhds
        (hf x).localInverse_mem_source)
  have hc := htx.comp x hW.contMDiffAt
  apply hc.congr_of_eventuallyEq
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ b.target ∧ f y ∈ b.source := by
    filter_upwards [b.open_target.mem_nhds (hf x).localInverse_mem_target,
      (hf x).contMDiffAt.continuousAt
        (b.open_source.mem_nhds (hf x).localInverse_mem_source)] with y hy hfy
    exact ⟨hy, hfy⟩
  filter_upwards [hnear] with y hy
  have hbase : b (f y) = y := (hf x).localInverse_left_inv hy.1
  have hbf : b ∘ f =ᶠ[𝓝 y] id :=
    eventuallyEq_of_mem (b.open_target.mem_nhds hy.1) (hf x).localInverse_eqOn_left
  have hbd := (b.contMDiffOn_toFun.contMDiffAt
    (b.open_source.mem_nhds hy.2)).mdifferentiableAt (by simp)
  have hd : (mfderiv J I b (f y)).comp (mfderiv I J f y) = ContinuousLinearMap.id ℝ E := by
    rw [← mfderiv_comp y hbd ((hf y).mdifferentiableAt (by simp)), hbf.mfderiv_eq, mfderiv_id]
    rfl
  have hv := congrArg (fun L : E →L[ℝ] E =>
    L ((hf.mfderivToContinuousLinearEquiv (by simp) y).symm (W y))) hd
  have hvec : (mfderiv J I b (f y) (W y) : E) =
      (hf.mfderivToContinuousLinearEquiv (by simp) y).symm (W y) := by
    change mfderiv J I b (f y)
      ((hf.mfderivToContinuousLinearEquiv (by simp) y)
        ((hf.mfderivToContinuousLinearEquiv (by simp) y).symm (W y))) =
        (hf.mfderivToContinuousLinearEquiv (by simp) y).symm (W y) at hv
    rw [ContinuousLinearEquiv.apply_symm_apply] at hv
    exact hv
  change (⟨y, (hf.mfderivToContinuousLinearEquiv (by simp) y).symm (W y)⟩ :
    TangentBundle I M) =
    ⟨b (f y), mfderivWithin J I b b.source (f y) (W y)⟩
  rw [mfderivWithin_of_isOpen b.open_source hy.2]
  apply TotalSpace.ext
  · exact hbase.symm
  · exact heq_of_eq hvec.symm

end IsLocalDiffeomorph
