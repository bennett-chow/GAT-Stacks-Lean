/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.FiberwiseLocalDiffeomorph
import DifferentialGeometry.Geometry.Exponential.Trivialization
import DifferentialGeometry.Geometry.Exponential.DiagonalExponential.InverseBranch

/-! # Joint local inverses of the exponential map away from conjugacy -/
set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [PseudoEMetricSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- A fixed-base inverse branch implies a joint inverse branch for the actual
map sending a tangent vector to its two endpoints. -/
theorem diagExp_isLocalDiffeomorphAt_of_branch
    (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm g) (u : TangentBundle I M)
    (B : ExponentialInverseBranch g hg u.proj)
    (hu : tangentSpaceModelContinuousLinearEquiv (I := I) u.proj u.snd ∈ B.hom.source) :
    IsLocalDiffeomorphAt I.tangent (I.prod I) ∞ (diagExp g hg) u := by
  let e := trivializationAt E (TangentSpace I) u.proj
  have hp : u.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' u.proj
  have hue : u ∈ e.source := e.mem_source.mpr hp
  let Φ : PartialDiffeomorph I.tangent (I.prod 𝓘(ℝ, E))
      (TangentBundle I M) (M × E) ∞ :=
    { toPartialEquiv := e.toOpenPartialHomeomorph.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := e.contMDiffOn
      contMDiffOn_invFun := e.contMDiffOn_symm }
  let f : M × E → M := fun z => expMapIntrinsic g hg z.1 (e.symmL ℝ z.1 z.2)
  have hf : ContMDiffOn (I.prod 𝓘(ℝ, E)) I ∞ f e.target :=
    contMDiffOn_expMapIntrinsic_trivialization g hg e
  let l : E ≃ₗ[ℝ] E := (e.continuousLinearEquivAt ℝ u.proj hp).symm.toLinearEquiv
  let L : E ≃L[ℝ] E := l.toContinuousLinearEquiv
  have hL (z : E) : (L z : TangentSpace I u.proj) = e.symmL ℝ u.proj z :=
    congrFun (e.symm_continuousLinearEquivAt_eq (R := ℝ) hp) z
  have hLu : L (e u).2 = (u.snd : E) := by
    change (e.continuousLinearEquivAt ℝ u.proj hp).symm (e u).2 = u.snd
    rw [← e.continuousLinearEquivAt_apply' (R := ℝ) u hue]
    exact (e.continuousLinearEquivAt ℝ u.proj hp).symm_apply_apply u.snd
  let expf : E → M := fun v => expMapIntrinsic g hg u.proj
    ((tangentSpaceModelContinuousLinearEquiv (I := I) u.proj).symm v)
  have hB : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ expf (L (e u).2) := by
    refine ⟨B.hom, ?_, B.hom_eq⟩
    simpa only [hLu, tangentSpaceModelContinuousLinearEquiv_apply] using hu
  have hcomp := IsLocalDiffeomorphAt.comp (K := I) (P := M)
    (L.toDiffeomorph.isLocalDiffeomorph (e u).2) hB
  have hfeq : (fun z => f ((e u).1, z)) = expf ∘ L := by
    funext z
    dsimp only [f, Function.comp_def, expf]
    rw [e.coe_fst hue, tangentSpaceModelContinuousLinearEquiv_symm_apply]
    exact congrArg (expMapIntrinsic g hg u.proj) (hL z).symm
  have hlocal : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
      (fun z => f ((e u).1, z)) (e u).2 := by
    rw [hfeq]
    exact hcomp
  obtain ⟨Ψ, hzΨ, hΨ⟩ := RicciFlow.Analysis.Manifold.isLocalDiffeomorphAt_prodMk_fst
    e.open_target hf (e.map_source hue) (hlocal.isInvertible_mfderiv (by simp))
  refine ⟨Φ.trans Ψ, ⟨hue, hzΨ⟩, ?_⟩
  intro v hv
  have hvs : v ∈ e.source := hv.1
  have hbase : v.proj ∈ e.baseSet := e.mem_source.mp hvs
  have hvec : e.symmL ℝ v.proj (e v).2 = v.snd := by
    rw [e.symmL_apply hbase]
    exact e.symm_apply_apply_mk hbase v.snd
  calc
    diagExp g hg v = ((e v).1, f (e v)) := by
      dsimp only [diagExp, f]
      rw [e.coe_fst hvs, hvec]
    _ = Ψ (e v) := hΨ hv.2
    _ = (Φ.trans Ψ) v := rfl

end RicciFlow.Geometry.Exponential
