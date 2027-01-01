/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Exponential.Complete
import DifferentialGeometry.Geometry.Exponential.LocalDiffeomorphism
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Bundle.FiberBundleHausdorff
import DifferentialGeometry.Bundle.TangentSpace

/-!
# All-order normal coordinates for the actual complete exponential

The canonical local diffeomorphism and its inverse laws remain visible.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Manifold Set
open scoped Topology ContDiff
open DifferentialGeometry
namespace DifferentialGeometry.Geometry.Riemannian.Exponential
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- The actual fixed-point exponential has an all-order local inverse at zero. -/
theorem expMap_isLocalDiffeomorphAt_infty_zero
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (p : M) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
      (fun v : E => expMap g p (show TangentSpace I p from v)) (0 : E) := by
  have hf : ContMDiff 𝓘(ℝ, E) I ∞
      (fun v : E => expMap g p (show TangentSpace I p from v)) :=
    (expMap_contMDiff_of_complete g hg).comp (contMDiff_tangentFiber p)
  exact DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
    isOpen_univ (mem_univ 0) hf.contMDiffOn
    ((expMap_isLocalDiffeomorphAt_zero g p).isInvertible_mfderiv one_ne_zero)

/-- Coordinates from any finite basis preserve the genuine smooth local inverse. -/
theorem expMap_basis_isLocalDiffeomorphAt_zero
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (p : M)
    {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ E) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ι → ℝ) I ∞
      (fun u : ι → ℝ => expMap g p (show TangentSpace I p from ∑ i, u i • B i)) 0 := by
  classical
  let A : (ι → ℝ) ≃L[ℝ] E := B.equivFun.symm.toContinuousLinearEquiv
  have ha := A.toDiffeomorph.isLocalDiffeomorph (0 : ι → ℝ)
  have hf : IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞
      (fun v : E => expMap g p (show TangentSpace I p from v)) (A 0) := by
    simpa only [map_zero] using expMap_isLocalDiffeomorphAt_infty_zero g hg p
  have h := ha.comp I M hf
  change IsLocalDiffeomorphAt 𝓘(ℝ, ι → ℝ) I ∞
    (fun u : ι → ℝ => expMap g p (show TangentSpace I p from B.equivFun.symm u)) 0 at h
  simpa only [Module.Basis.equivFun_symm_apply] using! h

/-- A full orthonormal frame supplies actual smooth normal coordinates. -/
theorem expMap_orthonormal_isLocalDiffeomorphAt_zero
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (p : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ι → TangentSpace I p)
    (hcard : Fintype.card ι = Module.finrank ℝ E)
    (hP : ∀ i j, g.inner p (P i) (P j) = if i = j then 1 else 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ι → ℝ) I ∞
      (fun u : ι → ℝ => expMap g p (∑ i, u i • P i)) 0 := by
  classical
  have hlin : LinearIndependent ℝ P := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have hh := congrArg ((g.inner p) (P i)) hc
    simpa [map_sum, hP] using hh
  let B := basisOfLinearIndependentOfCardEqFinrank' P hlin hcard
  have hBP : ∀ i, B i = P i :=
    fun i => congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' P hlin hcard) i
  have h := expMap_basis_isLocalDiffeomorphAt_zero g hg p (show Module.Basis ι ℝ E from B)
  convert! h using 1
  funext u
  apply congrArg (expMap g p)
  change (∑ i, u i • P i) = (∑ i, u i • B i)
  simp only [hBP]

end DifferentialGeometry.Geometry.Riemannian.Exponential
