/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.PointedPotentialEvolution

/-! # The heat operator of backward time times the actual kernel potential -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The heat operator of `τf` equals `-w-n/2`. Thus the third scalar
almost-soliton error in Bamler III is exactly the bracket error. -/
theorem scaled_kernelPotential_heat_eq_bracket
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (p x : M) :
    let f := kernelPotential S.base.metric K t T p
    deriv (fun s => (T - s) * kernelPotential S.base.metric K s T p x) t -
      sliceLaplacian S.base.metric t (fun y => (T - t) * f y) x =
        -perelmanDifferentialBracket (S.base.metric t) (T - t) f x -
          (Module.finrank ℝ E : ℝ) / 2 := by
  let f := kernelPotential S.base.metric K t T p
  let g := S.base.metric t
  have hf := kernelPotential_contMDiff hK ht.1.le ht.2 hTb p
  have hd := ((hasDerivAt_id t).const_sub T).fun_mul
    (kernelPotential_earlier_hasDerivAt S hS hflow hg hK ht hTb p x)
  have hl : laplacian (LeviCivita g) g (fun y => (T - t) * f y) x =
      (T - t) * laplacian (LeviCivita g) g f x :=
    laplacian_const_smul (LeviCivita g) g (T - t) (hf.mdifferentiable (by simp))
      ((gradFun_contMDiff_total g hf).mdifferentiableAt (by simp))
  dsimp only at hd ⊢
  simp only [id_eq] at hd
  rw [hd.deriv]
  change (-1 * f x + (T - t) *
    (-laplacian (LeviCivita g) g f x + normGradSqFun g f x - metricScalarAt g x +
      (Module.finrank ℝ E : ℝ) / (2 * (T - t)))) -
    laplacian (LeviCivita g) g (fun y => (T - t) * f y) x = _
  rw [hl]
  unfold perelmanDifferentialBracket
  field_simp [(sub_pos.mpr ht.2).ne']
  ring

end RicciFlow.Bamler.Entropy
