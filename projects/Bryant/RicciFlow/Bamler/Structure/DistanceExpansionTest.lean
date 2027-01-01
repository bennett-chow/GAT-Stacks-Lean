/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.RescaledDensityHeat
import RicciFlow.Bamler.Entropy.PointedPotentialEvolution

/-! # The exponential heat test for distance expansion

The exact test and residual in the proof of Bamler III
`Prop_dist_expansion_almost_ss`, at arbitrary times and scale.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The forward exponential test obtained from the backward kernel
potential and an arbitrary entropy anchor. The forward scale is `t-s`. -/
def selfsimilarHeatTest (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T s : ℝ) (p : M) (W t : ℝ) : M → ℝ :=
  perelmanDensity (Module.finrank ℝ E) (t - s)
    (fun x => (T - t) * (kernelPotential g K t T p x - W) / (t - s))

variable [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The exact heat residual of the distance-expansion test separates the
bracket error, fourth scalar soliton error, and scalar curvature. No
selfsimilarity, entropy, or error estimate is assumed in this identity. -/
theorem selfsimilarHeatTest_heat_eq
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s t T : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ht : t ∈ Ioo a T) (hTb : T ≤ b) (hst : s < t) (p x : M) (W : ℝ) :
    let f := kernelPotential S.base.metric K t T p
    let τ := T - t
    deriv (fun r => selfsimilarHeatTest S.base.metric K T s p W r x) t -
      sliceLaplacian S.base.metric t (selfsimilarHeatTest S.base.metric K T s p W t) x =
    ((perelmanDifferentialBracket (S.base.metric t) τ f x - W) / (t - s) +
      τ * (-τ * (normGradSqFun (S.base.metric t) f x + metricScalarAt (S.base.metric t) x) +
        f x - W) / (t - s) ^ 2 + τ ^ 2 * metricScalarAt (S.base.metric t) x / (t - s) ^ 2) *
      selfsimilarHeatTest S.base.metric K T s p W t x := by
  let g := S.base.metric t
  let f := kernelPotential S.base.metric K t T p
  let F := fun r y => (T - r) * (kernelPotential S.base.metric K r T p y - W)
  have hf := kernelPotential_contMDiff hK ht.1.le ht.2 hTb p
  have hshift : ContMDiff I 𝓘(ℝ) ∞ (fun y => f y - W) := hf.sub contMDiff_const
  have hFspace : ContMDiff I 𝓘(ℝ) ∞ (F t) := contMDiff_const.mul hshift
  have hFtime := ((hasDerivAt_id t).const_sub T).fun_mul
    ((kernelPotential_earlier_hasDerivAt S hS hflow hg hK ht hTb p x).sub_const W)
  have hl : laplacian (LeviCivita g) g (F t) x =
      (T - t) * laplacian (LeviCivita g) g f x := by
    have hh := laplacian_const_smul (LeviCivita g) g (T - t)
      (hshift.mdifferentiable (by simp)) (gradientFun_mdiffAt g hshift x)
    change laplacian (LeviCivita g) g (F t) x =
      (T - t) * laplacian (LeviCivita g) g (fun y => f y - W) x at hh
    rw [laplacian_sub_const (LeviCivita g) g W (hf.mdifferentiable (by simp)) x] at hh
    exact hh
  have hgrad : gradientFun g (F t) x = (T - t) • gradientFun g f x := by
    have hh := gradientFun_const_smul g (T - t) (x := x) (hshift.mdifferentiableAt (by simp))
    change gradientFun g (F t) x = (T - t) • gradientFun g (fun y => f y - W) x at hh
    rw [gradientFun_sub g (hf.mdifferentiableAt (by simp)) mdifferentiableAt_const,
      gradientFun_const, sub_zero] at hh
    exact hh
  have hh := rescaled_perelmanDensity_heat_eq (LeviCivita g) g (Module.finrank ℝ E)
    (σ := fun r => r - s) (F := F) (t := t) (x := x)
    (sub_pos.mpr hst) ((hasDerivAt_id t).sub_const s) hFtime
    (hFspace.contMDiffAt.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞))
  rw [hl, hgrad] at hh
  simp only [map_smul, smul_apply, smul_eq_mul, id_eq] at hh
  dsimp only
  convert hh using 1
  · rfl
  · apply congrArg (fun c : ℝ => c * selfsimilarHeatTest S.base.metric K T s p W t x)
    dsimp only [F, g, f, perelmanDifferentialBracket,
      normGradSqFun, sliceLaplacian]
    simp only [gradient_eq_gradFun]
    field_simp [(sub_pos.mpr ht.2).ne', (sub_pos.mpr hst).ne']
    ring

end RicciFlow.Bamler.Structure
