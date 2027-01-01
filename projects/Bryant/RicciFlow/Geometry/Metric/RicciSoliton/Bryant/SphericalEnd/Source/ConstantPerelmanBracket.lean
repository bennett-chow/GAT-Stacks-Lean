/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.PerelmanEvolution
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import RicciFlow.Geometry.Flow.RicciFlow.Entropy.DifferentialBracket
import DifferentialGeometry.Geometry.Metric.RicciSoliton.PerelmanBracket

/-! # The exact constant scalar Perelman identity forces the tensor shrinker equation

Perelman's local evolution of his differential Harnack density is the
conjugate heat operator minus twice the weighted squared soliton tensor.
A constant multiple of the given heat density solves the same homogeneous
equation. Subtracting the two pointwise identities gives the tensor equation.
-/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Entropy
open scoped Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Perelman's positive conjugate heat density with constant differential bracket
gives a genuine gradient shrinking soliton on each positive regular slice. -/
theorem gradientRicciSoliton_of_constant_differentialBracket {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ) (hu : IsHeatPotOn Dr (reverseFamily (flowG S) T)
      (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x) {W : ℝ}
    (hW : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x,
      perelmanDifferentialBracket (S.base.metric (T - r)) r
        (perelmanPotential (Module.finrank ℝ E) r (u r)) x = W)
    {τ : ℝ} (ht : τ ∈ Dr.regular) (hτ : 0 < τ) (hs : T - τ ∈ D.regular) :
    let f := perelmanPotential (Module.finrank ℝ E) τ (u τ)
    let hf := contMDiff_perelmanPotential (hu.sliceSmooth τ (Dr.regular_subset ht))
      (hpos τ ⟨ht,hτ⟩) hτ (Module.finrank ℝ E)
    gradientRicciSoliton (S.base.metric (T - τ)) ⟨f,hf⟩ (1 / τ) := by
  let g := S.base.metric (T - τ)
  let f := perelmanPotential (Module.finrank ℝ E) τ (u τ)
  have huτ := hu.sliceSmooth τ (Dr.regular_subset ht)
  have hf : ContMDiff I 𝓘(ℝ) ∞ f := contMDiff_perelmanPotential huτ
    (hpos τ ⟨ht,hτ⟩) hτ _
  let V := fun r => slicePerelmanV (S.base.metric (T - r)) (u r) r
  have hv (r : ℝ) (hr : r ∈ Dr.regular ∩ Ioi (0 : ℝ)) (y : M) : V r y = W * u r y := by
    change perelmanDifferentialBracket (S.base.metric (T - r)) r _ y * u r y = _
    rw [hW r hr y]
  apply (gradientRicciSoliton_iff_normSq0S_eq_zero g ⟨f,hf⟩ (1 / τ)).2
  intro x
  let A := normSq0S g x 2 (metricRicciAt g x +
    hessianSec (metricCov g) (metricCov_smooth g) f hf x - (1 / (2*τ)) • metricTensor0S g x)
  change normSq0S g x 2 (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
    ((1 / τ)/2) • metricTensor0S g x) = 0
  rw [div_div,mul_comm τ 2]
  change A = 0
  have he := (slicePerelmanV_backward_evolution S hS T u hu hpos ht hτ hs x).deriv
  change deriv (fun r => V r x) τ = laplacian (LeviCivita g) g (V τ) x -
    metricScalarAt g x * V τ x - 2 * τ * A * u τ x at he
  have hfield : V τ = W • u τ := funext fun y => hv τ ⟨ht,hτ⟩ y
  have hnear : (fun r => V r x) =ᶠ[𝓝 τ] fun r => W * u r x := by
    filter_upwards [Dr.regular_isOpen.mem_nhds ht,eventually_gt_nhds hτ] with r hr hp
    exact hv r ⟨hr,hp⟩ x
  have hd := ((hu.equation τ ht x).const_mul W).deriv
  change deriv (fun r => W * u r x) τ =
    W * (laplacian (LeviCivita g) g (u τ) x + (-metricScalarAt g x) * u τ x) at hd
  rw [hnear.deriv_eq,hd,hfield,laplacian_const_smul _ _ W (huτ.mdifferentiable (by simp))
    (gradientFun_mdiffAt g huτ x)] at he
  change _ = W * _ - metricScalarAt g x * (W * u τ x) - 2 * τ * A * u τ x at he
  have hc : 2 * τ * u τ x ≠ 0 := (mul_pos (mul_pos (by norm_num) hτ) (hpos τ ⟨ht,hτ⟩ x)).ne'
  exact (mul_eq_zero.mp (show (2 * τ * u τ x) * A = 0 by linarith only [he])).resolve_left hc

end BryantBlueprint.SphericalEnd
