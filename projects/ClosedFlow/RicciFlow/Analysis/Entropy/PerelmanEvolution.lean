/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanV
import RicciFlow.Geometry.Flow.RicciFlow.BackwardHeat

/-! # The actual local Perelman identity and its adjoint sign

The local identity applies to any positive smooth conjugate heat solution.
It requires no completeness, kernel mass, terminal pole law or sign of v.
-/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Entropy
open RicciFlow.Analysis.Parabolic RicciFlow.Geometry.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] [T2Space M] in
/-- The canonical Gaussian normalization contributes exactly `-n/(2 tau)`
to the potential equation. This step needs the conjugate equation but not the
metric's Ricci evolution equation. -/
theorem perelmanPotential_backward_evolution {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (T : ℝ) (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    {τ : ℝ} (hτ : τ ∈ Dr.regular) (hτpos : 0 < τ) (hpos : ∀ x, 0 < u τ x) (x : M) :
    let g := S.base.metric (T - τ)
    let f := perelmanPotential (Module.finrank ℝ E) τ (u τ)
    HasDerivAt (fun r => perelmanPotential (Module.finrank ℝ E) r (u r) x)
      (laplacian (LeviCivita g) g f x - g.inner x (gradientFun g f x) (gradientFun g f x) +
        metricScalarAt g x - (Module.finrank ℝ E : ℝ) / (2 * τ)) τ := by
  simpa only [laplacianAt, reverseFamily, flowG, SolutionFamily.connection,
    SolutionOn.scalar, SolutionFamily.scalar, LeviCivita_eq_leviCivitaConnectionOfMetric,
    sub_neg_eq_add] using
    potential_pde Dr (reverseFamily (flowG S) T) (fun r y => -S.scalar (T - r) y) u
      (Module.finrank ℝ E) hu hτ hτpos hpos x

/-- Exact local evolution of the actual canonical slice density, including the
actual squared Ricci-Hessian soliton defect and the density factor. -/
theorem slicePerelmanV_backward_evolution {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {τ : ℝ} (hτ : τ ∈ Dr.regular) (hτpos : 0 < τ) (hTτ : T - τ ∈ D.regular) (x : M) :
    let g := S.base.metric (T - τ)
    let f := perelmanPotential (Module.finrank ℝ E) τ (u τ)
    let hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f :=
      potential_slice Dr (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u
        (Module.finrank ℝ E) hu hτ hτpos (hpos τ ⟨hτ, hτpos⟩)
    let v := fun r => slicePerelmanV (S.base.metric (T - r)) (u r) r
    HasDerivAt (fun r => v r x)
      (laplacian (LeviCivita g) g (v τ) x - metricScalarAt g x * v τ x -
        2 * τ * normSq0S g x 2
          (metricRicciAt g x + hessianSec (metricCov g) (metricCov_smooth g) f hf x -
            (1 / (2 * τ)) • metricTensor0S g x) * u τ x) τ := by
  exact perelman_v_evolution S hS T u hu hpos hτ hτpos hTτ x

/-- The exact evolution identity implies the backward adjoint inequality.
This does not assert the Harnack sign of v itself. -/
theorem slicePerelmanV_backward_adjoint_nonpos {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {τ : ℝ} (hτ : τ ∈ Dr.regular) (hτpos : 0 < τ) (hTτ : T - τ ∈ D.regular) (x : M) :
    let g := S.base.metric (T - τ)
    let v := fun r => slicePerelmanV (S.base.metric (T - r)) (u r) r
    deriv (fun r => v r x) τ - laplacian (LeviCivita g) g (v τ) x +
      metricScalarAt g x * v τ x ≤ 0 := by
  have he := (slicePerelmanV_backward_evolution S hS T u hu hpos hτ hτpos hTτ x).deriv
  dsimp only at he ⊢
  rw [he]
  have hn := normSq0S_nonneg (S.base.metric (T - τ)) x 2
    (metricRicciAt (S.base.metric (T - τ)) x +
      hessianSec (metricCov (S.base.metric (T - τ)))
        (metricCov_smooth (S.base.metric (T - τ)))
        (perelmanPotential (Module.finrank ℝ E) τ (u τ))
        (potential_slice Dr (reverseFamily (flowG S) T) (fun r y => -S.scalar (T - r) y) u
          (Module.finrank ℝ E) hu hτ hτpos (hpos τ ⟨hτ, hτpos⟩)) x -
      (1 / (2 * τ)) • metricTensor0S (S.base.metric (T - τ)) x)
  have hp := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
    hτpos.le) hn) (hpos τ ⟨hτ, hτpos⟩ x).le
  linarith only [hp]

/-- Time reversal turns the backward identity into the actual forward-volume
adjoint inequality for the same canonical density. -/
theorem heatAdjoint_slicePerelmanV_of_backward_nonpos {D Dr : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    (u : ℝ → M → ℝ)
    (hu : DifferentialGeometry.Analysis.Parabolic.IsHeatPotOn Dr
      (reverseFamily (flowG S) T) (fun r x => -S.scalar (T - r) x) u)
    (hpos : ∀ r ∈ Dr.regular ∩ Ioi (0 : ℝ), ∀ x, 0 < u r x)
    {t : ℝ} (ht : t ∈ D.regular) (hτ : T - t ∈ Dr.regular) (htT : t < T) (x : M) :
    heatAdjoint S.base.metric
      (fun r => slicePerelmanV (S.base.metric r) (u (T - r)) (T - r)) t x ≤ 0 := by
  let v := fun r => slicePerelmanV (S.base.metric (T - r)) (u r) r
  have hv : (fun r => slicePerelmanV (S.base.metric r) (u (T - r)) (T - r)) =
      fun r => v (T - r) := by
    funext r
    simp only [v, sub_sub_cancel]
  rw [hv, heatAdjoint_reverse_eq S hS T v ht x]
  simpa only [v, sub_sub_cancel] using
    slicePerelmanV_backward_adjoint_nonpos S hS T u hu hpos hτ (sub_pos.mpr htT)
      (by simpa only [sub_sub_cancel] using ht) x

/-- For a positive jointly smooth actual conjugate solution in forward time,
the canonical Perelman density satisfies the actual evolving-volume adjoint
inequality. The backward heat interface is constructed, not a caller input. -/
theorem heatAdjoint_slicePerelmanV_nonpos {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) {a T : ℝ}
    (hreg : Ioo a T ⊆ D.regular) {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a T ×ˢ univ))
    (hpos : ∀ t ∈ Ioo a T, ∀ x, 0 < u t x)
    (heq : ∀ t ∈ Ioo a T, ∀ x, heatAdjoint S.base.metric u t x = 0)
    {t : ℝ} (ht : t ∈ Ioo a T) (x : M) :
    heatAdjoint S.base.metric
      (fun r => slicePerelmanV (S.base.metric r) (u r) (T - r)) t x ≤ 0 := by
  have hτ : T - t ∈ Ioo 0 (T - a) := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hback := isHeatPotOn_reverse_of_heatAdjoint_eq_zero S hS hτ hreg hu heq
  have hp : ∀ r ∈ (RealTimeInterval.openInterval 0 (T - a) (T - t) hτ).regular ∩
      Ioi (0 : ℝ), ∀ y, 0 < u (T - r) y := by
    intro r hr y
    have hr' : r ∈ Ioo 0 (T - a) := hr.1
    exact hpos (T - r) ⟨by linarith [hr'.2], by linarith [hr'.1]⟩ y
  simpa only [sub_sub_cancel] using
    heatAdjoint_slicePerelmanV_of_backward_nonpos S hS T (fun r => u (T - r))
      hback hp (hreg ht) hτ ht.2 x

end RicciFlow.Analysis.Entropy
