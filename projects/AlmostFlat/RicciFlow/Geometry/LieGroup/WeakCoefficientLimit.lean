/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.WeakCoefficientTransport
import RicciFlow.Algebra.Lie.ContinuousAdjoint
import RicciFlow.Analysis.Distribution.WeakBilinearLimit
import RicciFlow.Analysis.Distribution.ClassicalDirectionalEquation
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-! # Actual weak Maurer–Cartan equations from approximate C1 coframes

The ordinary derivatives of the approximating forms obey the displayed
structure equation, whose tensors converge to the specified actual Lie bracket.
Locally uniform convergence and a vanishing residual produce the canonical weak
equation used by the existing local and global development theorems. No
classical derivative of the limiting form is asserted.
-/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Topology ContDiff
namespace LieAlgebra
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [cL : InnerProductSpace.Core ℝ L]
private local instance : NormedAddCommGroup L := cL.toNormedAddCommGroup
private local instance : InnerProductSpace ℝ L :=
  InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ L)
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  {μ : Measure P} [IsAddHaarMeasure μ]

/-- C1 approximations with actual convergent structure tensors and vanishing
residual give the weak MC equation in the specified Lie algebra and norm.
Nondegeneracy, completeness and nilpotence are separate geometric inputs. -/
theorem hasWeakMaurerCartanEquationOn_of_locally_uniform_approximation
    {U : Set P} (hU : IsOpen U)
    {omega : ℕ → P → P →L[ℝ] L} {omegaLim : P → P →L[ℝ] L}
    {B : ℕ → P → L →L[ℝ] L →L[ℝ] L} {r : ℕ → P → P → P → L}
    (homega : ∀ n, ContDiffOn ℝ 1 (omega n) U)
    (hB : ∀ n, ContinuousOn (B n) U)
    (hr : ∀ n u v, ContinuousOn (fun x => r n x u v) U)
    (homegaLim : TendstoLocallyUniformlyOn omega omegaLim atTop U)
    (hBLim : TendstoLocallyUniformlyOn B (fun _ => continuousAdjoint) atTop U)
    (hrLim : ∀ u v, TendstoLocallyUniformlyOn (fun n x => r n x u v)
      (fun _ => 0) atTop U)
    (hstructure : ∀ n, ∀ x ∈ U, ∀ u v,
      fderiv ℝ (omega n) x u v - fderiv ℝ (omega n) x v u =
        -(B n x (omega n x u) (omega n x v) + r n x u v)) :
    HasWeakMaurerCartanEquationOn omegaLim U μ := by
  apply weak_bilinear_equation_of_locally_uniform_limit
    (fun n => (homega n).continuousOn) hB hr homegaLim hBLim hrLim
  intro n u v φ hφ hc hs
  have he := weak_directional_difference_of_contDiffOn hU
    (f := fun x => omega n x v) (g := fun x => omega n x u)
    ((homega n).clm_apply contDiffOn_const) ((homega n).clm_apply contDiffOn_const)
    u v (h := fun x => -(B n x (omega n x u) (omega n x v) + r n x u v))
    (fun x hx => by
      have hd := (homega n).differentiableOn_one.differentiableAt (hU.mem_nhds hx)
      rw [fderiv_clm_apply hd (differentiableAt_const v),
        fderiv_clm_apply hd (differentiableAt_const u)]
      simpa using hstructure n x hx u v) φ hφ hc hs (μ := μ)
  simpa only [smul_neg, integral_neg, neg_neg] using he

end LieAlgebra
