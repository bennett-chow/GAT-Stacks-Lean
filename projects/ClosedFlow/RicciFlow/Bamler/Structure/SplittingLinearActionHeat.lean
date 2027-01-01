/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.SplittingGramBandContinuity
import RicciFlow.Analysis.Parabolic.WithinHeatResidualFiniteCombinations

/-!
# Constant matrix actions on closed-domain heat coordinates

Bamler III, arXiv:2009.03243v2, §17.3, `Prop_Transformation_Theorem`:
the transformed coordinates are the fixed matrix action on the original smooth
heat coordinates. The full original heat domain is a separate hypothesis there;
it is not inferred from the shorter strong-splitting band. This algebraic adapter
preserves the supplied domain and actual within-derivative witnesses.

The sign is the forward heat convention `∂t = div grad`; compare
Chow–Kotschwar–Munteanu, MSM293, `tex/Chapter-06.tex`, `eq: K Box is zero`.
-/

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A fixed real matrix preserves joint smoothness and the actual heat witnesses
on the given time set, including every admitted endpoint. -/
theorem splittingLinearAction_smooth_heatWithin
    (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ) (k : ℕ)
    (y : Fin k → ℝ → M → ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (y i)) (J ×ˢ univ))
    (hheat : ∀ i t, t ∈ J → ∀ x,
      HasDerivWithinAt (fun s => y i s x)
        (sliceLaplacian g t (y i t) x) J t) :
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (splittingLinearAction A y i)) (J ×ˢ univ)) ∧
    (∀ i t, t ∈ J → ∀ x,
      HasDerivWithinAt (fun s => splittingLinearAction A y i s x)
        (sliceLaplacian g t (splittingLinearAction A y i t) x) J t) := by
  classical
  constructor
  · intro i
    change ContMDiffOn _ _ ∞ (fun q : ℝ × M => ∑ j, A i j * y j q.1 q.2) _
    exact contMDiffOn_finsetSum (fun j _ =>
      (contMDiffOn_const (c := A i j)).mul (hy j))
  · intro i t ht x
    have hs (j : Fin k) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (y j t) :=
      (hy j).comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
        (fun z => ⟨ht, mem_univ z⟩)
    have hc (j : Fin k) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => A i j * y j t z) :=
      contMDiff_const.mul (hs j)
    have hl := laplacian_finset_sum_at (LeviCivita (g t)) (g t) Finset.univ
      (fun j _ => Filter.Eventually.of_forall (fun z => (hc j).mdifferentiableAt (by simp)))
      (fun j _ => gradientFun_mdiffAt (g t) (hc j) x)
    have hli (j : Fin k) :
        laplacian (LeviCivita (g t)) (g t) (fun z => A i j * y j t z) x =
          A i j * sliceLaplacian g t (y j t) x := by
      exact laplacian_smul_at (LeviCivita (g t)) (g t) (A i j)
        (Filter.Eventually.of_forall (fun z => (hs j).mdifferentiableAt (by simp)))
        (gradientFun_mdiffAt (g t) (hs j) x)
    have hlap : sliceLaplacian g t (splittingLinearAction A y i t) x =
        ∑ j, A i j * sliceLaplacian g t (y j t) x := by
      change laplacian (LeviCivita (g t)) (g t) (fun z => ∑ j, A i j * y j t z) x = _
      rw [hl]
      exact Finset.sum_congr rfl (fun j _ => hli j)
    rw [hlap]
    exact HasDerivWithinAt.fun_sum (u := Finset.univ)
      (fun j _ => (hheat j t ht x).const_mul (A i j))

end RicciFlow.Bamler.Structure
