/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialDifference
import RicciFlow.Bamler.Entropy.PointedScaledPotential
import RicciFlow.Analysis.Parabolic.HeatResidualDifference

/-! # The actual two-pole test residual and centered soliton errors -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The heat residual of the actual potential difference equals the
difference of the centered scalar-soliton errors, with the original Nash
anchors. This is the residual identity in `Cl_bounds_zi`. -/
theorem kernelPotentialDifference_heat_eq_centered_brackets
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b t T U : ℝ}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (ht : t ∈ Ioo a (min T U))
    (hTb : T ≤ b) (hUb : U ≤ b) (r : ℝ) (p q x : M) :
    let g := S.family.metric
    let u := kernelPotentialDifference g K T U r p q
    deriv (fun s => u s x) t - laplacian (LeviCivita (g t)) (g t) (u t) x =
      -(perelmanDifferentialBracket (g t) (U - t) (kernelPotential g K t U q) x -
        pointedNashEntropy g K (U - r ^ 2) U q) +
      (perelmanDifferentialBracket (g t) (T - t) (kernelPotential g K t T p) x -
        pointedNashEntropy g K (T - r ^ 2) T p) := by
  dsimp only
  let g := S.family.metric
  let F := fun s x => (U - s) * kernelPotential g K s U q x
  let G := fun s x => (T - s) * kernelPotential g K s T p x
  have htT : t < T := ht.2.trans_le (min_le_left T U)
  have htU : t < U := ht.2.trans_le (min_le_right T U)
  have hflowT : Ioo a T ⊆ J.regular :=
    fun s hs => hflow ⟨hs.1, hs.2.trans_le hTb⟩
  have hflowU : Ioo a U ⊆ J.regular :=
    fun s hs => hflow ⟨hs.1, hs.2.trans_le hUb⟩
  have hF : ContMDiff I 𝓘(ℝ) ∞ (F t) :=
    contMDiff_const.mul (kernelPotential_contMDiff hK ht.1.le htU hUb q)
  have hG : ContMDiff I 𝓘(ℝ) ∞ (G t) :=
    contMDiff_const.mul (kernelPotential_contMDiff hK ht.1.le htT hTb p)
  have hdF : DifferentiableAt ℝ (fun s => F s x) t :=
    (((hasDerivAt_id t).const_sub U).fun_mul
      (kernelPotential_earlier_hasDerivAt S hS hflowU hg hK ⟨ht.1, htU⟩ hUb q x)).differentiableAt
  have hdG : DifferentiableAt ℝ (fun s => G s x) t :=
    (((hasDerivAt_id t).const_sub T).fun_mul
      (kernelPotential_earlier_hasDerivAt S hS hflowT hg hK ⟨ht.1, htT⟩ hTb p x)).differentiableAt
  have hFbox : deriv (fun s => F s x) t - laplacian (LeviCivita (g t)) (g t) (F t) x =
      -perelmanDifferentialBracket (g t) (U - t) (kernelPotential g K t U q) x -
        (Module.finrank ℝ E : ℝ) / 2 :=
    scaled_kernelPotential_heat_eq_bracket S hS hflowU hg hK ⟨ht.1, htU⟩ hUb q x
  have hGbox : deriv (fun s => G s x) t - laplacian (LeviCivita (g t)) (g t) (G t) x =
      -perelmanDifferentialBracket (g t) (T - t) (kernelPotential g K t T p) x -
        (Module.finrank ℝ E : ℝ) / 2 :=
    scaled_kernelPotential_heat_eq_bracket S hS hflowT hg hK ⟨ht.1, htT⟩ hTb p x
  have he := heat_residual_sub_linear_time (g t) F G hF hG hdF hdG T
    (pointedNashEntropy g K (U - r ^ 2) U q - pointedNashEntropy g K (T - r ^ 2) T p)
  rw [hFbox, hGbox] at he
  calc
    _ = (-perelmanDifferentialBracket (g t) (U - t) (kernelPotential g K t U q) x -
        (Module.finrank ℝ E : ℝ) / 2) -
      (-perelmanDifferentialBracket (g t) (T - t) (kernelPotential g K t T p) x -
        (Module.finrank ℝ E : ℝ) / 2) +
      (pointedNashEntropy g K (U - r ^ 2) U q -
        pointedNashEntropy g K (T - r ^ 2) T p) := he
    _ = _ := by ring

end RicciFlow.Bamler.Entropy
