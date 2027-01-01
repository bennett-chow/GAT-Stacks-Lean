/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.IntrinsicRankOneDerivatives
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # Curvature and projection derivatives on the entire prescribed rank-one sequence -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology Matrix.Norms.Frobenius
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]


/-- All curvature norms have their specified limits on the original sequence
if every further sequence of its indices admits a strictly increasing
extraction with these limits. This allows the projection to be chosen once
on the original sequence. -/
theorem rank_one_derivative_decay_of_subsequential_jets
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hn : normalizedGradientRicciSoliton g f) (p : ℕ → ScalarSectionalFrame g f)
    {m : ℝ} (hm : 0 < m) (hfloor : ∀ n, m ≤ metricScalarAt g (p n).center)
    (hdim : Module.finrank ℝ E = 4)
    (hratio : Tendsto (fun n => metricScalarAt g (p n).center / f (p n).center) atTop (𝓝 0))
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) (hr : A.rank = 1)
    (hlim : Tendsto (fun n => (p n).matrix) atTop (𝓝 A))
    (hsub : ∀ σ : ℕ → ℕ, StrictMono σ → ∃ l : ℕ → ℕ, StrictMono l ∧
      ∀ j : ℕ, Tendsto (fun n => curvDerivNorm j
        (scaleMetric _ (p (σ (l n))).scalar_pos g) (p (σ (l n))).center)
        atTop (𝓝 (if j = 0 then 1 else 0))) :
    IntrinsicRankOneDerivativeDecay p := by
  have hh (j : ℕ) : Tendsto (fun n => curvDerivNorm j
      (scaleMetric _ (p n).scalar_pos g) (p n).center)
      atTop (𝓝 (if j = 0 then 1 else 0)) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ρ,_,hρ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨l,_,hl⟩ := hsub (ns ∘ ρ) hρ
    exact ⟨ρ ∘ l,hl j⟩
  obtain ⟨B,hB⟩ := (hh 0).bddAbove_range
  apply scalarSectionalFrames_intrinsic_rankOne_derivative_decay g f hn p hm hfloor hdim
    hratio hA hr hlim (fun n => hB ⟨n,rfl⟩)
  intro j hj
  simpa only [ite_eq_right (show j ≠ 0 by omega)] using hh j

end RicciFlow.VolumeDichotomy
