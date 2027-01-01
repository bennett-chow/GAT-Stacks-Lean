/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.LocalCylinder.FullJetOperator

/-! # Both derivative domains are explicit in a full-jet equation limit -/
noncomputable section
open Set Filter
open scoped ContDiff BigOperators Topology
namespace RicciFlow.Analysis.Parabolic.LocalCylinder
variable {W ι : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

/-- An eventual linear parabolic equation passes to the actual full within-jets
of the same limit. Approximant and limit derivative sets may differ. -/
theorem fullJet_equation_of_tendsto
    (S T : Set W) (f : ℕ → W → ℝ) (v : W → ℝ)
    (w τ : W) (e : ι → W) (A : Matrix ι ι ℝ) (drift : W) (c : ℝ)
    (hzero : Tendsto (fun i => f i w) atTop (𝓝 (v w)))
    (hfirst : Tendsto (fun i => iteratedFDerivWithin ℝ 1 (f i) S w)
      atTop (𝓝 (iteratedFDerivWithin ℝ 1 v T w)))
    (hsecond : Tendsto (fun i => iteratedFDerivWithin ℝ 2 (f i) S w)
      atTop (𝓝 (iteratedFDerivWithin ℝ 2 v T w)))
    (heq : ∀ᶠ i in atTop, fullJetOperator S (f i) w τ e A drift = c * f i w) :
    fullJetOperator T v w τ e A drift = c * v w := by
  have hL : Tendsto (fun i => fullJetOperator S (f i) w τ e A drift) atTop
      (𝓝 (fullJetOperator T v w τ e A drift)) :=
    ((hfirst.eval tendsto_const_nhds).sub (tendsto_finsetSum _ (fun i _ =>
      tendsto_finsetSum _ (fun j _ => tendsto_const_nhds.mul
        (hsecond.eval (tendsto_const_nhds (x := ![e i, e j]))))))).sub
      (hfirst.eval tendsto_const_nhds)
  exact tendsto_nhds_unique (hL.congr' heq) (tendsto_const_nhds.mul hzero)

end RicciFlow.Analysis.Parabolic.LocalCylinder
