/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Weak.WeaklyTwiceDifferentiableMul
import RicciFlow.Bamler.Weak.WeaklyTwiceDifferentiableMetricCompare

/-! # Proposition 4.7 of Bamler III, assembled (boundaryless case)

Source: arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Proposition 4.7 (`Prop_what_is_weakly_2_diff`)
and the Claim in its proof.

`prop47_of` gives the scalar clauses of Proposition 4.7 (`C²`, sums, differences, products and
absolute values) over three named statement-only children:

* `HessianMetricChangeStatement` (`WeaklyTwiceDifferentiableMetricIndependence`), which with
  `metricCompareOnCompactStatement_holds` gives the remark after Definition 4.6;
* `HessianMulBoundStatement` (`WeaklyTwiceDifferentiableMul`), the product rule bound;
* `AbsLocalClaimStatement` (below), the Claim in the source proof for `k = 1`.

The `C²` clause holds outright (`c2Statement_holds`). The bundle clause `BundleNormStatement` is
not reduced here: the source deduces it from the Claim for `k = rank E` in a local orthonormal
frame.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Weak

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable (I M) in
/-- The Claim in the proof of Prop. 4.7 for `k = 1`: if conditions (1)-(4) hold for `u` on an open
set, then each point of it has a neighbourhood on which they hold for `|u|` (with the family
`√(v_ε² + ε)` in the source). Open. -/
def AbsLocalClaimStatement [I.Boundaryless] : Prop :=
  ∀ (g : SmoothRiemannianMetric I M) (U : Set M) (u : M → ℝ) (v : ℝ → M → ℝ) (C : ℝ),
    IsOpen U → Continuous u → ChartLocallyLipschitz I u → IsWeakC2Approximation g U u v C →
      ∀ x ∈ U, ∃ V : Set M, IsOpen V ∧ x ∈ V ∧ ∃ (w : ℝ → M → ℝ) (C' : ℝ),
        IsWeakC2Approximation g V (fun y => |u y|) w C'

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] in
/-- Chartwise local Lipschitz continuity is preserved by the absolute value. -/
theorem ChartLocallyLipschitz.abs {u : M → ℝ} (h : ChartLocallyLipschitz I u) :
    ChartLocallyLipschitz I (fun x => |u x|) := by
  intro α y hy
  obtain ⟨K, t, ht, hK⟩ := h α hy
  refine ⟨1 * K, t, ht, ?_⟩
  have := (lipschitzWith_one_norm (E := ℝ)).comp_lipschitzOnWith hK
  simpa [Function.comp_def, Real.norm_eq_abs] using this

/-- **Prop. 4.7, absolute value clause**, over the Claim for `k = 1`. -/
theorem absStatement_of [I.Boundaryless] (habs : AbsLocalClaimStatement I M) :
    AbsStatement I M := by
  intro u hu
  refine ⟨continuous_abs.comp hu.continuous, hu.locallyLipschitz.abs, fun x => ?_⟩
  obtain ⟨U, hU, hx, g, v, C, hA⟩ := hu.exists_local x
  obtain ⟨V, hV, hxV, w, C', hB⟩ :=
    habs g U u v C hU hu.continuous hu.locallyLipschitz hA x hx
  exact ⟨V, hV, hxV, g, w, C', hB⟩

/-- **The remark after Definition 4.6**, over the Hessian change-of-metric bound. -/
theorem metricIndependenceStatement_of_hessianMetricChange [I.Boundaryless]
    (hhess : HessianMetricChangeStatement I M) : MetricIndependenceStatement I M :=
  metricIndependenceStatement_of metricCompareOnCompactStatement_holds hhess

/-- **Bamler III, Proposition 4.7** (scalar clauses, boundaryless case): `C²` functions, sums,
differences, products and absolute values of weakly twice differentiable functions are weakly
twice differentiable, over three named children. -/
theorem prop47_of [I.Boundaryless]
    (hhess : HessianMetricChangeStatement I M) (hHM : HessianMulBoundStatement I M)
    (habs : AbsLocalClaimStatement I M) :
    C2Statement I M ∧ AddStatement I M ∧ SubStatement I M ∧ MulStatement I M ∧
      AbsStatement I M := by
  have hK5 := metricIndependenceStatement_of_hessianMetricChange hhess
  exact ⟨c2Statement_holds, addStatement_of_metricIndependence hK5,
    subStatement_of_metricIndependence hK5, mulStatement_of hHM hK5, absStatement_of habs⟩

end RicciFlow.Bamler.Weak
