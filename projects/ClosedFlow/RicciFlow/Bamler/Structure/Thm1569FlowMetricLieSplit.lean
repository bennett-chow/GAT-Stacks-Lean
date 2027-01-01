/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowMetricDerivSplit

/-! # (A-i-1) the first variation of the metric along the flow (Theorem 15.69), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724).
The open child (A-i-1) `Thm1569FlowMetricLieStatement` (`Thm1569FlowMetricDerivSplit.lean`) is
closed here (`thm1569FlowMetricLie_of_children`) over two named children, both in the setting
of (A-i-1) and both about the scalar `G(a, r) = g_a(Φ_r y)(V_r, V_r)`, `V_r = d_y Φ_r w`:

* (A-i-1a) `Thm1569FlowMetricJointDiffStatement`: `G` is jointly differentiable at
  `(s + t, t)` (time slot and flow slot together);
* (A-i-1b) `Thm1569FrozenMetricLieStatement`: with the metric frozen at `a = s + t`,
  `∂_r G(s + t, r)|_{r = t} = 2 g_{s+t}(∇^{g_{s+t}}_{V_t} X_{s+t}, V_t)` (variational equation
  `V' = DX · V` plus the Koszul form of `L_X g = 2 Sym g(∇X, ·)`).

Proved here:

* `hasDerivAt_add_diag_of_differentiableAt`: for `G : ℝ × ℝ → ℝ` differentiable at `(s + t, t)`,
  `r ↦ G(s + r, r)` has derivative `∂_a G(s + t, t) + ∂_r G(s + t, t)` at `t`;
* the glue `thm1569FlowMetricLie_of_children`: that chain rule, with the second partial read off
  from (A-i-1b);
* `thm1569BackwardCutoffMass'_of_flowMetricLieChildren`: `hmass′` over (A-i-1a) and (A-i-1b).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Diagonal chain rule.** If `G : ℝ × ℝ → ℝ` is differentiable at `(s + t, t)`, then
`r ↦ G(s + r, r)` has derivative `∂_1 G(s + t, t) + ∂_2 G(s + t, t)` at `t`. -/
theorem hasDerivAt_add_diag_of_differentiableAt {G : ℝ × ℝ → ℝ} {s t : ℝ}
    (hG : DifferentiableAt ℝ G (s + t, t)) :
    HasDerivAt (fun r => G (s + r, r))
      (deriv (fun a => G (a, t)) (s + t) + deriv (fun r => G (s + t, r)) t) t := by
  set L := fderiv ℝ G (s + t, t)
  have hL : HasFDerivAt G L (s + t, t) := hG.hasFDerivAt
  have h1 : HasDerivAt (fun a : ℝ => G (a, t)) (L ((1 : ℝ), (0 : ℝ))) (s + t) :=
    HasFDerivAt.comp_hasDerivAt (f := fun a : ℝ => (a, t)) (s + t) hL
      ((hasDerivAt_id' (x := s + t)).prodMk (hasDerivAt_const (x := s + t) (c := t)))
  have h2 : HasDerivAt (fun r : ℝ => G (s + t, r)) (L ((0 : ℝ), (1 : ℝ))) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (s + t, r)) t hL
      ((hasDerivAt_const (x := t) (c := s + t)).prodMk (hasDerivAt_id' (x := t)))
  have h3 : HasDerivAt (fun r : ℝ => G (s + r, r)) (L ((1 : ℝ), (1 : ℝ))) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun r : ℝ => (s + r, r)) t hL
      (((hasDerivAt_id' (x := t)).const_add s).prodMk (hasDerivAt_id' (x := t)))
  have hsplit : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by simp
  rw [h1.deriv, h2.deriv, ← map_add, ← hsplit]
  exact h3

/-- **(A-i-1a) joint differentiability of `G(a, r) = g_a(Φ_r y)(V_r, V_r)`** at `(s + t, t)`,
in the setting of (A-i-1) (`Thm1569FlowMetricLieStatement`), with `V_r = d_y Φ((s, ·), r) w`.

*Why true.* `s + t ∈ J` and `J` is open, so `IsRicciFlowOn.locallySmooth` on a slab
`[c, d] ∋ s + t` with `c < s + t < d` makes the metric coefficients `g_{ij}(a, x)` jointly
smooth near `(s + t, Φ_t y)` in the chart at `Φ_t y`; `Φ` is jointly smooth on the open set
`W ×ˢ (-ε, ε)`, so `r ↦ Φ_r y` and the chart reading of `r ↦ d_y Φ_r w` are smooth near `t`.
The scalar is chart-free (`mfderiv` and `inner` both read vectors in `chartAt (Φ_r y)`), so
near `(s + t, t)` it equals `Σ g_{ij}(a, Φ_r y) V_r^i V_r^j` read in the fixed chart at `Φ_t y`,
a smooth function of `(a, r)`. Est. 80–120 lines (chart transition of `mfderiv` and of `inner`
is the main cost). -/
def Thm1569FlowMetricJointDiffStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 d) M) (J : Set ℝ) (F : ℝ → M → ℝ),
    IsOpen J → RicciFlow.Geometry.IsRicciFlowOn g J →
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2) (J ×ˢ univ) →
    ∀ (W : Set (ℝ × M)) (ε : ℝ) (Φ : ℝ × M → ℝ → M), IsOpen W →
    (∀ z ∈ W, Φ z 0 = z.2) →
    (∀ z ∈ W, ∀ t ∈ Ioo (-ε) ε, (z.1 + t, Φ z t) ∈ J ×ˢ (univ : Set M) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (Φ z) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g (z.1 + t)) (F (z.1 + t)) (Φ z t)))) →
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
      (fun v : (ℝ × M) × ℝ => Φ v.1 v.2) (W ×ˢ Ioo (-ε) ε) →
    ∀ (s : ℝ) (y : M), (s, y) ∈ W → ∀ (w : TangentSpace (𝓡 d) y), ∀ t ∈ Ioo (-ε) ε,
      DifferentiableAt ℝ (fun q : ℝ × ℝ => (g q.1).inner (Φ (s, y) q.2)
          (mfderiv (𝓡 d) (𝓡 d) (fun x => Φ (s, x) q.2) y w)
          (mfderiv (𝓡 d) (𝓡 d) (fun x => Φ (s, x) q.2) y w)) (s + t, t)

/-- **(A-i-1b) the frozen-metric first variation** (TeX l.5722–5724, the `L_X g` term), in the
setting of (A-i-1): with the metric frozen at time `s + t`, `V_r = d_y Φ((s, ·), r) w` and
`X_a = -∇_{g_a} F_a`, `r ↦ g_{s+t}(Φ_r y)(V_r, V_r)` has derivative
`2 g_{s+t}(∇^{g_{s+t}}_{V_t} X_{s+t}, V_t)` at `t`.

*Why true.* In the chart at `p = Φ_t y`: `∂_r Φ_r y = X_{s+r}(Φ_r y)` and joint smoothness of
`Φ` give the variational equation `∂_r V_r|_{r=t} = DX_{s+t}(p) V_t` (symmetry of second
derivatives of `(r, x) ↦ Φ((s, x), r)`); the product rule gives
`∂_r [h_{ij}(Φ_r y) V^i V^j] = X^k ∂_k h_{ij} V^i V^j + 2 h_{ij} (DX V)^i V^j` for `h = g_{s+t}`;
the Koszul formula for the Christoffel symbols of `h` (`Γ_{kij} + Γ_{ikj} = ∂_k h_{ij}` after
lowering) turns this into `2 h(∇^h_V X, V)`. Est. 150–200 lines (variational equation ~80,
Koszul identity ~80, chart reading of `LeviCivita.toFun` and `mfderiv`). -/
def Thm1569FrozenMetricLieStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric (𝓡 d) M) (J : Set ℝ) (F : ℝ → M → ℝ),
    IsOpen J → RicciFlow.Geometry.IsRicciFlowOn g J →
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => F z.1 z.2) (J ×ˢ univ) →
    ∀ (W : Set (ℝ × M)) (ε : ℝ) (Φ : ℝ × M → ℝ → M), IsOpen W →
    (∀ z ∈ W, Φ z 0 = z.2) →
    (∀ z ∈ W, ∀ t ∈ Ioo (-ε) ε, (z.1 + t, Φ z t) ∈ J ×ˢ (univ : Set M) ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) (Φ z) t
        ((1 : ℝ →L[ℝ] ℝ).smulRight (-gradientFun (g (z.1 + t)) (F (z.1 + t)) (Φ z t)))) →
    ContMDiffOn ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
      (fun v : (ℝ × M) × ℝ => Φ v.1 v.2) (W ×ˢ Ioo (-ε) ε) →
    ∀ (s : ℝ) (y : M), (s, y) ∈ W → ∀ (w : TangentSpace (𝓡 d) y), ∀ t ∈ Ioo (-ε) ε,
      HasDerivAt (fun r => (g (s + t)).inner (Φ (s, y) r)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) r) y w)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) r) y w))
        (2 * (g (s + t)).inner (Φ (s, y) t)
            ((LeviCivita (g (s + t))).toFun
              (fun x => -gradientFun (g (s + t)) (F (s + t)) x) (Φ (s, y) t)
              (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w))
            (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w)) t

/-- **(A-i-1) over (A-i-1a) and (A-i-1b)**: the diagonal chain rule for
`G(a, r) = g_a(Φ_r y)(V_r, V_r)` at `(s + t, t)`, with `∂_r G(s + t, t)` from (A-i-1b). -/
theorem thm1569FlowMetricLie_of_children (hD : Thm1569FlowMetricJointDiffStatement.{u})
    (hF : Thm1569FrozenMetricLieStatement.{u}) : Thm1569FlowMetricLieStatement.{u} := by
  intro d M _ _ _ _ _ g J F hJo hRF hFs W ε Φ hWo hΦ0 hΦ hΦs s y hy w t ht
  have hdiff := hD d M g J F hJo hRF hFs W ε Φ hWo hΦ0 hΦ hΦs s y hy w t ht
  have hfrozen := hF d M g J F hJo hRF hFs W ε Φ hWo hΦ0 hΦ hΦs s y hy w t ht
  have hchain := hasDerivAt_add_diag_of_differentiableAt hdiff
  rw [hfrozen.deriv] at hchain
  exact hchain

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`hmass′` (Theorem 15.69 backward cutoff mass) over (A-i-1a) and (A-i-1b)**:
`thm1569BackwardCutoffMass'_of_flowMetricLie` with (A-i-1) from
`thm1569FlowMetricLie_of_children`. -/
theorem thm1569BackwardCutoffMass'_of_flowMetricLieChildren {n Δ : ℕ}
    (hD : Thm1569FlowMetricJointDiffStatement.{u})
    (hF : Thm1569FrozenMetricLieStatement.{u}) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_flowMetricLie (E := E) (thm1569FlowMetricLie_of_children hD hF)

end RicciFlow.Bamler.Structure
