/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowMetricOneChartSplit

/-! # (A-i) the metric ODE along the soliton flow (Theorem 15.69), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724)
with (15.70) (TeX l.5585). The open child (A-i) `Thm1569FlowMetricDerivStatement`
(`Thm1569FlowMetricOneChartSplit.lean`) is closed here (`thm1569FlowMetricDeriv_of_children`)
over one named chart-free child:

* (A-i-1) `Thm1569FlowMetricLieStatement`, the first variation of the metric along a flow: for
  the jointly smooth local flow `Φ` of `X_s = -∇_{g_s} F_s`, `V_r = dΦ_r w` and
  `u(r) = g_{s+r}(V_r, V_r)`, `u'(t) = (∂_s g)_{s+t}(V_t, V_t) + 2 g_{s+t}(∇_{V_t} X_{s+t}, V_t)`
  (variational equation `V' = ∇_V X` plus `L_X g = 2 Sym(g(∇X, ·))` for the Levi-Civita
  connection).

Proved here:

* (A-i-2) `thm1569NegGradientCov`: `g(∇_v(-∇f), v) = -∇²f(v, v)` (`hessFun_eq_cov_grad` and
  `ℝ`-linearity of the Levi-Civita connection);
* the glue `thm1569FlowMetricDeriv_of_children`: `∂_s g = -2 Ric` (`IsRicciFlowOn.hasDerivAt`,
  `J` open), `Ric = metricRicciAt` (`metricRicciAt_apply_eq_ricciTensor`), (A-i-2), and (15.70)
  at `(V, V)`: `u' = -2(Ric + ∇²F)(V, V) = -2 u / (2(-(s + t))) = u/(s + t)`;
* `thm1569BackwardCutoffMass'_of_flowMetricLie`: `hmass′` over (A-i-1) alone.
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

/-- **(A-i-1) first variation of the metric along the flow of `X = -∇F`** (TeX l.5722–5724).
In the setting of (A-i) without (15.70) and without `J ⊆ (-∞, 0)`: `g_s` a Ricci flow (used only
for joint smoothness and the existence of `∂_s g`) on an open `J`, `F` jointly smooth on
`J × M`, `Φ` a jointly smooth local flow of `X_s = -∇_{g_s} F_s` on `W × (-ε, ε)`. For
`(s, y) ∈ W`, `w ∈ T_y M`, `|t| < ε`, with `V_r = d_y Φ((s, ·), r) w`, the function
`u(r) = g_{s+r}(V_r, V_r)` has derivative
`(∂_s g)_{s+t}(V_t, V_t) + 2 g_{s+t}(∇^{g_{s+t}}_{V_t} X_{s+t}, V_t)` at `t`.

*Why true.* `Φ_r = Φ((s, ·), r)` is the time-`r` map from time `s` of `X`, so for a fixed
tensor `h`, `d/dr Φ_r^* h = Φ_r^*(L_{X_{s+r}} h)`; with the product rule in the time slot of
`g`, `u'(r) = (∂_s g)(V_r, V_r) + (L_X g)(V_r, V_r)`, and for the Levi-Civita connection
(torsion-free, metric) `(L_X g)(V, V) = 2 g(∇_V X, V)`. In a chart at `Φ_t(y)` (fixed for `r`
near `t`): `V' = DX · V` (variational equation; `D_y Φ` is jointly `C¹`, symmetry of second
derivatives) and `X^k ∂_k g_{ij} + g_{kj} ∂_i X^k + g_{ik} ∂_j X^k = 2 Sym g(∇X)` (Christoffel
symbols). The scalar is chart-free: `mfderiv` and `inner` both read vectors in the chart at
`Φ_r(y)`. Est. 150–250 lines (variational equation ~80, Koszul identity ~100). -/
def Thm1569FlowMetricLieStatement : Prop :=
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
      HasDerivAt (fun r => (g (s + r)).inner (Φ (s, y) r)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) r) y w)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) r) y w))
        (deriv (fun r => (g r).inner (Φ (s, y) t)
            (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w)
            (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w)) (s + t) +
          2 * (g (s + t)).inner (Φ (s, y) t)
            ((LeviCivita (g (s + t))).toFun
              (fun x => -gradientFun (g (s + t)) (F (s + t)) x) (Φ (s, y) t)
              (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w))
            (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w)) t

/-- **(A-i-2) `g(∇_v(-∇f), v) = -∇²f(v, v)`** for a smooth function `f` on a Riemannian
manifold: `hessFun_eq_cov_grad` (`∇²f(v, w) = g(∇_v ∇f, w)`) and `∇_v(-Y) = -∇_v Y`. -/
def Thm1569NegGradientCovStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 d) M) (f : M → ℝ), ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ f →
    ∀ (x : M) (v : TangentSpace (𝓡 d) x),
      g.inner x ((LeviCivita g).toFun (fun z => -gradientFun g f z) x v) v =
        -hessTensorAt g f x (vec2 v v)

/-- **(A-i-2) proved.** -/
theorem thm1569NegGradientCov : Thm1569NegGradientCovStatement.{u} := by
  intro d M _ _ _ _ _ g f hf x v
  have hS := gradFun_contMDiff_total_section (I := 𝓡 d) g hf
  have hneg : (fun z => -gradientFun g f z) =
      (-1 : ℝ) • (fun z => gradFun (I := 𝓡 d) g f z) := by
    funext z
    rw [Pi.smul_apply, neg_one_smul]
    rfl
  rw [hneg, (LeviCivita g).isCovariantDerivativeOnUniv.smul_const (-1 : ℝ)
    ((hS x).mdifferentiableAt (by simp)), hessTensorAt_apply, hessFun_eq_cov_grad g hf x v v]
  simp only [map_smul, smul_apply, smul_eq_mul, neg_mul, one_mul]

/-- **(A-i) over (A-i-1)**: (A-i-1), then `∂_s g = -2 Ric` (`J` open), the Ricci bridge, (A-i-2)
and (15.70) at `(V_t, V_t)`. -/
theorem thm1569FlowMetricDeriv_of_children (hL : Thm1569FlowMetricLieStatement.{u}) :
    Thm1569FlowMetricDerivStatement.{u} := by
  intro d M _ _ _ _ _ g J F hJo hJ0 hRF hF hsol W ε Φ hWo hΦ0 hΦ hΦs s y hy w t ht
  refine (hL d M g J F hJo hRF hF W ε Φ hWo hΦ0 hΦ hΦs s y hy w t ht).congr_deriv ?_
  set p := Φ (s, y) t with hp
  set V := mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w with hV
  have hJ : s + t ∈ J := (hΦ (s, y) hy t ht).1.1
  have hst : s + t < 0 := hJ0 hJ
  have hder : deriv (fun r => (g r).inner p V V) (s + t) =
      -2 * ricciTensor (g (s + t)) p V V :=
    (hRF.hasDerivAt (by rw [hJo.interior_eq]; exact hJ) p V V).deriv
  have hFs : ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ (F (s + t)) :=
    hF.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun q => ⟨hJ, mem_univ q⟩
  have hcov := thm1569NegGradientCov d M (g (s + t)) (F (s + t)) hFs p V
  have hsolV := congrArg (fun T => T (vec2 V V)) (hsol (s + t) hJ p)
  simp only [Tensor0SSpace.sub_apply, Tensor0SSpace.add_apply, Tensor0SSpace.smul_apply,
    metricTensor0S_apply, metricRicciAt_apply_eq_ricciTensor, smul_eq_mul] at hsolV
  change ricciTensor (g (s + t)) p V V + hessTensorAt (g (s + t)) (F (s + t)) p (vec2 V V) -
      1 / (2 * -(s + t)) * (g (s + t)).inner p V V = 0 at hsolV
  rw [hder, hcov]
  have hne : s + t ≠ 0 := hst.ne
  have key : ricciTensor (g (s + t)) p V V + hessTensorAt (g (s + t)) (F (s + t)) p (vec2 V V) =
      1 / (2 * -(s + t)) * (g (s + t)).inner p V V := by linarith
  calc -2 * ricciTensor (g (s + t)) p V V +
        2 * -hessTensorAt (g (s + t)) (F (s + t)) p (vec2 V V)
      = -2 * (ricciTensor (g (s + t)) p V V +
          hessTensorAt (g (s + t)) (F (s + t)) p (vec2 V V)) := by ring
    _ = -2 * (1 / (2 * -(s + t)) * (g (s + t)).inner p V V) := by rw [key]
    _ = (g (s + t)).inner p V V / (s + t) := by
      field_simp

/-- **(E1-b-i-1) over (A-i-1)**. -/
theorem thm1569FlowMetricOneChart_of_lie (hL : Thm1569FlowMetricLieStatement.{u}) :
    Thm1569FlowMetricOneChartStatement.{u} :=
  thm1569FlowMetricOneChart_of_deriv (thm1569FlowMetricDeriv_of_children hL)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`hmass′` (Theorem 15.69 backward cutoff mass) over (A-i-1) alone**:
`thm1569BackwardCutoffMass'_of_flowMetricDeriv` with (A-i) from
`thm1569FlowMetricDeriv_of_children`. -/
theorem thm1569BackwardCutoffMass'_of_flowMetricLie {n Δ : ℕ}
    (hL : Thm1569FlowMetricLieStatement.{u}) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_flowMetricDeriv (E := E) (thm1569FlowMetricDeriv_of_children hL)

end RicciFlow.Bamler.Structure
