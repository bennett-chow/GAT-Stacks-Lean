/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowMetricJointDiffProof
import DifferentialGeometry.Geometry.Comparison.Variation.FirstVariation.Basic

/-! # (A-i-1b) the frozen-metric first variation (Theorem 15.69), split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem 15.69 (TeX l.5722–5724).
The child (A-i-1b) `Thm1569FrozenMetricLieStatement` (`Thm1569FlowMetricLieSplit.lean`) is
closed here (`thm1569FrozenMetricLie_of_symmetry`) over one named child:

* (A-i-1b-sym) `Thm1569FlowSymmetryLemmaStatement`: the covariant derivative along
  `γ(r) = Φ_r y` (Levi-Civita connection of the frozen metric `h = g_{s+t}`) of
  `V_r = d_y Φ_r w` at `r = t` equals `∇^h_{V_t} X`, `X = -∇_h F_{s+t}` (symmetry lemma
  `D_r ∂_x Φ = D_x ∂_r Φ` with `∂_r Φ_r = X_{s+r} ∘ Φ_r`).

The Koszul step of the brief is not needed: metric compatibility along curves is the library
lemma `Riemannian.Variation.inner_deriv_at` (`d/dr h(V, V) = 2 h(D_r V, V)`), and the
differentiability of the chart reading of `V_r` is proved here from the joint smoothness of `Φ`
(parametric `ContMDiffAt.mfderiv`, as in `thm1569FlowMetricJointDiff`).

Corollary: `hmass′` (Theorem 15.69 backward cutoff mass) over (A-i-1b-sym) alone
(`thm1569BackwardCutoffMass'_of_flowSymmetryLemma`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Manifold
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(A-i-1b-sym) the symmetry lemma along the gradient flow**, in the setting of (A-i-1):
with `h = g_{s+t}`, `γ(r) = Φ((s, y), r)`, `V_r = d_y Φ((s, ·), r) w` and `X = -∇_h F_{s+t}`,
the `h`-covariant derivative of `V` along `γ` at `r = t` is `∇^h_{V_t} X`.

*Why true.* `∂_r Φ((s, x), r) = X_{s+r}(Φ((s, x), r))` and `Φ` is jointly smooth, so the
second derivatives of `(x, r) ↦ φ_p(Φ((s, x), r))` (chart `φ_p` at `p = Φ_t y`) commute:
`∂_r (φ_p-reading of V_r)|_{r=t} = D(X̂_{s+t})(p̂) V̂_t` (only the spatial derivative of the
time-`s + t` field enters at `r = t`). Hence, with `γ'(t) = X_{s+t}(p)`,
`D_r V|_t = V̂' + Γ(γ̂', V̂) = DX̂ V̂ + Γ(V̂, X̂) = ∇_{V_t} X` (`Γ` symmetric). Library route:
`covDerivAlong_commute_transverse_longitudinal_of_variation` for
`f(u, v) = Φ((s, c(u)), v)`, `c` the chart line through `y` with velocity `w`, then the
covariant derivative of `X ∘ (u ↦ f(u, t))` at `0` is `∇_{V_t} X`
(`derivAlongWithin_leviCivita_eq_covDerivAlong`). Est. 120–160 lines. -/
def Thm1569FlowSymmetryLemmaStatement : Prop :=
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
      covDerivAlong (I := 𝓡 d) (g (s + t)) (Φ (s, y))
          (fun r => mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) r) y w) t =
        (LeviCivita (g (s + t))).toFun
          (fun x => -gradientFun (g (s + t)) (F (s + t)) x) (Φ (s, y) t)
          (mfderiv (𝓡 d) (𝓡 d) (fun q => Φ (s, q) t) y w)

/-- **(A-i-1b) over (A-i-1b-sym)**: metric compatibility along `γ(r) = Φ_r y`
(`inner_deriv_at`) gives `d/dr h(V_r, V_r)|_{r=t} = 2 h(D_r V|_t, V_t)`, and
(A-i-1b-sym) identifies `D_r V|_t = ∇_{V_t} X`. -/
theorem thm1569FrozenMetricLie_of_symmetry (hsym : Thm1569FlowSymmetryLemmaStatement.{u}) :
    Thm1569FrozenMetricLieStatement.{u} := by
  intro d M _ _ _ _ _ g J F hJo hRF hFs W ε Φ hWo hΦ0 hΦ hΦs s y hy w t ht
  let V : (r : ℝ) → TangentSpace (𝓡 d) (Φ (s, y) r) := fun r =>
    mfderiv (𝓡 d) (𝓡 d) (fun x => Φ (s, x) r) y w
  have hΦsAt : ContMDiffAt ((𝓘(ℝ, ℝ).prod (𝓡 d)).prod 𝓘(ℝ, ℝ)) (𝓡 d) ∞
      (fun v : (ℝ × M) × ℝ => Φ v.1 v.2) ((s, y), t) :=
    hΦs.contMDiffAt ((hWo.prod isOpen_Ioo).mem_nhds ⟨hy, ht⟩)
  have hγ : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 d) ∞ (Φ (s, y)) t :=
    ContMDiffAt.comp (g := fun v : (ℝ × M) × ℝ => Φ v.1 v.2)
      (f := fun r : ℝ => ((s, y), r)) t hΦsAt (contMDiffAt_const.prodMk contMDiffAt_id)
  -- the chart reading of `V_r` is differentiable (parametric derivative of the smooth flow)
  have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓡 d) ∞
      (Function.uncurry fun (r : ℝ) (x : M) => Φ (s, x) r) (t, y) :=
    ContMDiffAt.comp (g := fun v : (ℝ × M) × ℝ => Φ v.1 v.2)
      (f := fun z : ℝ × M => ((s, z.2), z.1)) (t, y) hΦsAt
      ((contMDiffAt_const.prodMk contMDiffAt_snd).prodMk contMDiffAt_fst)
  have hdf := ContMDiffAt.mfderiv (I := 𝓡 d) (I' := 𝓡 d)
    (fun (r : ℝ) (x : M) => Φ (s, x) r) (fun _ => y) hf contMDiffAt_const
    (m := ∞) (by simp)
  let e₀ := trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d)) y
  have hy0 : y ∈ e₀.baseSet := mem_baseSet_trivializationAt _ (TangentSpace (𝓡 d)) y
  have hev : chartRepAt (I := 𝓡 d) (Φ (s, y)) V t =
      fun r => inTangentCoordinates (𝓡 d) (𝓡 d) (fun _ : ℝ => y) (fun r : ℝ => Φ (s, y) r)
        (fun r : ℝ => mfderiv (𝓡 d) (𝓡 d) (fun x => Φ (s, x) r) y) t r (e₀ ⟨y, w⟩).2 := by
    funext r
    simp only [inTangentCoordinates, ContinuousLinearMap.inCoordinates]
    change _ = (trivializationAt (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d))
        (Φ (s, y) t)).continuousLinearMapAt ℝ (Φ (s, y) r)
      (mfderiv (𝓡 d) (𝓡 d) (fun x => Φ (s, x) r) y (e₀.symmL ℝ y (e₀ ⟨y, w⟩).2))
    rw [e₀.symmL_apply hy0, e₀.symm_apply_apply_mk hy0]
    rfl
  have hV : DifferentiableAt ℝ (chartRepAt (I := 𝓡 d) (Φ (s, y)) V t) t := by
    rw [hev]
    exact (contMDiffAt_iff_contDiffAt.1 (hdf.clm_apply contMDiffAt_const)).differentiableAt
      (by simp)
  -- metric compatibility along the curve, then the symmetry lemma
  have h := DifferentialGeometry.Geometry.Riemannian.Variation.inner_deriv_at (I := 𝓡 d)
    (n := ∞) (by simp) (g (s + t)) (Φ (s, y)) V V t hγ hV hV
  have hs := hsym d M g J F hJo hRF hFs W ε Φ hWo hΦ0 hΦ hΦs s y hy w t ht
  change covDerivAlong (I := 𝓡 d) (g (s + t)) (Φ (s, y)) V t = _ at hs
  rw [hs] at h
  refine h.congr_deriv ?_
  rw [(g (s + t)).symm (Φ (s, y) t) (V t)]
  ring

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **`hmass′` (Theorem 15.69 backward cutoff mass) over (A-i-1b-sym) alone**:
`thm1569BackwardCutoffMass'_of_frozenMetricLie` with (A-i-1b) from
`thm1569FrozenMetricLie_of_symmetry`. -/
theorem thm1569BackwardCutoffMass'_of_flowSymmetryLemma {n Δ : ℕ}
    (hsym : Thm1569FlowSymmetryLemmaStatement.{u}) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_frozenMetricLie E (thm1569FrozenMetricLie_of_symmetry hsym)

end RicciFlow.Bamler.Structure
