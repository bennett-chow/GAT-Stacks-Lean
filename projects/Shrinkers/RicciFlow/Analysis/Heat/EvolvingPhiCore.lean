/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.SmoothKernelPhiGradient
import RicciFlow.Geometry.SuperRicciFlowBochner

/-!
# The maximum-principle core of the `Φ`-gradient estimate along an evolving metric

Bamler, *Entropy and heat kernel bounds on a Ricci flow background*, Theorem 4.1, cited as
[7, Theorem 4.1] for Property (6) in the proof of Bamler, *Compactness theory of the space of
super Ricci flows*, Inventiones 2023, Theorem 3.36. This is the evolving (super Ricci flow)
case.

For a family `g_t` and `Ψ = |∇w|²_{g_t}`, differentiating the inverse metric gives
`∂_t Ψ = 2 ⟨∇w, ∇∂_t w⟩ - (∂_t g)(∇w, ∇w)`. The Bochner formula at time `t` gives
`ΔΨ ≥ 2 Ric(∇w, ∇w) + 2 ⟨∇w, ∇Δw⟩`. With the transformed equation for `w`, this yields
`(∂_t - Δ)Ψ ≤ -(∂_t g + 2 Ric)(∇w, ∇w) - (w/τ) ⟨∇w, ∇Ψ⟩ - Ψ (Ψ - 1)/τ`.
Under the super Ricci flow inequality the first term is nonpositive.

`normGradSqFun_le_one_of_phiEvolution_evolving` takes the metric-derivative term `Q` as data.
Its hypotheses are:
- `hΨt`: `∂_t Ψ = 2 ⟨∇w, ∇ẇ⟩ - Q` (a regularity identity, proved under smoothness elsewhere);
- `hQ`: the super Ricci flow inequality evaluated on `∇w`, namely `-2 Ric(∇w, ∇w) ≤ Q`
  (supplied by `IsSuperRicciFlowOn.neg_two_ricci_le_of_hasDerivAt` when `Q = (∂_t g)(∇w, ∇w)`).

The conclusion is `Ψ ≤ 1` on `[0, T] × M` whenever `Ψ(0) ≤ 1`.
-/

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- **Maximum-principle core of [7, Theorem 4.1] along an evolving metric.** Let `c > 0`, `w`
smooth in space at times in `(0, T)` with `ẇ = Δ_{g_t} w - (2(t + c))⁻¹ w (|∇w|²_{g_t} - 1)`.
Suppose `Ψ = |∇w|²_{g_t}` is continuous on `[0, T] × M` with
`∂_t Ψ = 2 ⟨∇w, ∇ẇ⟩_{g_t} - Q`, that `-2 Ric_{g_t}(∇w, ∇w) ≤ Q` (the super Ricci flow
inequality), and that `Ψ(0, ·) ≤ 1`. Then `Ψ ≤ 1` on `[0, T] × M`. -/
theorem normGradSqFun_le_one_of_phiEvolution_evolving (g : ℝ → SmoothRiemannianMetric I M)
    {T c : ℝ} (hc : 0 < c) {w wdot Q : ℝ → M → ℝ}
    (hw : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t))
    (hweq : ∀ t (ht : t ∈ Ioo 0 T), ∀ x, wdot t x = ΔG (I := I) (g t) ⟨w t, hw t ht⟩ x -
      (2 * (t + c))⁻¹ * (w t x * (normGradSqFun (I := I) (g t) (w t) x - 1)))
    (hΨt : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => normGradSqFun (I := I) (g r) (w r) x)
      (2 * mvfderiv I (wdot t) x (gradFun (I := I) (g t) (w t) x) - Q t x) t)
    (hQ : ∀ t ∈ Ioo 0 T, ∀ x, -2 * ricciTensor (I := I) (g t) x
      (gradFun (I := I) (g t) (w t) x) (gradFun (I := I) (g t) (w t) x) ≤ Q t x)
    (hΨc : ContinuousOn (fun p : ℝ × M => normGradSqFun (I := I) (g p.1) (w p.1) p.2)
      (Icc 0 T ×ˢ univ))
    (hΨ0 : ∀ x, normGradSqFun (I := I) (g 0) (w 0) x ≤ 1) :
    ∀ t ∈ Icc 0 T, ∀ x, normGradSqFun (I := I) (g t) (w t) x ≤ 1 := by
  have hΨs : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (normGradSqFun (I := I) (g t) (w t)) :=
    fun t ht => normGradSqFun_contMDiff (g t) (hw t ht)
  have hus : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => normGradSqFun (I := I) (g t) (w t) x - 1) :=
    fun t ht => (hΨs t ht).sub contMDiff_const
  -- the differential inequality at interior times
  have hineq : ∀ t (ht : t ∈ Ioo 0 T) x,
      2 * mvfderiv I (wdot t) x (gradFun (I := I) (g t) (w t) x) - Q t x ≤
        ΔG (I := I) (g t) ⟨fun y => normGradSqFun (I := I) (g t) (w t) y - 1, hus t ht⟩ x +
          (-((normGradSqFun (I := I) (g t) (w t) x - 1 + 1) *
              (normGradSqFun (I := I) (g t) (w t) x - 1)) / (t + c) -
            w t x / (t + c) *
              mvfderiv I (fun y => normGradSqFun (I := I) (g t) (w t) y - 1) x
              (gradFun (I := I) (g t) (w t) x)) := by
    intro t ht x
    have hτ : 0 < t + c := by linarith [ht.1]
    have hQt := hQ t ht x
    set gw := gradFun (I := I) (g t) (w t) x with hgw
    set Ψt : M → ℝ := normGradSqFun (I := I) (g t) (w t) with hΨt_def
    set L : M → ℝ := ΔG (I := I) (g t) ⟨w t, hw t ht⟩ with hL
    have hLs : ContMDiff I 𝓘(ℝ, ℝ) ∞ L := Δ_g_contMDiff (g t) _
    have hwd : MDifferentiableAt I 𝓘(ℝ, ℝ) (w t) x := (hw t ht x).mdifferentiableAt (by simp)
    have hΨd : MDifferentiableAt I 𝓘(ℝ, ℝ) Ψt x := (hΨs t ht x).mdifferentiableAt (by simp)
    have hLd : MDifferentiableAt I 𝓘(ℝ, ℝ) L x := (hLs x).mdifferentiableAt (by simp)
    have hΨ1d : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => Ψt y - 1) x :=
      hΨd.sub mdifferentiableAt_const
    have hprod : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => w t y * (Ψt y - 1)) x := hwd.mul hΨ1d
    have hcp : MDifferentiableAt I 𝓘(ℝ, ℝ)
        (fun y => (2 * (t + c))⁻¹ * (w t y * (Ψt y - 1))) x := mdifferentiableAt_const.mul hprod
    have hwdot : wdot t = fun y => L y - (2 * (t + c))⁻¹ * (w t y * (Ψt y - 1)) :=
      funext (hweq t ht)
    have hΨ1 : mvfderiv I (fun y => Ψt y - 1) x = mvfderiv I Ψt x := by
      rw [mvfderiv_fun_sub hΨd mdifferentiableAt_const, mvfderiv_const, sub_zero]
    have hDu : mvfderiv I (wdot t) x gw =
        mvfderiv I L x gw - (2 * (t + c))⁻¹ *
          (w t x * mvfderiv I Ψt x gw + (Ψt x - 1) * mvfderiv I (w t) x gw) := by
      rw [hwdot, mvfderiv_fun_sub hLd hcp,
        mvfderiv_fun_mul mdifferentiableAt_const hprod, mvfderiv_const,
        mvfderiv_fun_mul hwd hΨ1d, hΨ1, smul_zero, add_zero]
      rfl
    have hww : mvfderiv I (w t) x gw = Ψt x := by
      rw [mvfderiv_gradFun]
      rfl
    have hLw : mvfderiv I L x gw = (g t).inner x gw (gradFun (I := I) (g t) L x) :=
      mvfderiv_gradFun (g t) L _ x
    have hboch := two_ricci_add_two_inner_gradFun_laplacian_le (g t) (hw t ht) x
    have hlap := laplacian_sub_const (g t) (hΨs t ht) 1 (hus t ht) x
    rw [hlap, hΨ1, hDu, hww, hLw]
    have hexp : 2 * ((g t).inner x gw (gradFun (I := I) (g t) L x) - (2 * (t + c))⁻¹ *
          (w t x * mvfderiv I Ψt x gw + (Ψt x - 1) * Ψt x)) =
        2 * (g t).inner x gw (gradFun (I := I) (g t) L x) +
          (-((Ψt x - 1 + 1) * (Ψt x - 1)) / (t + c) - w t x / (t + c) * mvfderiv I Ψt x gw) := by
      field_simp
      ring
    rw [hexp]
    linarith [hboch, hQt]
  have key := weak_maximum_principle_drift g
    (u := fun t x => normGradSqFun (I := I) (g t) (w t) x - 1)
    (Du := fun t x => 2 * mvfderiv I (wdot t) x (gradFun (I := I) (g t) (w t) x) - Q t x) hus
    (hΨc.sub continuousOn_const) (fun t ht x => (hΨt t ht x).sub_const 1)
    (fun t x r ℓ => -((r + 1) * r) / (t + c) -
      w t x / (t + c) * ℓ (gradFun (I := I) (g t) (w t) x))
    (fun t ht x r hr => by
      have hτ : 0 < t + c := by linarith [ht.1]
      have h0 : (0 : TangentSpace I x →L[ℝ] ℝ) (gradFun (I := I) (g t) (w t) x) = 0 := rfl
      rw [h0, mul_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hτ.le)
    hineq (fun x => by linarith [hΨ0 x])
  intro t ht x
  linarith [key t ht x]

end RicciFlow.Analysis.Heat.SmoothKernel

end
