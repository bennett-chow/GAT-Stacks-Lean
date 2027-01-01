/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Parabolic.DriftMaximum
import RicciFlow.Geometry.SuperRicciFlow
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.CoordinateFormula

/-!
# The maximum-principle core of the `Φ`-gradient estimate on a static metric

Bamler, *Entropy and heat kernel bounds on a Ricci flow background*, Theorem 4.1, cited as
[7, Theorem 4.1] for Property (6) in the proof of Bamler, *Compactness theory of the space of
super Ricci flows*, Inventiones 2023, Theorem 3.36. We treat the static case `g_t ≡ g` with
`Ric_g ≥ 0`.

Let `u` solve the heat equation with values in `(0, 1)` and write `u = Φ(w / √τ)`,
`τ = t + c`, where `Φ` is the Gaussian profile of variance `2`. Then
`∂_t w = Δ w - (w / (2τ)) (|∇w|² - 1)`, and the claim `|∇Φ⁻¹(u)| ≤ τ^{-1/2}` reads `|∇w|² ≤ 1`.
For `Ψ = |∇w|²`, the Bochner formula and `Ric ≥ 0` give
`∂_t Ψ ≤ Δ Ψ - (w/τ) ⟨∇w, ∇Ψ⟩ - Ψ (Ψ - 1) / τ`,
and the drift maximum principle preserves `Ψ ≤ 1`.

This file proves that implication:
- `two_inner_gradFun_laplacian_le`: the static Bochner inequality
  `2 ⟨∇f, ∇Δf⟩ ≤ Δ|∇f|²` when `Ric ≥ 0` (from DifferentialGeometry's Bochner identity
  `bochner_pointwise_concrete_metric`);
- `normGradSqFun_le_one_of_phiEvolution`: if `w` is smooth in space at interior times, satisfies
  the `w`-equation, `Ψ = |∇w|²` is continuous on the closed slab with time derivative
  `2 ⟨∇w, ∇∂_t w⟩`, and `Ψ ≤ 1` initially, then `Ψ ≤ 1` on the slab.

The hypotheses are regularity facts about an actual solution (the PDE for `w` and the
commutation `∂_t |∇w|² = 2⟨∇w, ∇∂_t w⟩` of a static metric); none is a gradient bound. Deriving
them for the heat evolutions of `staticHeatKernel` is the remaining contract.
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

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- For real functions, the vector-valued differential applied to a vector is the manifold
differential applied to it. -/
theorem mvfderiv_apply_eq_mfderiv (f : M → ℝ) (x : M)
    (v : TangentSpace I x) : mvfderiv I f x v = mfderiv I 𝓘(ℝ, ℝ) f x v :=
  rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The differential of `f` in the direction of the gradient of `h` is the metric pairing of
the two gradients. -/
theorem mvfderiv_gradFun (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (x : M) :
    mvfderiv I f x (gradFun (I := I) g h x) =
      g.inner x (gradFun (I := I) g h x) (gradFun (I := I) g f x) := by
  rw [mvfderiv_apply_eq_mfderiv, inner_gradFun_right]

omit [CompactSpace M] in
/-- **Static Bochner inequality.** If `Ric_g ≥ 0`, then `2 ⟨∇f, ∇Δf⟩ ≤ Δ|∇f|²`. -/
theorem two_inner_gradFun_laplacian_le (g : SmoothRiemannianMetric I M) (hg : RicciNonneg g)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    2 * g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g (ΔG (I := I) g ⟨f, hf⟩) x) ≤
      ΔG (I := I) g ⟨normGradSqFun (I := I) g f, normGradSqFun_contMDiff g hf⟩ x := by
  rw [bochner_pointwise_concrete_metric g hf x]
  linarith [chartHessFrobeniusSq_nonneg g hf x, hg x (gradFun (I := I) g f x)]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] in
/-- The Laplacian ignores additive constants. -/
theorem laplacian_sub_const (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (a : ℝ) (hfa : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y => f y - a)
    (x : M) : ΔG (I := I) g ⟨fun y => f y - a, hfa⟩ x = ΔG (I := I) g ⟨f, hf⟩ x := by
  set F : ContMDiffMap I 𝓘(ℝ, ℝ) M ℝ ∞ := ⟨f, hf⟩ with hF
  have heq : F + ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) (M := M) (-a) =
      ⟨fun y => f y - a, hfa⟩ := by
    ext y
    change f y + -a = f y - a
    exact (sub_eq_add_neg _ _).symm
  calc ΔG (I := I) g ⟨fun y => f y - a, hfa⟩ x
      = ΔG (I := I) g (F + ContMDiffMap.const (I := I) (I' := 𝓘(ℝ, ℝ)) (M := M) (-a)) x := by
        rw [heq]
    _ = ΔG (I := I) g F x := by rw [Δ_g_add, Δ_g_const, add_zero]

/-- **Maximum-principle core of [7, Theorem 4.1], static case.** Let `Ric_g ≥ 0`, `c > 0`, and
let `w` be smooth in space at times in `(0, T)` with time derivative `ẇ` satisfying
`ẇ = Δw - (2(t + c))⁻¹ w (|∇w|² - 1)`. Suppose `Ψ = |∇w|²` is continuous on `[0, T] × M` with
`∂_t Ψ = 2 ⟨∇w, ∇ẇ⟩` at interior times, and `Ψ(0, ·) ≤ 1`. Then `Ψ ≤ 1` on `[0, T] × M`. -/
theorem normGradSqFun_le_one_of_phiEvolution (g : SmoothRiemannianMetric I M)
    (hg : RicciNonneg g) {T c : ℝ} (hc : 0 < c) {w wdot : ℝ → M → ℝ}
    (hw : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w t))
    (hweq : ∀ t (ht : t ∈ Ioo 0 T), ∀ x, wdot t x = ΔG (I := I) g ⟨w t, hw t ht⟩ x -
      (2 * (t + c))⁻¹ * (w t x * (normGradSqFun (I := I) g (w t) x - 1)))
    (hΨt : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => normGradSqFun (I := I) g (w r) x)
      (2 * mvfderiv I (wdot t) x (gradFun (I := I) g (w t) x)) t)
    (hΨc : ContinuousOn (fun p : ℝ × M => normGradSqFun (I := I) g (w p.1) p.2)
      (Icc 0 T ×ˢ univ))
    (hΨ0 : ∀ x, normGradSqFun (I := I) g (w 0) x ≤ 1) :
    ∀ t ∈ Icc 0 T, ∀ x, normGradSqFun (I := I) g (w t) x ≤ 1 := by
  have hΨs : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞ (normGradSqFun (I := I) g (w t)) :=
    fun t ht => normGradSqFun_contMDiff g (hw t ht)
  have hus : ∀ t ∈ Ioo 0 T, ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun x => normGradSqFun (I := I) g (w t) x - 1) :=
    fun t ht => (hΨs t ht).sub contMDiff_const
  -- the differential inequality at interior times
  have hineq : ∀ t (ht : t ∈ Ioo 0 T) x,
      2 * mvfderiv I (wdot t) x (gradFun (I := I) g (w t) x) ≤
        ΔG (I := I) g ⟨fun y => normGradSqFun (I := I) g (w t) y - 1, hus t ht⟩ x +
          (-((normGradSqFun (I := I) g (w t) x - 1 + 1) *
              (normGradSqFun (I := I) g (w t) x - 1)) / (t + c) -
            w t x / (t + c) * mvfderiv I (fun y => normGradSqFun (I := I) g (w t) y - 1) x
              (gradFun (I := I) g (w t) x)) := by
    intro t ht x
    have hτ : 0 < t + c := by linarith [ht.1]
    set gw := gradFun (I := I) g (w t) x with hgw
    set Ψt : M → ℝ := normGradSqFun (I := I) g (w t) with hΨt_def
    set L : M → ℝ := ΔG (I := I) g ⟨w t, hw t ht⟩ with hL
    have hLs : ContMDiff I 𝓘(ℝ, ℝ) ∞ L := Δ_g_contMDiff g _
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
    have hLw : mvfderiv I L x gw = g.inner x gw (gradFun (I := I) g L x) :=
      mvfderiv_gradFun g L _ x
    have hboch := two_inner_gradFun_laplacian_le g hg (hw t ht) x
    have hlap := laplacian_sub_const g (hΨs t ht) 1 (hus t ht) x
    rw [hlap, hΨ1, hDu, hww, hLw]
    have hexp : 2 * (g.inner x gw (gradFun (I := I) g L x) - (2 * (t + c))⁻¹ *
          (w t x * mvfderiv I Ψt x gw + (Ψt x - 1) * Ψt x)) =
        2 * g.inner x gw (gradFun (I := I) g L x) +
          (-((Ψt x - 1 + 1) * (Ψt x - 1)) / (t + c) - w t x / (t + c) * mvfderiv I Ψt x gw) := by
      field_simp
      ring
    rw [hexp]
    linarith [hboch]
  have key := weak_maximum_principle_drift (fun _ => g)
    (u := fun t x => normGradSqFun (I := I) g (w t) x - 1)
    (Du := fun t x => 2 * mvfderiv I (wdot t) x (gradFun (I := I) g (w t) x)) hus
    (hΨc.sub continuousOn_const) (fun t ht x => (hΨt t ht x).sub_const 1)
    (fun t x r ℓ => -((r + 1) * r) / (t + c) - w t x / (t + c) * ℓ (gradFun (I := I) g (w t) x))
    (fun t ht x r hr => by
      have hτ : 0 < t + c := by linarith [ht.1]
      have h0 : (0 : TangentSpace I x →L[ℝ] ℝ) (gradFun (I := I) g (w t) x) = 0 := rfl
      rw [h0, mul_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) hτ.le)
    hineq (fun x => by linarith [hΨ0 x])
  intro t ht x
  linarith [key t ht x]

end RicciFlow.Analysis.Heat.SmoothKernel

end
