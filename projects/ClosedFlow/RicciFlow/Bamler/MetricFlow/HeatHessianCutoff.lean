/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Operator.Laplacian.TensorInner
import RicciFlow.Analysis.Parabolic.BernsteinFirstOrderSupport
import RicciFlow.Geometry.Flow.RicciFlow.HeatGradientEstimate

/-!
# The cutoff form of the interior Hessian estimate for the heat equation

Let `(g_t)` be a Ricci flow and `u` a solution of the heat equation. Under Ricci flow the
Hessian `∇²u` solves the Lichnerowicz heat equation, so
`□ |∇²u|² = -2 |∇³u|² + 4 Rm(∇²u, ∇²u) ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²`, while
`□ |∇u|² = -2 |∇²u|²` (`heat_parabolic_gradNormSq`). This file feeds these into the first-order
Bernstein estimate, with the weights `e^{-a t}` absorbing the reaction term where
`4 |Rm| ≤ a`.

* `hess3NormSq g f`: `|∇³ f|²`, the squared norm of the Levi-Civita derivative of the Hessian.
* `gradNormSq_hessNormSq_le`: the Kato-type inequality `|∇|∇²f|²|² ≤ 4 |∇²f|² |∇³f|²`.
* `heat_hessNormSq_cutoff_le`: for a parabolic cutoff `χ` on `[0, T]`, if `|∇u|² ≤ K²` and
  `4 |Rm| ≤ a` where `χ > 0`, then `t χ² e^{-a t} |∇²u|² ≤ K² + 9 ε K² t`. It takes the joint
  smoothness of `|∇²u|²` and the evolution inequality as hypotheses.
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry.HeatGradient RicciFlow.Analysis.Parabolic.BernsteinSupport
open scoped Manifold ContDiff Topology

noncomputable section

namespace Bamler.StdParabolic

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

open scoped Classical in
/-- `|∇³ f|²_g`: the squared norm of the Levi-Civita covariant derivative of the Hessian of `f`,
and `0` if `f` is not smooth. -/
def hess3NormSq (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) : ℝ :=
  if hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f then
    normSq0S g x 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf) x)
  else 0

theorem hess3NormSq_nonneg (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    0 ≤ hess3NormSq g f x := by
  unfold hess3NormSq
  split_ifs
  · exact normSq0S_nonneg g x 3 _
  · exact le_rfl

theorem hess3NormSq_eq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hess3NormSq g f x =
      normSq0S g x 3 (covStep g 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf) x) := by
  simp only [hess3NormSq, hf, dite_true]

end Defs

section Kato

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- `|∇²f|²` is smooth for a smooth function `f`. -/
theorem contMDiff_hessNormSq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (hessNormSq g f) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h := inner0S_contMDiff g (hessianSec (metricCov g) (metricCov_smooth g) f hf)
    (hessianSec (metricCov g) (metricCov_smooth g) f hf)
  refine h.congr fun y => ?_
  rw [hessNormSq_eq g hf y]
  rfl

omit [I.Boundaryless] in
/-- **Kato-type inequality** `|∇|∇²f|²|² ≤ 4 |∇²f|² |∇³f|²`. -/
theorem gradNormSq_hessNormSq_le (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    gradNormSq g (hessNormSq g f) x ≤ 4 * hessNormSq g f x * hess3NormSq g f x := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set Hs := hessianSec (metricCov g) (metricCov_smooth g) f hf with hHs
  have hfun : (fun y => normSq0S g y 2 (Hs y)) = hessNormSq g f := by
    funext y
    rw [hessNormSq_eq g hf y]
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (hessNormSq g f) := contMDiff_hessNormSq g hf
  have hdu : DuFieldRealizes (fun y => normSq0S g y 2 (Hs y)) (duSec (hessNormSq g f) hsm) := by
    rw [hfun]
    exact duSec_realizes _ _
  have hreal : TotalNabla0SRealizes 2 (metricCov g) Hs (covStep g 2 Hs) := by
    intro X y slots
    rw [covStep_apply]
    exact totalNabla0SFun_apply_section 2 (metricCov g) X Hs y slots
  have h := normSq0S_du_le (metricCov g) g (leviCivitaConnectionOfMetric_isMetricCompatible g)
    Hs (covStep g 2 Hs) hreal (duSec (hessNormSq g f) hsm) hdu x
  have hl : normSq0S g x 1 (duSec (hessNormSq g f) hsm x) = gradNormSq g (hessNormSq g f) x := by
    rw [duSec_apply]
    exact inner0S_differential1FormFun_eq_gradNormSq g _ x
  rw [hl, ← hess3NormSq_eq g hf x, congrFun hfun x] at h
  exact h

end Kato

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- `|∇(c f)|² = c² |∇f|²`. -/
theorem gradNormSq_const_mul (g : SmoothRiemannianMetric I M) (c : ℝ) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f x) :
    gradNormSq g (fun y => c * f y) x = c ^ 2 * gradNormSq g f x := by
  have h : gradientFun g (fun y => c * f y) x = c • gradientFun g f x :=
    gradientFun_const_smul g c hf
  change g.inner x (gradientFun g (fun y => c * f y) x) (gradientFun g (fun y => c * f y) x) = _
  rw [h, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
  change c * (c * gradNormSq g f x) = _
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- A slice of a function that is jointly smooth on `U ×ˢ univ`, `U` open, is smooth. -/
theorem contMDiff_slice_of_contMDiffOn {F : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => F p.1 p.2) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (F t) := by
  intro x
  exact (hF.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp x
    ((contMDiffAt_const (c := t)).prodMk (contMDiffAt_id (I := I)))

/-- The derivative of the weight `s ↦ e^{-a s}`. -/
theorem hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s => Real.exp (-(a * s))) (-a * Real.exp (-(a * t))) t := by
  have h := ((hasDerivAt_id' t).const_mul (-a)).exp
  have hf : (fun s => Real.exp (-(a * s))) = fun s => Real.exp (-a * s) := by
    funext s; ring_nf
  rw [hf]
  convert h using 1
  ring_nf

omit [SigmaCompactSpace M] in
/-- **Cutoff form of the interior Hessian estimate.** Let `χ` be a parabolic cutoff on the
window `[0, T]` with error `ε`, `34 ε T ≤ 1/2`, for a Ricci flow and a solution `u` of the heat
equation. Assume that `|∇²u|²` is jointly smooth at regular times and satisfies
`□ |∇²u|² ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²` on the window. If `|∇u|² ≤ K²` and `4 |Rm| ≤ a` where
`χ > 0`, then `t χ² e^{-a t} |∇²u|² ≤ K² + 9 ε K² t` on `[0, T] × M`. -/
theorem heat_hessNormSq_cutoff_le {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {T ε K a : ℝ} (cut : ParabolicCutoff (flowG S) T ε) (hT : 0 < T)
    (hreg : Icc 0 T ⊆ D.regular) {Du : RealTimeInterval} {u : ℝ → M → ℝ}
    (hu : IsHeatOn Du (flowG S) u) (hDu : Icc 0 T ⊆ Du.regular) (hK : 0 ≤ K) (ha : 0 ≤ a)
    (hsmall : 34 * ε * T ≤ 1 / 2)
    (hjoint : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => hessNormSq (S.base.metric p.1) (u p.1) p.2)
      ((D.regular ∩ Du.regular) ×ˢ univ))
    (hevol : ∀ t ∈ Icc 0 T, ∀ x,
      parabolicOperatorWithDrift (flowG S) T (fun _ y => (0 : TangentSpace I y))
          (fun s => hessNormSq (S.base.metric s) (u s)) t x ≤
        -2 * hess3NormSq (S.base.metric t) (u t) x +
          4 * curvDerivNorm 0 (S.base.metric t) x * hessNormSq (S.base.metric t) (u t) x)
    (hgradK : ∀ t ∈ Icc 0 T, ∀ x, 0 < cut.chi t x →
      gradNormSq (S.base.metric t) (u t) x ≤ K ^ 2)
    (hRm : ∀ t ∈ Icc 0 T, ∀ x, 0 < cut.chi t x →
      4 * curvDerivNorm 0 (S.base.metric t) x ≤ a) :
    ∀ t ∈ Icc 0 T, ∀ x,
      t * cut.chi t x ^ 2 * (Real.exp (-(a * t)) * hessNormSq (S.base.metric t) (u t) x) ≤
        K ^ 2 + 9 * ε * K ^ 2 * t := by
  set w : ℝ → ℝ := fun s => Real.exp (-(a * s)) with hwdef
  have hw0 (s : ℝ) : 0 < w s := Real.exp_pos _
  have hw1 (s : ℝ) (hs : 0 ≤ s) : w s ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hwsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => w p.1) := by
    have hc : ContDiff ℝ ∞ w := by
      rw [hwdef]; fun_prop
    exact hc.contMDiff.comp contMDiff_fst
  have hwd (t : ℝ) (ht : t ∈ Icc 0 T) : derivWithin w (Icc 0 T) t = -a * w t :=
    (hasDerivAt_exp_neg_mul a t).hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT) t ht)
  have hwdiff (t : ℝ) : DifferentiableWithinAt ℝ w (Icc 0 T) t :=
    (hasDerivAt_exp_neg_mul a t).differentiableAt.differentiableWithinAt
  have hwin : Icc 0 T ⊆ D.regular ∩ Du.regular := fun s hs => ⟨hreg hs, hDu hs⟩
  have hU : IsOpen (D.regular ∩ Du.regular) := D.regular_isOpen.inter Du.regular_isOpen
  have hslice (t : ℝ) (ht : t ∈ Icc 0 T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.sliceSmooth t (Du.regular_subset (hDu ht))
  have hjoint₀ := contMDiffOn_gradNormSq hS hu
  set G : ℝ → M → ℝ := fun s => gradNormSq (S.base.metric s) (u s) with hGdef
  set Hs : ℝ → M → ℝ := fun s => hessNormSq (S.base.metric s) (u s) with hHsdef
  set Ht : ℝ → M → ℝ := fun s => hess3NormSq (S.base.metric s) (u s) with hHtdef
  have hjw₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 * G p.1 p.2) ((D.regular ∩ Du.regular) ×ˢ univ) :=
    hwsm.contMDiffOn.mul hjoint₀
  have hjw₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => w p.1 * Hs p.1 p.2) ((D.regular ∩ Du.regular) ×ˢ univ) :=
    hwsm.contMDiffOn.mul hjoint
  have hGs (t : ℝ) (ht : t ∈ Icc 0 T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (G t) :=
    normGradSqFun_contMDiff _ (hslice t ht)
  have hHss (t : ℝ) (ht : t ∈ Icc 0 T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (Hs t) :=
    contMDiff_hessNormSq _ (hslice t ht)
  have hG0 (t : ℝ) (x : M) : 0 ≤ G t x := metric_inner_self_nonneg _ x _
  have hHs0 (t : ℝ) (x : M) : 0 ≤ Hs t x := hessNormSq_nonneg _ _ x
  have hHt0 (t : ℝ) (x : M) : 0 ≤ Ht t x := hess3NormSq_nonneg _ _ x
  have h := bernstein_first_order_estimate_of_support cut
    (fun s y => w s * G s y) (fun s y => w s * Hs s y) (fun s y => w s * Ht s y)
    0 K (T * K) le_rfl hK (mul_nonneg hT.le hK) le_rfl hsmall
    (fun t _ x => mul_nonneg (hw0 t).le (hG0 t x))
    (fun t _ x => mul_nonneg (hw0 t).le (hHs0 t x))
    (fun t _ x => mul_nonneg (hw0 t).le (hHt0 t x))
    (fun t ht x hx => (mul_le_of_le_one_left (hG0 t x) (hw1 t ht.1)).trans (hgradK t ht x hx))
    (hjw₀.continuousOn.mono (prod_mono hwin (subset_univ _)))
    (hjw₁.continuousOn.mono (prod_mono hwin (subset_univ _)))
    (fun t ht _ x => (differentiableAt_time_of_contMDiffOn
      (F := fun s y => w s * G s y) hU hjw₀ (hwin ht) x).differentiableWithinAt)
    (fun t ht _ x => (differentiableAt_time_of_contMDiffOn
      (F := fun s y => w s * Hs s y) hU hjw₁ (hwin ht) x).differentiableWithinAt)
    (fun t ht _ x => (contMDiff_const.mul (hGs t ht)).mdifferentiableAt (by simp))
    (fun t ht _ x => (contMDiff_const.mul (hHss t ht)).mdifferentiableAt (by simp))
    (fun t ht _ x => gradientFun_mdiffAt _ (contMDiff_const.mul (hGs t ht)) x)
    (fun t ht _ x => gradientFun_mdiffAt _ (contMDiff_const.mul (hHss t ht)) x)
    (fun t ht _ x => by
      rw [parabolic_time_mul_nhds T _ w G t x (hwdiff t)
        (differentiableAt_time_of_contMDiffOn (F := G) hU hjoint₀ (hwin ht) x
          ).differentiableWithinAt
        (Eventually.of_forall fun y => (hGs t ht).mdifferentiableAt (by simp))
        (gradientFun_mdiffAt _ (hGs t ht) x),
        hwd t ht, heat_parabolic_gradNormSq S hS hu hT ht (hreg ht) (hDu ht) x]
      have := mul_nonneg (mul_nonneg ha (hw0 t).le) (hG0 t x)
      simp only [zero_mul, add_zero]
      linarith)
    (fun t ht _ x hx => by
      rw [parabolic_time_mul_nhds T _ w Hs t x (hwdiff t)
        (differentiableAt_time_of_contMDiffOn (F := Hs) hU hjoint (hwin ht) x
          ).differentiableWithinAt
        (Eventually.of_forall fun y => (hHss t ht).mdifferentiableAt (by simp))
        (gradientFun_mdiffAt _ (hHss t ht) x), hwd t ht]
      have he := mul_le_mul_of_nonneg_left (hevol t ht x) (hw0 t).le
      have hr := mul_le_mul_of_nonneg_right (hRm t ht x hx)
        (mul_nonneg (hw0 t).le (hHs0 t x))
      simp only [mul_zero, zero_mul, add_zero]
      nlinarith)
    (fun t ht _ x => by
      change gradNormSq (S.base.metric t) (fun y => w t * G t y) x ≤ _
      rw [gradNormSq_const_mul _ _ ((hGs t ht).mdifferentiableAt (by simp))]
      have hk := gradNormSq_gradNormSq_le (S.base.metric t) (hslice t ht) x
      have := mul_le_mul_of_nonneg_left hk (sq_nonneg (w t))
      change w t ^ 2 * gradNormSq (S.base.metric t) (G t) x ≤ _
      nlinarith)
    (fun t ht _ x => by
      change gradNormSq (S.base.metric t) (fun y => w t * Hs t y) x ≤ _
      rw [gradNormSq_const_mul _ _ ((hHss t ht).mdifferentiableAt (by simp))]
      have hk := gradNormSq_hessNormSq_le (S.base.metric t) (hslice t ht) x
      have := mul_le_mul_of_nonneg_left hk (sq_nonneg (w t))
      change w t ^ 2 * gradNormSq (S.base.metric t) (Hs t) x ≤ _
      nlinarith)
  intro t ht x
  have h' := h t ht x
  simp only [mul_zero, zero_mul, add_zero, mul_one, one_mul] at h'
  exact h'

end Cutoff

section Predicates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **Joint smoothness of `|∇²u|²`** on a manifold `M` modelled by `I`: for every Ricci flow on
`M` and every solution `u` of the heat equation, `(t, x) ↦ |∇²u_t|²_{g_t}(x)` is smooth on the
times that are regular for both. -/
def HessianJointSmoothOn (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] : Prop :=
  ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
    ∀ (Du : RealTimeInterval) (u : ℝ → M → ℝ), IsHeatOn Du (flowG S) u →
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => hessNormSq (S.base.metric p.1) (u p.1) p.2)
        ((D.regular ∩ Du.regular) ×ˢ univ)

/-- **The evolution inequality of `|∇²u|²`** on a manifold `M` modelled by `I`: for every Ricci
flow on `M`, every solution `u` of the heat equation, every window `[0, T]` and every time `t` of
the window that is regular for both, `□ |∇²u|² ≤ -2 |∇³u|² + 4 |Rm| |∇²u|²` at `(t, x)`. (Under
Ricci flow `∇²u` solves the Lichnerowicz heat equation, so `□ |∇²u|² = -2 |∇³u|² +
4 Rm(∇²u, ∇²u)`.) -/
def HessianEvolutionOn (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] : Prop :=
  ∀ (D : RealTimeInterval) (S : SolutionOn (I := I) (M := M) D), IsSolutionOn S →
    ∀ (Du : RealTimeInterval) (u : ℝ → M → ℝ), IsHeatOn Du (flowG S) u →
      ∀ T t : ℝ, 0 < T → t ∈ Icc 0 T → t ∈ D.regular → t ∈ Du.regular → ∀ x : M,
        parabolicOperatorWithDrift (flowG S) T (fun _ y => (0 : TangentSpace I y))
            (fun s => hessNormSq (S.base.metric s) (u s)) t x ≤
          -2 * hess3NormSq (S.base.metric t) (u t) x +
            4 * curvDerivNorm 0 (S.base.metric t) x * hessNormSq (S.base.metric t) (u t) x

end Predicates

end Bamler.StdParabolic
