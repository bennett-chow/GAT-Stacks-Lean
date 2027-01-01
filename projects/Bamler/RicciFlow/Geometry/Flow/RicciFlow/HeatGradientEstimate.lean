/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.Bernstein.FirstOrder
import DifferentialGeometry.Analysis.Parabolic.ScalarHeat.TimeDependent
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.Basic
import DifferentialGeometry.Geometry.Curvature.Bochner.Scalar.TensorFormula
import DifferentialGeometry.Geometry.Curvature.Bochner.Tensor.Norm.Product
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Cutoff.FlowBall
import DifferentialGeometry.Geometry.Metric.Family.Regularity.DifferentialOperator
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquaredTime
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-!
# Interior gradient estimate for the heat equation under Ricci flow

Let `(g_t)` be a Ricci flow (`DifferentialGeometry.PDE.RicciFlow.IsSolutionOn`) and `u` a solution
of the heat equation `∂_t u = Δ_{g_t} u` (`DifferentialGeometry.Analysis.Parabolic.IsHeatOn` for
the Levi-Civita family `flowG S`). Under Ricci flow the Ricci terms of the Bochner formula and of
the time derivative of the metric cancel exactly:

* `□ u² = -2 |∇u|²`, and
* `□ |∇u|² = -2 |∇²u|²`,

where `□ = ∂_t - Δ_{g_t}`. Together with `|∇ u²|² = 4 u² |∇u|²` and the Kato-type inequality
`|∇|∇u|²|² ≤ 4 |∇u|² |∇²u|²` these are exactly the hypotheses of the first-order Bernstein
estimate `ParabolicCutoff.bernstein_first_order_estimate` of DifferentialGeometry with reaction
constant `c = 0`. This file proves:

* `heat_parabolic_sq` and `heat_parabolic_gradNormSq`: the two evolution identities;
* `heat_gradNormSq_cutoff_le`: for every parabolic cutoff `χ` on a window `[0, T]` and every
  bound `|u| ≤ A` on the support of `χ`, `t χ² |∇u|² ≤ A² + 9 ε A² t`;
* `heat_gradNormSq_le_of_flowMetricBall`: the local interior gradient estimate
  `|∇u|² ≤ C(n) A² / R²` on `B_{g_q}(x, R/8)`, `q ∈ [t₀ - θ(n) R²/2, t₀]`, for a solution with
  `|u| ≤ A` on the time-dependent balls `B_{g_s}(x, R)`, `s ∈ [t₀ - θ(n) R², t₀]`, of a ball with
  `|Rm| ≤ R⁻²` (`FlowMetricBall.IsRmControlled`) whose time slices are complete.

The constants depend only on the dimension `n`. The completeness of the time slices is the
hypothesis of DifferentialGeometry's distance cutoff `FlowMetricBall.shiParabolicCutoff`. The
classical statement needs only relatively compact balls.
- `heat_gradNormSq_le_of_flowMetricBall` also assumes a regular terminal time and `n ≥ 1`.
- `RicciFlow.Geometry.HeatGradient.heat_gradNormSq_le_of_compactBall` (module
  `HeatGradientCompactBall`) is a compact-ball form without completeness. In exchange it assumes
  `|∇Rm| ≤ H₁ ρ⁻³`.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `unitCutoffError` from private `shiUnitError` in
`Geometry/Flow/RicciFlow/Estimates/Shi/Derivatives/Local.lean`; `exists_heatGradientTheta` from
private `exists_shi_time` in `Geometry/Flow/RicciFlow/Estimates/Shi/Derivatives/Local.lean`.
Changes: renamed and stated publicly. (The scaling identity `shiCutoffError_eq_unitCutoffError`
generalises the statement of DG's private `shiError_eq_unit` from radius `1` to any radius, with a
new proof.)
-/

open Set Filter Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology

noncomputable section

namespace RicciFlow.Geometry.HeatGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

open scoped Classical in
/-- The squared norm `|∇²f|²_g` of the Hessian of a function, `0` if `f` is not smooth. -/
def hessNormSq (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) : ℝ :=
  if hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f then
    normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf x)
  else 0

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem hessNormSq_nonneg (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    0 ≤ hessNormSq g f x := by
  unfold hessNormSq
  split_ifs with hf
  · exact normSq0S_nonneg g x 2 _
  · exact le_rfl

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem hessNormSq_eq (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hessNormSq g f x =
      normSq0S g x 2 (hessianSec (metricCov g) (metricCov_smooth g) f hf x) := by
  simp only [hessNormSq, hf, dite_true]

end RicciFlow.Geometry.HeatGradient

namespace RicciFlow.Geometry.HeatGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- **`□ u² = -2 |∇u|²`** for a solution of the heat equation under an evolving metric, at a
regular time `t` of the solution, with the time derivative taken within a window `[0, T] ∋ t`. -/
theorem heat_parabolic_sq {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} (hu : IsHeatOn Du (flowG S) u)
    {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T) (htu : t ∈ Du.regular) (x : M) :
    parabolicOperatorWithDrift (flowG S) T (fun _ y => (0 : TangentSpace I y))
        (fun s y => u s y * u s y) t x =
      -2 * gradNormSq (S.base.metric t) (u t) x := by
  have hut : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := hu.sliceSmooth t (Du.regular_subset htu)
  have hd : HasDerivAt (fun s => u s x) (laplacianAt (flowG S) t (u t) x) t := by
    simpa only [zero_mul, add_zero] using hu.equation t htu x
  have hd2 : HasDerivAt (fun s => u s x * u s x)
      (laplacianAt (flowG S) t (u t) x * u t x + u t x * laplacianAt (flowG S) t (u t) x) t :=
    hd.mul hd
  rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
    heatOperator_eq_laplacianAt,
    hd2.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT) t ht)]
  have hdiff : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u t) y :=
    Eventually.of_forall fun y => hut.mdifferentiableAt (by simp)
  have hmul := laplacian_mul_at ((flowG S).connection t) ((flowG S).metric t) hdiff hdiff
    (gradientFun_mdiffAt _ hut x) (gradientFun_mdiffAt _ hut x)
  change _ - laplacian ((flowG S).connection t) ((flowG S).metric t)
    (fun y => u t y * u t y) x = _
  rw [hmul]
  change laplacianAt (flowG S) t (u t) x * u t x + u t x * laplacianAt (flowG S) t (u t) x -
    (u t x * laplacianAt (flowG S) t (u t) x + u t x * laplacianAt (flowG S) t (u t) x +
      2 * gradNormSq (S.base.metric t) (u t) x) = _
  ring

omit [SigmaCompactSpace M] in
/-- **`□ |∇u|² = -2 |∇²u|²`** for a solution of the heat equation under Ricci flow: the Ricci term
of the Bochner formula cancels the Ricci term of `∂_t g⁻¹ = 2 Ric`. -/
theorem heat_parabolic_gradNormSq {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {Du : RealTimeInterval} {u : ℝ → M → ℝ}
    (hu : IsHeatOn Du (flowG S) u) {T t : ℝ} (hT : 0 < T) (ht : t ∈ Icc 0 T)
    (htD : t ∈ D.regular) (htu : t ∈ Du.regular) (x : M) :
    parabolicOperatorWithDrift (flowG S) T (fun _ y => (0 : TangentSpace I y))
        (fun s => gradNormSq (S.base.metric s) (u s)) t x =
      -2 * hessNormSq (S.base.metric t) (u t) x := by
  let g := S.base.metric t
  have hut : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) := hu.sliceSmooth t (Du.regular_subset htu)
  let Lu : M → ℝ := fun y => laplacian (metricCov g) g (u t) y
  have hLu : ContMDiff I 𝓘(ℝ, ℝ) ∞ Lu := contMDiff_laplacian_leviCivita g hut
  have hswap := fixedBaseOnRegularity_of_timeDerivWithin (I := I)
    (timeSet := Du.regular) (regularSet := {t}) (u := (univ : Set M))
    (F := u) (Ft := fun _ => Lu)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl; exact htu)
    (by intro s hs; rcases mem_singleton_iff.mp hs with rfl
        exact Du.regular_isOpen.mem_nhds htu)
    (by
      intro s hs y _
      rcases mem_singleton_iff.mp hs with rfl
      exact (hu.jointSmooth.contMDiffAt
        ((Du.regular_isOpen.prod isOpen_univ).mem_nhds ⟨htu, mem_univ y⟩)).of_le
          (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
    (fun s hs y _ => (hu.sliceSmooth s (Du.regular_subset hs)).mdifferentiableAt (by simp))
    (fun _ _ y _ => hLu.mdifferentiableAt (by simp))
    (by
      intro s hs y
      rcases mem_singleton_iff.mp hs with rfl
      have h := hu.equation s htu y
      simp only [zero_mul, add_zero] at h
      exact h.hasDerivWithinAt)
  have hdf (v : TangentSpace I x) :
      HasDerivAt (fun s => mvfderiv (I := I) (u s) x v) (mvfderiv (I := I) Lu x v) t :=
    (hswap t (mem_singleton t) x (mem_univ x) v).hasDerivAt (Du.regular_isOpen.mem_nhds htu)
  have hslots (v w : TangentSpace I x) :
      (fun a : Fin 2 => if a = 0 then v else w) = vec2 v w := rfl
  have hnorm := normGradSq_time (x := x) (t := t) S.base.metric u Lu (S.ricciAt t x)
    (fun v w => by
      simpa only [hslots, SolutionOn.family_metric] using metricDerivAt S hS ⟨t, htD⟩ x v w)
    hdf
  have hbochner := laplacian_gradient_norm_sq_eq g hut x
  have hnorm' : HasDerivAt (fun s => gradNormSq (S.base.metric s) (u s) x)
      (2 * S.ricciAt t x (fun a : Fin 2 => if a = 0 then gradientFun g (u t) x
          else gradientFun g (u t) x) +
        2 * g.inner x (gradientFun g Lu x) (gradientFun g (u t) x)) t := hnorm
  rw [parabolicOperatorWithDrift_eq, heatOperatorWithDrift_zero_drift,
    heatOperator_eq_laplacianAt,
    hnorm'.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hT) t ht), hessNormSq_eq g hut x]
  change _ - laplacian (metricCov g) g
    (fun y => g.inner y (gradientFun g (u t) y) (gradientFun g (u t) y)) x = _
  rw [hbochner]
  change 2 * metricRicciAt g x (vec2 (gradientFun g (u t) x) (gradientFun g (u t) x)) +
      2 * g.inner x (gradientFun g Lu x) (gradientFun g (u t) x) - _ = _
  rw [g.symm x (gradientFun g Lu x)]
  ring

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- `|∇ u²|² = 4 u² |∇u|²`. -/
theorem gradNormSq_mul_self (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    gradNormSq g (fun y => f y * f y) x = 4 * (f x * f x) * gradNormSq g f x := by
  have h := gradientFun_mul_self g (hf.mdifferentiableAt (by simp) (x := x))
  change g.inner x (gradientFun g (fun y => f y * f y) x)
    (gradientFun g (fun y => f y * f y) x) = _
  rw [h, map_smul, map_smul, smul_apply, smul_eq_mul,
    smul_eq_mul]
  change 2 * f x * (2 * f x * gradNormSq g f x) = _
  ring

omit [SigmaCompactSpace M] in
/-- **Kato-type inequality** `|∇|∇f|²|² ≤ 4 |∇f|² |∇²f|²`. -/
theorem gradNormSq_gradNormSq_le (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    gradNormSq g (gradNormSq g f) x ≤ 4 * gradNormSq g f x * hessNormSq g f x := by
  have hfun : (fun y => normSq0S g y 1 (duSec f hf y)) = gradNormSq g f := by
    funext y
    rw [duSec_apply]
    exact inner0S_differential1FormFun_eq_gradNormSq g f y
  have hsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ (gradNormSq g f) := normGradSqFun_contMDiff g hf
  have hdu : DuFieldRealizes (fun y => normSq0S g y 1 (duSec f hf y))
      (duSec (gradNormSq g f) hsm) := by
    rw [hfun]
    exact duSec_realizes _ _
  have h := normSq0S_du_le (metricCov g) g (leviCivitaConnectionOfMetric_isMetricCompatible g)
    (duSec f hf) (hessianSec (metricCov g) (metricCov_smooth g) f hf)
    (totalNabla0S_realizes 1 _ _ _) (duSec (gradNormSq g f) hsm) hdu x
  have hl : normSq0S g x 1 (duSec (gradNormSq g f) hsm x) = gradNormSq g (gradNormSq g f) x := by
    rw [duSec_apply]
    exact inner0S_differential1FormFun_eq_gradNormSq g _ x
  have hr : normSq0S g x 1 (duSec f hf x) = gradNormSq g f x := congrFun hfun x
  rw [hl, hr, ← hessNormSq_eq g hf x] at h
  exact h

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] in
/-- A function that is jointly smooth on `U ×ˢ univ`, `U` open, is differentiable in time at
every time of `U`. -/
theorem differentiableAt_time_of_contMDiffOn {F : ℝ → M → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hF : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × M => F p.1 p.2) (U ×ˢ univ))
    {t : ℝ} (ht : t ∈ U) (x : M) : DifferentiableAt ℝ (fun s => F s x) t := by
  have h := (hF.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)).comp t
    ((contMDiffAt_id (I := 𝓘(ℝ, ℝ))).prodMk (contMDiffAt_const (c := x)))
  exact mdifferentiableAt_iff_differentiableAt.mp (h.mdifferentiableAt (by simp))

omit [I.Boundaryless] [SigmaCompactSpace M] in
/-- Joint smoothness of `|∇u|²_{g(t)}` on the regular times of both the flow and the solution. -/
theorem contMDiffOn_gradNormSq {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {Du : RealTimeInterval} {u : ℝ → M → ℝ}
    (hu : IsHeatOn Du (flowG S) u) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => gradNormSq (S.base.metric p.1) (u p.1) p.2)
      ((D.regular ∩ Du.regular) ×ˢ univ) :=
  gradSq_joint S.base.metric (D.regular_isOpen.inter Du.regular_isOpen)
    (fun x₀ i j => hS.smoothMetric.chartGramMatrix_contDiffOn (G := S.family)
      inter_subset_left x₀ i j) u
    (hu.jointSmooth.mono (prod_mono inter_subset_right subset_rfl))

omit [SigmaCompactSpace M] in
/-- **Cutoff form of the interior gradient estimate.** For a Ricci flow, a solution `u` of the
heat equation, a parabolic cutoff `χ` on the window `[0, T]` with error `ε`, `34 ε T ≤ 1/2`,
and `|u| ≤ A` where `χ > 0`: `t χ² |∇u|² ≤ A² + 9 ε A² t` on `[0, T] × M`. -/
theorem heat_gradNormSq_cutoff_le {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hS : IsSolutionOn S) {T ε A : ℝ} (cut : ParabolicCutoff (flowG S) T ε) (hT : 0 < T)
    (hreg : Icc 0 T ⊆ D.regular) {Du : RealTimeInterval} {u : ℝ → M → ℝ}
    (hu : IsHeatOn Du (flowG S) u) (hDu : Icc 0 T ⊆ Du.regular) (hA : 0 ≤ A)
    (hsmall : 34 * ε * T ≤ 1 / 2)
    (huA : ∀ t ∈ Icc 0 T, ∀ x, 0 < cut.chi t x → |u t x| ≤ A) :
    ∀ t ∈ Icc 0 T, ∀ x,
      t * cut.chi t x ^ 2 * gradNormSq (S.base.metric t) (u t) x ≤
        A ^ 2 + 9 * ε * A ^ 2 * t := by
  have hwin : Icc 0 T ⊆ D.regular ∩ Du.regular := fun s hs => ⟨hreg hs, hDu hs⟩
  have hU : IsOpen (D.regular ∩ Du.regular) := D.regular_isOpen.inter Du.regular_isOpen
  have hslice (t : ℝ) (ht : t ∈ Icc 0 T) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (u t) :=
    hu.sliceSmooth t (Du.regular_subset (hDu ht))
  have hjoint₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => u p.1 p.2 * u p.1 p.2) ((D.regular ∩ Du.regular) ×ˢ univ) :=
    (hu.jointSmooth.mono (prod_mono inter_subset_right subset_rfl)).mul
      (hu.jointSmooth.mono (prod_mono inter_subset_right subset_rfl))
  have hjoint₁ := contMDiffOn_gradNormSq hS hu
  have h := cut.bernstein_first_order_estimate (fun s y => u s y * u s y)
    (fun s => gradNormSq (S.base.metric s) (u s)) (fun s => hessNormSq (S.base.metric s) (u s))
    0 A (T * A) le_rfl hA (mul_nonneg hT.le hA) le_rfl hsmall
    (fun t _ x => mul_self_nonneg (u t x))
    (fun t _ x => metric_inner_self_nonneg _ x _)
    (fun t _ x => hessNormSq_nonneg _ _ x)
    (fun t ht x hx => by
      have h := huA t ht x hx
      rw [← sq, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2)
    (hjoint₀.continuousOn.mono (prod_mono hwin (subset_univ _)))
    (hjoint₁.continuousOn.mono (prod_mono hwin (subset_univ _)))
    (fun t ht _ x => (differentiableAt_time_of_contMDiffOn
      (F := fun s y => u s y * u s y) hU hjoint₀ (hwin ht) x).differentiableWithinAt)
    (fun t ht _ x => (differentiableAt_time_of_contMDiffOn
      (F := fun s => gradNormSq (S.base.metric s) (u s)) hU hjoint₁ (hwin ht) x
      ).differentiableWithinAt)
    (fun t ht _ x => ((hslice t ht).mul (hslice t ht)).mdifferentiableAt (by simp))
    (fun t ht _ x => (normGradSqFun_contMDiff _ (hslice t ht)).mdifferentiableAt (by simp))
    (fun t ht _ x => gradientFun_mdiffAt _ ((hslice t ht).mul (hslice t ht)) x)
    (fun t ht _ x => gradientFun_mdiffAt _ (normGradSqFun_contMDiff _ (hslice t ht)) x)
    (fun t ht _ x => by
      rw [heat_parabolic_sq S hu hT ht (hDu ht) x]
      simp only [zero_mul, add_zero, le_refl])
    (fun t ht _ x => by
      rw [heat_parabolic_gradNormSq S hS hu hT ht (hreg ht) (hDu ht) x]
      simp only [mul_zero, zero_mul, add_zero, le_refl])
    (fun t ht _ x => (gradNormSq_mul_self _ (hslice t ht) x).le)
    (fun t ht _ x => gradNormSq_gradNormSq_le _ (hslice t ht) x)
  intro t ht x
  have h' := h t ht x
  simp only [mul_zero, zero_mul, add_zero, mul_one, one_mul] at h'
  exact h'

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- A solution of the heat equation, shifted in time, solves the heat equation of the shifted
flow. -/
theorem isHeatOn_timeShift {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} (hu : IsHeatOn Du (flowG S) u) (a : ℝ) :
    IsHeatOn (Du.timeShift a) (flowG (S.timeShift a)) (fun s y => u (s + a) y) where
  jointSmooth := by
    have hφ : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (fun p : ℝ × M => (p.1 + a, p.2)) :=
      ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
    exact hu.jointSmooth.comp hφ.contMDiffOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  jointCont := by
    have hφ : Continuous (fun p : ℝ × M => (p.1 + a, p.2)) := by fun_prop
    exact hu.jointCont.comp hφ.continuousOn (fun p hp => ⟨hp.1, mem_univ _⟩)
  sliceSmooth t ht := hu.sliceSmooth (t + a) ht
  equation t ht x := by
    have h := (hu.equation (t + a) ht x).comp_add_const t a
    simp only [zero_mul, add_zero] at h ⊢
    exact h

/-- The error of the unit-radius Shi cutoff on the window `[0, θ]` (DifferentialGeometry's
`FlowMetricBall.shiCutoffError` at radius `1`). -/
def unitCutoffError (d : ℕ) (θ : ℝ) : ℝ :=
  let dR : ℝ := d
  let Λ : ℝ := dR ^ 2
  let a : ℝ := 4
  let U : ℝ := Real.exp (Λ * θ)
  let Csq := Classical.choose DifferentialGeometry.Analysis.CutoffProfile.exists_deriv_sq
  let Cη := Classical.choose DifferentialGeometry.Analysis.CutoffProfile.exists_deriv_bounds
  Csq * a ^ 2 * U ^ 2 + Cη * (2 * (dR - 1) * a ^ 2 * U ^ 2 +
    a * U * Real.sqrt ((dR - 1) * Λ) + a ^ 2 * U ^ 2)

theorem continuous_unitCutoffError (d : ℕ) : Continuous (unitCutoffError d) := by
  unfold unitCutoffError
  fun_prop

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- The cutoff error scales like `R⁻²` on the window `[0, θ R²]`. -/
theorem shiCutoffError_eq_unitCutoffError {D : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) D} {time : D.FlowTime}
    (B : Perelman.FlowMetricBall S time) (θ : ℝ) :
    Perelman.FlowMetricBall.shiCutoffError B (θ * B.radius ^ 2) =
      unitCutoffError (Module.finrank ℝ E) θ / B.radius ^ 2 := by
  have hR := B.radius_pos
  have hexp : (Module.finrank ℝ E : ℝ) ^ 2 / B.radius ^ 2 * (θ * B.radius ^ 2) =
      (Module.finrank ℝ E : ℝ) ^ 2 * θ := by
    field_simp
  have hsqrt : Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) *
      ((Module.finrank ℝ E : ℝ) ^ 2 / B.radius ^ 2)) =
      Real.sqrt (((Module.finrank ℝ E : ℝ) - 1) * (Module.finrank ℝ E : ℝ) ^ 2) / B.radius := by
    rw [mul_div_assoc', Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hR.le]
  simp only [Perelman.FlowMetricBall.shiCutoffError, unitCutoffError, hexp, hsqrt]
  field_simp

theorem exists_heatGradientTheta (d : ℕ) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.exp (2 * (d : ℝ) ^ 2 * θ) < 2 ∧
      34 * unitCutoffError d θ * θ ≤ 1 / 2 := by
  have hs : ContinuousAt (fun T : ℝ => Real.exp (2 * (d : ℝ) ^ 2 * T)) 0 := by fun_prop
  have he : ContinuousAt (fun T : ℝ => 34 * unitCutoffError d T * T) 0 :=
    (continuousAt_const.mul (continuous_unitCutoffError d).continuousAt).mul continuousAt_id
  have hg := (hs.eventually_lt_const (show Real.exp (2 * (d : ℝ) ^ 2 * 0) < 2 by norm_num)).and
    (he.eventually_lt_const (show 34 * unitCutoffError d 0 * 0 < (1 / 2 : ℝ) by norm_num))
  have hne := (hg.filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num))
  obtain ⟨θ, ⟨hshort, hsmall⟩, hθ⟩ := hne.exists
  exact ⟨θ, hθ.1, hθ.2, hshort, hsmall.le⟩

/-- The window fraction `θ(n) ∈ (0, 1)` of the local gradient estimate in dimension `n`. -/
def heatGradientTheta (d : ℕ) : ℝ := Classical.choose (exists_heatGradientTheta d)

theorem heatGradientTheta_spec (d : ℕ) :
    0 < heatGradientTheta d ∧ heatGradientTheta d < 1 ∧
      Real.exp (2 * (d : ℝ) ^ 2 * heatGradientTheta d) < 2 ∧
      34 * unitCutoffError d (heatGradientTheta d) * heatGradientTheta d ≤ 1 / 2 :=
  Classical.choose_spec (exists_heatGradientTheta d)

/-- The constant `C(n) = 3 / θ(n)` of the local gradient estimate `R² |∇u|² ≤ C(n) A²`. -/
def heatGradientConst (d : ℕ) : ℝ := 3 / heatGradientTheta d

theorem heatGradientConst_pos (d : ℕ) : 0 < heatGradientConst d :=
  div_pos (by norm_num) (heatGradientTheta_spec d).1

/-- **Local interior gradient estimate for the heat equation under Ricci flow.**

Let `B` be a ball of radius `R` centred at `x₀` at time `t₀` of a Ricci flow with
`|Rm| ≤ R⁻²` on the time-dependent balls `B_{g_s}(x₀, R)`, `s ∈ [t₀ - R², t₀]`
(`FlowMetricBall.IsRmControlled`), whose times `(t₀ - R², t₀]` are interior times of the flow and
whose time slices on the window `[t₀ - θ R², t₀]` are complete, `θ = heatGradientTheta n`. Let
`u` solve the heat equation at the times `(t₀ - R², t₀]` with `|u| ≤ A` on the balls
`B_{g_s}(x₀, R)`, `s ∈ [t₀ - θ R², t₀]`. Then `R² |∇u|² ≤ C(n) A²` on `B_{g_q}(x₀, R/8)` for
`q ∈ [t₀ - θ R²/2, t₀]`, with `C(n) = heatGradientConst n`. -/
theorem heat_gradNormSq_le_of_flowMetricBall [NeZero (Module.finrank ℝ E)]
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} (hS : IsSolutionOn S)
    {time : D.FlowTime} (B : Perelman.FlowMetricBall S time) (hB : B.IsRmControlled)
    (hreg : Ioc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ D.regular)
    (hcomplete : ∀ q ∈ Icc ((time : ℝ) - heatGradientTheta (Module.finrank ℝ E) * B.radius ^ 2)
      (time : ℝ), RiemannianMetricComplete (S.base.metric q))
    {Du : RealTimeInterval} {u : ℝ → M → ℝ} (hu : IsHeatOn Du (flowG S) u)
    (hDu : Ioc ((time : ℝ) - B.radius ^ 2) (time : ℝ) ⊆ Du.regular) {A : ℝ} (hA : 0 ≤ A)
    (huA : ∀ s ∈ Icc ((time : ℝ) - heatGradientTheta (Module.finrank ℝ E) * B.radius ^ 2)
      (time : ℝ),
      ∀ y ∈ B.setAt s, |u s y| ≤ A)
    {q : ℝ}
    (hq : q ∈ Icc ((time : ℝ) - heatGradientTheta (Module.finrank ℝ E) * B.radius ^ 2 / 2)
      (time : ℝ))
    {y : M} (hy : riemannianEDistOf (S.base.metric q) B.center y < ENNReal.ofReal (B.radius / 8)) :
    B.radius ^ 2 * gradNormSq (S.base.metric q) (u q) y ≤
      heatGradientConst (Module.finrank ℝ E) * A ^ 2 := by
  classical
  set n := Module.finrank ℝ E with hn
  obtain ⟨hθ, hθ1, hshort, hsmall⟩ := heatGradientTheta_spec n
  set θ := heatGradientTheta n with hθdef
  set R := B.radius with hRdef
  have hR : 0 < R := B.radius_pos
  set T := θ * R ^ 2 with hTdef
  have hT : 0 < T := mul_pos hθ (pow_pos hR 2)
  have hTR : T < R ^ 2 := by
    have := pow_pos hR 2
    rw [hTdef]; nlinarith
  set a := (time : ℝ) - T with hadef
  -- the shifted flow, solution and ball
  let St := S.timeShift a
  have hSt : IsSolutionOn St := isSolutionOn_timeShift hS a
  have hmet (s : ℝ) : St.base.metric s = S.base.metric (s + a) := rfl
  let ut : ℝ → M → ℝ := fun s y => u (s + a) y
  have hut : IsHeatOn (Du.timeShift a) (flowG St) ut := isHeatOn_timeShift hu a
  have htimeT : T ∈ (D.timeShift a).carrier := by
    change T + a ∈ D.carrier
    rw [hadef, add_sub_cancel]
    exact time.2
  let Bt : Perelman.FlowMetricBall St ⟨T, htimeT⟩ :=
    { center := B.center, radius := R, radius_pos := hR }
  have hwin (s : ℝ) (hs : s ∈ Icc 0 T) : s + a ∈ Ioc ((time : ℝ) - R ^ 2) time := by
    rw [hadef]
    constructor <;> linarith [hs.1, hs.2]
  have hBt : Bt.IsRmControlled := by
    constructor
    · intro s hs
      change s + a ∈ D.carrier
      apply hB.1
      change s ∈ Icc (T - R ^ 2) T at hs
      rw [hadef]
      constructor <;> linarith [hs.1, hs.2]
    · intro s hs z hz
      change s ∈ Icc (T - R ^ 2) T at hs
      exact hB.2 (s + a) (by rw [hadef]; constructor <;> linarith [hs.1, hs.2]) z hz
  have hregt : Ioc 0 T ⊆ (D.timeShift a).regular := fun s hs =>
    hreg (hwin s ⟨hs.1.le, hs.2⟩)
  have hTB : Icc 0 T ⊆ Icc (((⟨T, htimeT⟩ : (D.timeShift a).FlowTime) : ℝ) - Bt.radius ^ 2)
      ((⟨T, htimeT⟩ : (D.timeShift a).FlowTime) : ℝ) := by
    intro s hs
    change s ∈ Icc (T - R ^ 2) T
    constructor <;> linarith [hs.1, hs.2]
  have hcompt : ∀ s ∈ Icc 0 T, RiemannianMetricComplete (St.base.metric s) := by
    intro s hs
    rw [hmet]
    apply hcomplete
    rw [hadef]
    constructor <;> linarith [hs.1, hs.2]
  have hshortt : Real.exp (2 * ((n : ℝ) ^ 2 / Bt.radius ^ 2) * T) < 2 := by
    have : 2 * ((n : ℝ) ^ 2 / R ^ 2) * T = 2 * (n : ℝ) ^ 2 * θ := by
      rw [hTdef]; field_simp
    change Real.exp (2 * ((n : ℝ) ^ 2 / R ^ 2) * T) < 2
    rw [this]
    exact hshort
  let cut := Perelman.FlowMetricBall.shiParabolicCutoff hSt Bt hBt hT.le hregt hTB hcompt
    hshortt
  have hε : Perelman.FlowMetricBall.shiCutoffError Bt T = unitCutoffError n θ / R ^ 2 :=
    shiCutoffError_eq_unitCutoffError Bt θ
  have hεT : Perelman.FlowMetricBall.shiCutoffError Bt T * T = unitCutoffError n θ * θ := by
    rw [hε, hTdef]; field_simp
  have hsmallt : 34 * Perelman.FlowMetricBall.shiCutoffError Bt T * T ≤ 1 / 2 := by
    rw [mul_assoc, hεT, ← mul_assoc]; exact hsmall
  have hε0 : 0 ≤ Perelman.FlowMetricBall.shiCutoffError Bt T :=
    Perelman.FlowMetricBall.shiCutoffError_nonneg Bt T
  have hregI : Icc 0 T ⊆ (D.timeShift a).regular := fun s hs => hreg (hwin s hs)
  have hDuI : Icc 0 T ⊆ (Du.timeShift a).regular := fun s hs => hDu (hwin s hs)
  have huAt : ∀ s ∈ Icc 0 T, ∀ z, 0 < cut.chi s z → |ut s z| ≤ A := by
    intro s hs z hz
    have hd := Perelman.FlowMetricBall.riemannianEDistOf_lt_of_shiCutoff_pos Bt hs.1 hz
    apply huA (s + a) (by rw [hadef]; constructor <;> linarith [hs.1, hs.2]) z
    exact hd.trans ((ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith))
  have hcore := heat_gradNormSq_cutoff_le hSt cut hT hregI hut hDuI hA hsmallt huAt
  -- evaluate at the shifted time of `q`
  set s := q - a with hsdef
  have hsq : s + a = q := by rw [hsdef]; ring
  have hs : s ∈ Icc (T / 2) T := by
    rw [hsdef, hadef]
    constructor <;> linarith [hq.1, hq.2]
  have hs0 : s ∈ Icc 0 T := ⟨by linarith [hs.1], hs.2⟩
  have hmetq : St.base.metric s = S.base.metric q := by rw [hmet, hsq]
  have hchi : cut.chi s y = 1 := by
    apply Perelman.FlowMetricBall.shiCutoff_eq_one_of_riemannianEDistOf_le
    change riemannianEDistOf (St.base.metric s) B.center y ≤ _
    rw [hmetq]
    apply hy.le.trans
    apply ENNReal.ofReal_le_ofReal
    have hexp : Real.exp ((n : ℝ) ^ 2 / R ^ 2 * s) < 2 := by
      have harg : (n : ℝ) ^ 2 / R ^ 2 * s ≤ 2 * (n : ℝ) ^ 2 * θ := by
        have h1 : (n : ℝ) ^ 2 / R ^ 2 * s ≤ (n : ℝ) ^ 2 / R ^ 2 * T :=
          mul_le_mul_of_nonneg_left hs.2 (by positivity)
        have h2 : (n : ℝ) ^ 2 / R ^ 2 * T = (n : ℝ) ^ 2 * θ := by
          rw [hTdef]; field_simp
        nlinarith [sq_nonneg (n : ℝ)]
      exact (Real.exp_le_exp.mpr harg).trans_lt hshort
    change R / 8 ≤ R / (4 * Real.exp ((n : ℝ) ^ 2 / R ^ 2 * s))
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hp := hcore s hs0 y
  rw [hchi] at hp
  change s * 1 ^ 2 * gradNormSq (St.base.metric s) (u (s + a)) y ≤ _ at hp
  rw [hmetq, hsq] at hp
  set G := gradNormSq (S.base.metric q) (u q) y with hG
  have hG0 : 0 ≤ G := metric_inner_self_nonneg _ y _
  set ε := Perelman.FlowMetricBall.shiCutoffError Bt T
  have hεT' : ε * T ≤ 1 / 68 := by
    have : 34 * (ε * T) ≤ 1 / 2 := by rw [← mul_assoc]; exact hsmallt
    linarith
  -- `T G ≤ 2 s G ≤ 2 A² + 18 ε A² s ≤ 3 A²`
  have hTG : T * G ≤ 3 * A ^ 2 := by
    have h1 : T * G ≤ 2 * (s * G) := by nlinarith [hs.1]
    have h2 : s * G ≤ A ^ 2 + 9 * ε * A ^ 2 * s := by simpa using hp
    have h3 : ε * A ^ 2 * s ≤ ε * A ^ 2 * T :=
      mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hε0 (sq_nonneg A))
    have h4 : ε * A ^ 2 * T ≤ A ^ 2 / 68 := by
      have := mul_le_mul_of_nonneg_left hεT' (sq_nonneg A)
      nlinarith
    nlinarith
  have hfin : R ^ 2 * G ≤ 3 / θ * A ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hθ]
    have : T * G = θ * R ^ 2 * G := by rw [hTdef]
    nlinarith
  simpa only [heatGradientConst] using hfin

end RicciFlow.Geometry.HeatGradient
