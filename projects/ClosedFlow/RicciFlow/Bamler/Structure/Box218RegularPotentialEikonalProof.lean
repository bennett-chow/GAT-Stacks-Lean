/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218RegularConeCosineLawSplit
import RicciFlow.Geometry.Operator.Gradient.Hessian
import DifferentialGeometry.Geometry.Collapse.DistanceSmoothing.Boundary.LipschitzDerivativeBDFB
import DifferentialGeometry.Geometry.Coordinates.Calculus.FixedBaseDerivative
import DifferentialGeometry.Geometry.Metric.Evaluation
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! # Box 2.18, (Cl-1) `Box218RegularPotentialEikonalStatement`: `|∇f|² = f - c` on `ℛ_X`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, behind l.770. For a singular space `X`
with regular part `(ℛ_X, g_X)`, `∇²f = g_X / 2` and `f = c + d(x₀, ·)² / 4` on `ℛ_X`, we prove
`g_X(∇f, ∇f) = f - c` on `ℛ_X` (`box218RegularPotentialEikonal`).

*Proof.* (a) `d|∇f|² = 2 ∇²f(·, ∇f) = g(·, ∇f) = df` (metric compatibility of Levi-Civita,
`mvfderiv_inner_gradientFun_self_eq_two_hessFun`), so `|∇f|² - f` is locally constant
(`isLocallyConstant_inner_gradientFun_sub_of_hessFun_eq_half`). (b) Clause 3 (`edist_eq`) makes
`riemannianEDistOf g a b = d(ι a, ι b) < ∞`, so a path joins any two points of `ℛ_X` and
`|∇f|² - f` is constant (`eq_of_isLocallyConstant_of_riemannianEDistOf_ne_top`). (c) Upper
bound at each point: near `a`, `f` is `(ρ(a) + ε)/2`-Lipschitz for `d_g` (`ρ = d(x₀, ι ·)`,
`f = c + ρ²/4`, `ρ` is `1`-Lipschitz for `d = d_g`), so `|∇f|²(a) = df(∇f) ≤ (ρ(a)/2)|∇f|(a)`,
i.e. `|∇f|²(a) ≤ ρ(a)²/4 = f(a) - c` (`abs_mvfderiv_le_of_lipschitz_riemannianEDistOf_BDFB`).
(d) Lower bound: `|∇f|²(a) - f(a) = |∇f|²(b) - f(b) ≥ -c - ρ(b)²/4` for every `b`, and
`ρ(b)` is arbitrarily small (`DenseRange ι`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **`d|∇f|² = 2 ∇²f(·, ∇f)`**, with the chart Hessian `hessFun` (metric compatibility of the
Levi-Civita connection). -/
theorem mvfderiv_inner_gradientFun_self_eq_two_hessFun (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (v : TangentSpace I x) :
    mvfderiv I (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) x v =
      2 * hessFun g f x v (gradientFun g f x) := by
  rw [hessFun_eq_cov_grad g hf]
  have h := IsMetricCompatible.mvfderiv_inner
    (leviCivitaConnectionOfMetric_isMetricCompatible g) v
    (gradientFun_mdiffAt g hf x) (gradientFun_mdiffAt g hf x)
  rw [g.symm x (gradientFun g f x)] at h
  simp_rw [← gradient_eq_gradFun]
  simpa only [two_mul, LeviCivita_eq_leviCivitaConnectionOfMetric] using h

/-- **`∇²f = g/2` ⇒ `|∇f|² - f` is locally constant.** -/
theorem isLocallyConstant_inner_gradientFun_sub_of_hessFun_eq_half
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (hhess : ∀ (y : M) (v w : TangentSpace I y), hessFun g f y v w = (1 / 2) * g.inner y v w) :
    IsLocallyConstant (fun y => g.inner y (gradientFun g f y) (gradientFun g f y) - f y) := by
  let V : ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    ⟨fun y => gradientFun g f y, gradientFun_smooth g hf⟩
  have hN : ContMDiff I 𝓘(ℝ) ∞ (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) :=
    DifferentialGeometry.Geometry.Metric.contMDiff_metric_inner g V V
  have hNd : MDifferentiable I 𝓘(ℝ, ℝ)
      (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) :=
    hN.mdifferentiable (by simp)
  have hfd : MDifferentiable I 𝓘(ℝ, ℝ) f := hf.mdifferentiable (by simp)
  refine isLocallyConstant_of_mfderiv_eq_zero (hNd.sub hfd) (fun x => ?_)
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := mvfderiv_inner_gradientFun_self_eq_two_hessFun g hf x v
  have h2 := inner_gradientFun g f x v
  rw [hhess] at h1
  change mfderiv I 𝓘(ℝ, ℝ)
      ((fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) - f) x v = 0
  refine (DFunLike.congr_fun (mfderiv_sub (hNd x) (hfd x)) v).trans ?_
  change mvfderiv I (fun y => g.inner y (gradientFun g f y) (gradientFun g f y)) x v -
    mvfderiv I f x v = 0
  rw [h1, ← h2, g.symm x v]
  ring

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] in
/-- **A locally constant function takes equal values at points of finite `g`-distance.** -/
theorem eq_of_isLocallyConstant_of_riemannianEDistOf_ne_top {α : Type*}
    (g : SmoothRiemannianMetric I M) {h : M → α} (hh : IsLocallyConstant h) {a b : M}
    (hab : riemannianEDistOf g a b ≠ ⊤) : h a = h b := by
  by_contra hne
  apply hab
  rw [edistOf_iInf]
  refine iInf_eq_top.2 fun γ => absurd ?_ hne
  have hc := (hh.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace 0 1
  simpa only [Function.comp_apply, Path.source, Path.target] using hc

end Generic

/-- **(Cl-1) The eikonal identity `|∇f|² = f - c` on `ℛ_X`.** -/
theorem box218RegularPotentialEikonal : Box218RegularPotentialEikonalStatement := by
  intro n _ X _ reg f x₀ c hhess hf a
  have hfs : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (f : reg.R → ℝ) := f.contMDiff
  have hG0 : ∀ y : reg.R, 0 ≤ reg.g.inner y (gradientFun (I := 𝓡 n) reg.g f y)
      (gradientFun (I := 𝓡 n) reg.g f y) := fun y => metric_inner_self_nonneg reg.g y _
  -- (a), (b): `|∇f|² - f` is constant on `ℛ_X`.
  have hloc := isLocallyConstant_inner_gradientFun_sub_of_hessFun_eq_half reg.g hfs hhess
  have hconst : ∀ b : reg.R,
      reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a) (gradientFun (I := 𝓡 n) reg.g f a) -
          f a =
        reg.g.inner b (gradientFun (I := 𝓡 n) reg.g f b)
          (gradientFun (I := 𝓡 n) reg.g f b) - f b := fun b =>
    eq_of_isLocallyConstant_of_riemannianEDistOf_ne_top reg.g hloc
      (by rw [← reg.singular.edist_eq]; exact edist_ne_top _ _)
  -- (c) the upper bound at `a`, from the local Lipschitz bound of `f` for `d_g`.
  have : LocallyCompactSpace reg.R :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) reg.R
  have hι : Continuous reg.ι := reg.singular.isOpenEmbedding.continuous
  have hρc : Continuous fun y : reg.R => dist x₀ (reg.ι y) := continuous_const.dist hι
  have key : ∀ ε : ℝ, 0 < ε →
      reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a) (gradientFun (I := 𝓡 n) reg.g f a) ≤
        (dist x₀ (reg.ι a) + ε) / 2 * Real.sqrt (reg.g.inner a
          (gradientFun (I := 𝓡 n) reg.g f a) (gradientFun (I := 𝓡 n) reg.g f a)) := by
    intro ε hε
    have hU : {y : reg.R | dist x₀ (reg.ι y) < dist x₀ (reg.ι a) + ε} ∈ 𝓝 a :=
      (isOpen_lt hρc continuous_const).mem_nhds
        (show dist x₀ (reg.ι a) < dist x₀ (reg.ι a) + ε by linarith)
    have hb := Collapse.abs_mvfderiv_le_of_lipschitz_riemannianEDistOf_BDFB reg.g
      (f := (f : reg.R → ℝ)) (p := a) (hfs.contMDiffAt.of_le (by simp))
      (L := (dist x₀ (reg.ι a) + ε) / 2) (by positivity) hU ?_
      (gradientFun (I := 𝓡 n) reg.g f a)
    · rw [← inner_gradientFun] at hb
      exact (le_abs_self _).trans hb
    · intro x hx y hy
      change dist x₀ (reg.ι x) < dist x₀ (reg.ι a) + ε at hx
      change dist x₀ (reg.ι y) < dist x₀ (reg.ι a) + ε at hy
      rw [← reg.singular.edist_eq x y, edist_dist, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have t1 := dist_triangle x₀ (reg.ι y) (reg.ι x)
      have t2 := dist_triangle x₀ (reg.ι x) (reg.ι y)
      have t3 := dist_comm (reg.ι x) (reg.ι y)
      have h1 : |dist x₀ (reg.ι x) - dist x₀ (reg.ι y)| ≤ dist (reg.ι x) (reg.ι y) :=
        abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
      have hx0 := dist_nonneg (x := x₀) (y := reg.ι x)
      have hy0 := dist_nonneg (x := x₀) (y := reg.ι y)
      have e : f x - f y = (dist x₀ (reg.ι x) - dist x₀ (reg.ι y)) *
          ((dist x₀ (reg.ι x) + dist x₀ (reg.ι y)) / 4) := by
        rw [hf x, hf y]; ring
      rw [e, abs_mul, abs_of_nonneg (a := (dist x₀ (reg.ι x) + dist x₀ (reg.ι y)) / 4)
        (by positivity)]
      calc |dist x₀ (reg.ι x) - dist x₀ (reg.ι y)| *
            ((dist x₀ (reg.ι x) + dist x₀ (reg.ι y)) / 4)
          ≤ dist (reg.ι x) (reg.ι y) * ((dist x₀ (reg.ι x) + dist x₀ (reg.ι y)) / 4) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ dist (reg.ι x) (reg.ι y) * ((dist x₀ (reg.ι a) + ε) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) dist_nonneg
        _ = (dist x₀ (reg.ι a) + ε) / 2 * dist (reg.ι x) (reg.ι y) := mul_comm _ _
  have hs := Real.sq_sqrt (hG0 a)
  have hsle : Real.sqrt (reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a)) ≤ dist x₀ (reg.ι a) / 2 := by
    rcases (Real.sqrt_nonneg (reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have hk : Real.sqrt (reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
            (gradientFun (I := 𝓡 n) reg.g f a)) *
          Real.sqrt (reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
            (gradientFun (I := 𝓡 n) reg.g f a)) ≤
          (dist x₀ (reg.ι a) + 2 * ε) / 2 * Real.sqrt (reg.g.inner a
            (gradientFun (I := 𝓡 n) reg.g f a) (gradientFun (I := 𝓡 n) reg.g f a)) := by
        rw [Real.mul_self_sqrt (hG0 a)]
        exact key (2 * ε) (by positivity)
      have := le_of_mul_le_mul_right hk hpos
      linarith
  have hupper : reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a) ≤ f a - c := by
    rw [← hs, hf a]
    nlinarith [Real.sqrt_nonneg (reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a))]
  -- (d) the lower bound, from `inf_{ℛ_X} d(x₀, ·) = 0`.
  have hlower : f a - c ≤ reg.g.inner a (gradientFun (I := 𝓡 n) reg.g f a)
      (gradientFun (I := 𝓡 n) reg.g f a) := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨b, hb⟩ := reg.singular.denseRange.exists_dist_lt x₀
      (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 4 * ε))
    have hb2 := (Real.lt_sqrt dist_nonneg).1 hb
    have := hconst b
    have := hG0 b
    have := hf b
    linarith
  exact le_antisymm hupper hlower

/-- **(Co-3a) `Box218RegularConeCosineLawStatement`** over the remaining children (Cl-2),
(Cl-3a), (Cl-3b); (Cl-1) is `box218RegularPotentialEikonal`. -/
theorem box218RegularConeCosineLaw_of_rayLowerUpper (hray : Box218RegularRayFlowStatement)
    (hlow : Box218RegularConeLowerStatement) (hup : Box218RegularConeUpperStatement) :
    Box218RegularConeCosineLawStatement :=
  box218RegularConeCosineLaw_of_children box218RegularPotentialEikonal hray hlow hup

end RicciFlow.Bamler.Structure
