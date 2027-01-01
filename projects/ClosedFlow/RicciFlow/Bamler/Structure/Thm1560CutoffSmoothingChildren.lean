/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560CutoffSmoothingProof
import DifferentialGeometry.Geometry.Operator.Scalar.Calculus
import Mathlib.Geometry.Manifold.BumpFunction

/-! # Children of the smoothing step of Lemma 15.27(b)

Bamler III, arXiv:2009.03243v2, proof of Lemma 15.27(b) (l.4980). This file proves the
composition child `SmoothGradientTimeBoundsCompStatement` (`Thm1560CutoffSmoothingProof.lean`).

* `exists_contMDiff_eventuallyEq_of_contMDiffOn`: a function smooth near a point agrees near
  that point with a global smooth function (bump function times the function).
* `funDerivNorm_one_congr`: `|∇f|(y)` depends only on the germ of `f` at `y`.
* `funDerivNorm_one_comp`: `|∇(ψ ∘ f)| = |ψ'(f)| |∇f|`.
* `uniqueDiffWithinAt_of_mem_nhdsWithin`: a neighbourhood of `t` within a non-degenerate
  interval `I` has unique derivatives at `t`; used to compare time derivatives of two local
  smooth extensions that agree only on chart times.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u

namespace RicciFlow.Bamler.Structure

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A real function smooth on a neighbourhood of `y` agrees near `y` with a globally smooth
function. -/
theorem exists_contMDiff_eventuallyEq_of_contMDiffOn {h : M → ℝ} {U : Set M} {y : M}
    (hU : U ∈ 𝓝 y) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ g =ᶠ[𝓝 y] h := by
  obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) y).mem_iff.1
    (interior_mem_nhds.2 hU)
  refine ⟨fun x => f x * h x, contMDiff_of_tsupport fun x hx => ?_, ?_⟩
  · have hxU : x ∈ interior U := hf (tsupport_mul_subset_left hx)
    exact f.contMDiffAt.mul ((hh x (interior_subset hxU)).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hxU))
  · filter_upwards [f.eventuallyEq_one] with x hx
    simp [hx]

/-- `|∇f|(y)` depends only on the germ of `f` at `y`. -/
theorem funDerivNorm_one_congr (g : SmoothRiemannianMetric I M) {f f' : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hf' : ContMDiff I 𝓘(ℝ, ℝ) ∞ f') {y : M}
    (h : f =ᶠ[𝓝 y] f') :
    _root_.Bamler.StdParabolic.funDerivNorm g 1 f y =
      _root_.Bamler.StdParabolic.funDerivNorm g 1 f' y := by
  rw [_root_.Bamler.StdParabolic.funDerivNorm_one g hf,
    _root_.Bamler.StdParabolic.funDerivNorm_one g hf']
  have hd : mvfderiv I f y = mvfderiv I f' y := by
    unfold mvfderiv
    rw [h.mfderiv_eq]
    rfl
  simp only [Geometry.Curvature.gradNormSq, Geometry.Operator.gradientFun, hd]

/-- `|∇(ψ ∘ f)| = |ψ'(f)| |∇f|`. -/
theorem funDerivNorm_one_comp (g : SmoothRiemannianMetric I M) {f : M → ℝ} {ψ : ℝ → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hψ : ContDiff ℝ ∞ ψ) (y : M) :
    _root_.Bamler.StdParabolic.funDerivNorm g 1 (fun z => ψ (f z)) y =
      |deriv ψ (f y)| * _root_.Bamler.StdParabolic.funDerivNorm g 1 f y := by
  have hψf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun z => ψ (f z)) := hψ.contMDiff.comp hf
  rw [_root_.Bamler.StdParabolic.funDerivNorm_one g hψf,
    _root_.Bamler.StdParabolic.funDerivNorm_one g hf]
  unfold Geometry.Curvature.gradNormSq
  rw [Geometry.Operator.gradientFun_comp g
    ((hψ.differentiable (by simp)) (f y)) (hf.mdifferentiableAt (by simp))]
  have key : ∀ (c : ℝ) (a : TangentSpace I y),
      g.inner y (c • a) (c • a) = c * c * g.inner y a a := by
    intro c a
    simp [mul_assoc]
  rw [key, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self_eq_abs]

end Generic

/-- A neighbourhood of `t` within a non-degenerate interval `I ∋ t` has unique derivatives
at `t`. -/
theorem uniqueDiffWithinAt_of_mem_nhdsWithin {I J : Set ℝ} {t : ℝ} (hI : I.OrdConnected)
    (hIn : I.Nontrivial) (ht : t ∈ I) (hJ : J ∈ 𝓝[I] t) : UniqueDiffWithinAt ℝ J t := by
  obtain ⟨a, ha, hat⟩ := hIn.exists_ne t
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hJ
  rcases hat.lt_or_gt with h | h
  · set b := max a (t - ε / 2)
    have hb : b < t := max_lt h (by linarith)
    refine ((uniqueDiffOn_Icc hb) t ⟨hb.le, le_rfl⟩).mono fun x hx => hball ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := le_max_right a (t - ε / 2)
      constructor <;> linarith [hx.1, hx.2]
    · exact hI.out ha ht ⟨(le_max_left _ _).trans hx.1, hx.2⟩
  · set b := min a (t + ε / 2)
    have hb : t < b := lt_min h (by linarith)
    refine ((uniqueDiffOn_Icc hb) t ⟨le_rfl, hb.le⟩).mono fun x hx => hball ⟨?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_right a (t + ε / 2)
      constructor <;> linarith [hx.1, hx.2]
    · exact hI.out ht ha ⟨hx.1, hx.2.trans (min_le_left _ _)⟩

/-- **The composition child**: post-composition with a smooth `ψ`, `|ψ'| ≤ K`, multiplies the
gradient and time-derivative bounds by `K`. -/
theorem smoothGradientTimeBoundsComp : SmoothGradientTimeBoundsCompStatement.{u} := by
  intro I 𝓜 _ 𝓢 v Cx Ct ψ K hK hψ hψ' hv φ hφ p
  obtain ⟨⟨w, W, hW, hwsm, hwv⟩, hgrad, htime⟩ := hv φ hφ p
  refine ⟨⟨ψ ∘ w, W, hW, hψ.contMDiff.comp_contMDiffOn hwsm, fun q hq => ?_⟩, ?_, ?_⟩
  · simp only [Function.comp_apply, hwv q hq]
  · intro g hg hgeq
    -- a global smooth function agreeing with the slice of `v` near `p.1`
    let ℓ : φ.Carrier → φ.Carrier × ℝ := fun y => (y, (p.2 : ℝ))
    have hℓ : ContMDiff (𝓡 φ.dim) ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) ∞ ℓ :=
      contMDiff_id.prodMk contMDiff_const
    let U : Set φ.Carrier := ℓ ⁻¹' interior W
    have hUo : IsOpen U := isOpen_interior.preimage hℓ.continuous
    have hpU : p.1 ∈ U := mem_interior_iff_mem_nhds.2 hW
    have hsm : ContMDiffOn (𝓡 φ.dim) 𝓘(ℝ, ℝ) ∞ (fun y => w (ℓ y)) U := fun y hy =>
      ((hwsm _ (interior_subset hy)).contMDiffAt (mem_interior_iff_mem_nhds.1 hy)).comp y
        hℓ.contMDiffAt |>.contMDiffWithinAt
    obtain ⟨g', hg', hg'eq⟩ := exists_contMDiff_eventuallyEq_of_contMDiffOn
      (hUo.mem_nhds hpU) hsm
    have hg'v : g' =ᶠ[𝓝 p.1] fun y => v (φ (y, p.2)) := by
      filter_upwards [hg'eq, hUo.mem_nhds hpU] with y h1 h2
      rw [h1]
      exact hwv (y, p.2) (interior_subset h2)
    have hgg' : g =ᶠ[𝓝 p.1] fun y => ψ (g' y) := by
      filter_upwards [hgeq, hg'v] with y h1 h2
      rw [h1, h2]
      rfl
    rw [funDerivNorm_one_congr (f' := fun z => ψ (g' z)) _ hg (hψ.contMDiff.comp hg') hgg',
      funDerivNorm_one_comp _ hg' hψ]
    exact mul_le_mul (hψ' _) (hgrad g' hg' hg'v)
      (_root_.Bamler.StdParabolic.funDerivNorm_nonneg _ _ _ _) hK
  · intro w' W' hW' hw'sm hw'eq
    let ℓ : ℝ → φ.Carrier × ℝ := fun s => (p.1, s)
    have hℓ : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 φ.dim).prod 𝓘(ℝ, ℝ)) ∞ ℓ :=
      contMDiff_const.prodMk contMDiff_id
    have hd1 : DifferentiableAt ℝ (fun s => w' (p.1, s)) p.2 :=
      (((hw'sm.contMDiffAt hW').comp _ hℓ.contMDiffAt).mdifferentiableAt
        (by simp)).differentiableAt
    have hdw : DifferentiableAt ℝ (fun s => w (p.1, s)) p.2 :=
      (((hwsm.contMDiffAt hW).comp _ hℓ.contMDiffAt).mdifferentiableAt
        (by simp)).differentiableAt
    have hdψ : DifferentiableAt ℝ ψ (w (p.1, p.2)) := hψ.differentiable (by simp) _
    have hd2 : DifferentiableAt ℝ (fun s => ψ (w (p.1, s))) p.2 :=
      DifferentiableAt.comp (f := fun s => w (p.1, s)) _ hdψ hdw
    let S : Set ℝ := φ.times ∩ ℓ ⁻¹' (W ∩ W')
    have heq : EqOn (fun s => w' (p.1, s)) (fun s => ψ (w (p.1, s))) S := by
      intro s hs
      have h1 := hw'eq (p.1, ⟨s, hs.1⟩) hs.2.2
      have h2 := hwv (p.1, ⟨s, hs.1⟩) hs.2.1
      simp only [Function.comp_apply] at h1
      simp only [h1, h2]
    have hpS : (p.2 : ℝ) ∈ S := ⟨p.2.2, mem_of_mem_nhds hW, mem_of_mem_nhds hW'⟩
    have hIn : I.Nontrivial := 𝓢.nontrivial ⟨φ p⟩
    have huniq : UniqueDiffWithinAt ℝ S p.2 :=
      (uniqueDiffWithinAt_of_mem_nhdsWithin 𝓢.ordConnected hIn (φ.times_subset p.2.2)
        (φ.times_mem_nhdsWithin _ p.2.2)).inter
        (hℓ.continuous.continuousAt.preimage_mem_nhds (inter_mem hW hW'))
    have hderiv : deriv (fun s => w' (p.1, s)) p.2 = deriv (fun s => ψ (w (p.1, s))) p.2 :=
      huniq.eq_deriv S hd1.hasDerivAt.hasDerivWithinAt
        (hd2.hasDerivAt.hasDerivWithinAt.congr heq (heq hpS))
    rw [hderiv, show (fun s => ψ (w (p.1, s))) = ψ ∘ fun s => w (p.1, s) from rfl,
      deriv_comp (h := fun s => w (p.1, s)) _ hdψ hdw, abs_mul]
    exact mul_le_mul (hψ' _) (htime w W hW hwsm hwv) (abs_nonneg _) hK

end RicciFlow.Bamler.Structure
