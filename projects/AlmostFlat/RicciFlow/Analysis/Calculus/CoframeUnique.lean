/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.LinearControlLimit
import RicciFlow.Analysis.Calculus.LocalInverseFrame
import Mathlib.Topology.Connected.Clopen

/-! # Uniqueness for actual maps preserving a local coframe

The source form only needs continuity. Uniqueness follows from the actual
controlled ODE on source segments, using a smooth local target inverse.
-/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff NNReal
namespace LocalCoframe
variable {P Q E : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Full differential equations with the same source control and initial
value have identical solutions on a source ball. The target bounds concern
the actual operator field and its derivative. -/
theorem eqOn_ball_of_linear_control
    (A : Q → E →L[ℝ] Q) (hA : Differentiable ℝ A)
    (z₀ : Q) (R : ℝ) (C D M : ℝ≥0)
    (hC : ∀ z ∈ closedBall z₀ R, ‖A z‖ ≤ C)
    (hD : ∀ z ∈ closedBall z₀ R, ‖fderiv ℝ A z‖ ≤ D)
    (omega : P → P →L[ℝ] E) (p : P) {r : ℝ}
    (homega : ∀ x ∈ ball p r, ‖omega x‖ ≤ M)
    {f g : P → Q} (hf : DifferentiableOn ℝ f (ball p r))
    (hg : DifferentiableOn ℝ g (ball p r))
    (hfmap : MapsTo f (ball p r) (closedBall z₀ R))
    (hgmap : MapsTo g (ball p r) (closedBall z₀ R))
    (hdf : ∀ x ∈ ball p r, fderiv ℝ f x = (A (f x)).comp (omega x))
    (hdg : ∀ x ∈ ball p r, fderiv ℝ g x = (A (g x)).comp (omega x))
    (hbase : f p = g p) : EqOn f g (ball p r) := by
  intro x hx
  let c : ℝ → P := fun t => p + t • (x - p)
  have hc (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : c t ∈ ball p r := by
    simp only [c, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      (by simpa only [mem_ball, dist_eq_norm] using hx)
  have hcd (t : ℝ) : HasDerivAt c (x - p) t := by
    have hd := (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const (x - p))
    convert hd using 1
    · rfl
    · simp
  have hfu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => f (c s)) (A (f (c t)) (omega (c t) (x - p))) t := by
    have hd := ((hf (c t) (hc t ht)).differentiableAt
      (isOpen_ball.mem_nhds (hc t ht))).hasFDerivAt.comp_hasDerivAt t (hcd t)
    simpa only [hdf _ (hc t ht), ContinuousLinearMap.comp_apply, Function.comp_def] using hd
  have hgu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => g (c s)) (A (g (c t)) (omega (c t) (x - p))) t := by
    have hd := ((hg (c t) (hc t ht)).differentiableAt
      (isOpen_ball.mem_nhds (hc t ht))).hasFDerivAt.comp_hasDerivAt t (hcd t)
    simpa only [hdg _ (hc t ht), ContinuousLinearMap.comp_apply, Function.comp_def] using hd
  have he := ParametricODE.dist_le_of_linear_control_odes A hA z₀ R C D
    (M * ‖x - p‖₊) hC hD hfu hgu
    (fun t ht => hfmap (hc t ht)) (fun t ht => hgmap (hc t ht))
    (by simpa only [c, zero_smul, add_zero] using hbase)
    (fun t ht => ((omega (c t)).le_opNorm (x - p)).trans
      (mul_le_mul_of_nonneg_right (homega _ (hc t ht)) (norm_nonneg _)))
    (ε := 0) (fun _ _ => by simp) 1 (by simp)
  have hxend : c 1 = x := by simp [c]
  simpa only [hxend, mul_zero, gronwallBound_ε0_δ0, dist_le_zero] using he

variable [FiniteDimensional ℝ Q]
private local instance : CompleteSpace Q := FiniteDimensional.complete ℝ Q

/-- Two actual pullback solutions for a continuous source form agree near a
common base value whenever the smooth target coframe is invertible there. -/
theorem eventuallyEq_of_common_pullback
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : P → P →L[ℝ] E) {U : Set P} (hU : IsOpen U)
    (homega : ContinuousOn omega U) {f g : P → Q}
    (hf : DifferentiableOn ℝ f U) (hg : DifferentiableOn ℝ g U)
    (hdf : ∀ x ∈ U, (theta (f x)).comp (fderiv ℝ f x) = omega x)
    (hdg : ∀ x ∈ U, (theta (g x)).comp (fderiv ℝ g x) = omega x)
    {p : P} (hp : p ∈ U) (hbase : f p = g p)
    (hinverse : (theta (f p)).IsInvertible) : f =ᶠ[𝓝 p] g := by
  obtain ⟨R, hR, A, hA, -, hinv⟩ :=
    ContinuousLinearMap.exists_contDiff_local_inverse_frame theta htheta (f p) hinverse
  have hfcont := (hf.continuousOn p hp).continuousAt (hU.mem_nhds hp)
  have hgcont := (hg.continuousOn p hp).continuousAt (hU.mem_nhds hp)
  have hwcont := (homega p hp).continuousAt (hU.mem_nhds hp)
  have hgnear : ∀ᶠ x in 𝓝 p, g x ∈ ball (f p) R :=
    hgcont (by rw [hbase]; exact ball_mem_nhds (g p) hR)
  have hlocal : ∀ᶠ x in 𝓝 p, x ∈ U ∧ f x ∈ ball (f p) R ∧
      g x ∈ ball (f p) R ∧ ‖omega x‖ < ‖omega p‖ + 1 := by
    filter_upwards [hU.mem_nhds hp,
      hfcont (ball_mem_nhds (f p) hR),
      hgnear,
      hwcont.norm (gt_mem_nhds (show ‖omega p‖ < ‖omega p‖ + 1 by linarith))]
      with x hx hfx hgx hwx
    exact ⟨hx, hfx, hgx, hwx⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  have hball' (x : P) (hx : x ∈ ball p r) := hball hx
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (f p) R).exists_bound_of_continuousOn
    hA.continuous.continuousOn
  obtain ⟨D₀, hD₀⟩ := (isCompact_closedBall (f p) R).exists_bound_of_continuousOn
    (hA.continuous_fderiv (by simp)).continuousOn
  let C : ℝ≥0 := ⟨max C₀ 0, le_max_right _ _⟩
  let D : ℝ≥0 := ⟨max D₀ 0, le_max_right _ _⟩
  let M : ℝ≥0 := ⟨‖omega p‖ + 1, by positivity⟩
  have hfeq (x : P) (hx : x ∈ ball p r) :
      fderiv ℝ f x = (A (f x)).comp (omega x) := by
    rw [← hdf x (hball' x hx).1, ← ContinuousLinearMap.comp_assoc,
      (hinv _ (ball_subset_closedBall (hball' x hx).2.1)).2,
      ContinuousLinearMap.id_comp]
  have hgeq (x : P) (hx : x ∈ ball p r) :
      fderiv ℝ g x = (A (g x)).comp (omega x) := by
    rw [← hdg x (hball' x hx).1, ← ContinuousLinearMap.comp_assoc,
      (hinv _ (ball_subset_closedBall (hball' x hx).2.2.1)).2,
      ContinuousLinearMap.id_comp]
  have he := eqOn_ball_of_linear_control A (hA.differentiable (by simp)) (f p) R C D M
    (fun z hz => (hC₀ z hz).trans (le_max_left _ _))
    (fun z hz => (hD₀ z hz).trans (le_max_left _ _)) omega p
    (fun x hx => (hball' x hx).2.2.2.le)
    (hf.mono fun x hx => (hball' x hx).1) (hg.mono fun x hx => (hball' x hx).1)
    (fun x hx => ball_subset_closedBall (hball' x hx).2.1)
    (fun x hx => ball_subset_closedBall (hball' x hx).2.2.1) hfeq hgeq hbase
  exact Filter.eventually_of_mem (ball_mem_nhds p hr) he

/-- Actual coframe pullback solutions with the same base value agree on an
open connected source. Only continuity is required of the source form, and
target invertibility is needed only along the first solution. -/
theorem eqOn_of_common_pullback
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : P → P →L[ℝ] E) {U : Set P} (hU : IsOpen U)
    (hconn : IsPreconnected U) (homega : ContinuousOn omega U) {f g : P → Q}
    (hf : DifferentiableOn ℝ f U) (hg : DifferentiableOn ℝ g U)
    (hdf : ∀ x ∈ U, (theta (f x)).comp (fderiv ℝ f x) = omega x)
    (hdg : ∀ x ∈ U, (theta (g x)).comp (fderiv ℝ g x) = omega x)
    (hinverse : ∀ x ∈ U, (theta (f x)).IsInvertible)
    {p : P} (hp : p ∈ U) (hbase : f p = g p) : EqOn f g U := by
  let : PreconnectedSpace U := Subtype.preconnectedSpace hconn
  have hclosed : IsClosed {x : U | f x = g x} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hf.continuousOn)
      (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn)
  have hopen : IsOpen {x : U | f x = g x} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact continuous_subtype_val.continuousAt
      (eventuallyEq_of_common_pullback theta htheta omega hU homega hf hg hdf hdg
        x.property hx (hinverse x x.property))
  have he : {x : U | f x = g x} = univ :=
    (show IsClopen {x : U | f x = g x} from ⟨hclosed, hopen⟩).eq_univ
      ⟨⟨p, hp⟩, hbase⟩
  intro x hx
  have hm : (⟨x, hx⟩ : U) ∈ {x : U | f x = g x} := by rw [he]; trivial
  exact hm

end LocalCoframe
