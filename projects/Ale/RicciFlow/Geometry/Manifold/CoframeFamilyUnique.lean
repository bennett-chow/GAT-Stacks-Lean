/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeMapUnique
import RicciFlow.Geometry.Manifold.CoframePullbackRegularity

/-! # Detecting equality of transformation families by one evaluation

Equality at one point determines a family only because the actual coframe
pullback is independent of that initial point, and the families have a
common initial transformation. No faithfulness assertion is assumed.
-/

noncomputable section
open Set Filter Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {P Q E F H M ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

set_option backward.isDefEq.respectTransparency false in
/-- Smooth transformation families with initial-point-independent coframe
pullbacks are equal on a connected parameter domain if their evaluation at
one point agrees and they have the same base transformation. -/
theorem eq_of_coframe_pullback_independent_initial
    (c : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (c i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y →L[ℝ] E)
    (hinverse : ∀ i, ∀ y ∈ (c i).target, (theta y).IsInvertible)
    (hc : ∀ i, ∀ y ∈ (c i).source,
      (theta (c i y)).comp (mfderiv I 𝓘(ℝ, Q) (c i) y) = omega y)
    (A C : P → M → M) (p₀ : M) {U : Set P} (hU : IsOpen U)
    (hconn : IsPreconnected U)
    (hA : ∀ p, ContMDiffOn 𝓘(ℝ, P) I ∞ (fun x => A x p) U)
    (hC : ∀ p, ContMDiffOn 𝓘(ℝ, P) I ∞ (fun x => C x p) U)
    (hApull : ∀ p x, x ∈ U →
      (omega (A x p)).comp (mfderiv 𝓘(ℝ, P) I (fun y => A y p) x) =
      (omega (A x p₀)).comp (mfderiv 𝓘(ℝ, P) I (fun y => A y p₀) x))
    (hCpull : ∀ p x, x ∈ U →
      (omega (C x p)).comp (mfderiv 𝓘(ℝ, P) I (fun y => C y p) x) =
      (omega (C x p₀)).comp (mfderiv 𝓘(ℝ, P) I (fun y => C y p₀) x))
    (heval : ∀ x ∈ U, A x p₀ = C x p₀)
    {a : P} (ha : a ∈ U) (hbase : ∀ p, A a p = C a p) :
    ∀ x ∈ U, ∀ p, A x p = C x p := by
  let alpha : P → P →L[ℝ] E := fun x =>
    (omega (A x p₀)).comp (mfderiv 𝓘(ℝ, P) I (fun y => A y p₀) x)
  have halpha : ContinuousOn alpha U :=
    (contDiffOn_coframe_pullback c hcover theta htheta omega hc hU (hA p₀)).continuousOn
  have hCeq (x : P) (hx : x ∈ U) :
      (omega (C x p₀)).comp (mfderiv 𝓘(ℝ, P) I (fun y => C y p₀) x) = alpha x := by
    have he : (fun y => C y p₀) =ᶠ[𝓝 x] (fun y => A y p₀) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact (heval y hy).symm
    have hd : mfderiv 𝓘(ℝ, P) I (fun y => C y p₀) x =
        mfderiv 𝓘(ℝ, P) I (fun y => A y p₀) x := he.mfderiv_eq
    change (omega (C x p₀)).comp _ = (omega (A x p₀)).comp _
    rw [hd, heval x hx]
  intro x hx p
  exact eqOn_of_common_manifold_pullback c hcover theta htheta omega hinverse hc
    alpha hU hconn halpha ((hA p).mdifferentiableOn (by simp))
    ((hC p).mdifferentiableOn (by simp)) (hApull p)
    (fun y hy => (hCpull p y hy).trans (hCeq y hy)) ha (hbase p) hx

end LocalCoframe
