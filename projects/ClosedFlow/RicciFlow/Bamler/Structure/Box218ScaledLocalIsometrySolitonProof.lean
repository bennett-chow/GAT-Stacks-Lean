/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ShrinkerPotentialSplit
import RicciFlow.Geometry.Flow.RicciFlow.ChartCutoffTime
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Operator.HessianAlgebra
import DifferentialGeometry.Bundle.SmoothScalarGerm

/-! # Box 2.18, child (P2-2b): the transported shrinker identity, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18(c) (l.765,
`φ_t^* g_X = |t|⁻¹ g_t`) applied to the first identity of (2.19) (l.750–752).

`Box218ScaledLocalIsometrySolitonIdentityStatement` (`Box218ShrinkerPotentialSplit.lean`, frozen)
is **proved** here (`box218ScaledLocalIsometrySolitonIdentity`). With it, (R2)
`Box218ShrinkerPotentialStatement` rests on the flow-side child (P2-1)
`Box218FlowSolitonPotentialStatement` alone (`box218ShrinkerPotential_of_flowSoliton`).

*Proof.* Put `g'' = c⁻¹ g'`. The hypothesis gives `d_g(ψ a, ψ b) = d_{g''}(a, b)` locally, so
by local Myers–Steenrod `ψ` is a smooth local diffeomorphism with `ψ^* g = g''`
(`isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq`,
`contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq`). Hence `g''` is the local
pull-back metric of `g`, and `Ric_{g''}(v, w) = Ric_g(dψ v, dψ w)` (`ricciTensor_localPull`).
Near `ψ p`, `F = h ∘ ψ⁻¹_loc` is smooth; a global smooth `F'` with the germ of `F` at `ψ p`
(`exists_smooth_germ`) gives `∇²_{g''}(F' ∘ ψ)(v, w) = ∇²_g F'(dψ v, dψ w)`
(`hessFun_comp_of_local_isometry_on`), and `F' ∘ ψ = h` near `p`. Scale invariance
(`ricciTensor_scaleMetric`, `hessFun_scaleMetric`) and the soliton identity for `g'` give
`Ric_g + ∇²_g F = (c⁻¹/2) g'(v, w) = (1/2) g''(v, w) = (1/2) g(dψ v, dψ w)`, and `dψ_p` is onto.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

universe u v

/-- **(P2-2b)** A locally `√c`-scaled isometry carries the shrinker identity
`Ric_{g'} + ∇²h = g' / (2c)` to `Ric_g + ∇²F = g / 2` at every `ψ p`, for `F ∘ ψ = h`. -/
theorem box218ScaledLocalIsometrySolitonIdentity :
    Box218ScaledLocalIsometrySolitonIdentityStatement.{u, v} := by
  intro m n _ C R _ _ _ _ _ _ _ _ _ _ g' g c hc ψ hmn hloc h F hh hFψ hsol p v w
  subst hmn
  have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
    ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne m⟩
  let g'' := scaleMetric c⁻¹ (inv_pos.mpr hc) g'
  have hsq : ENNReal.ofReal (Real.sqrt c⁻¹) * ENNReal.ofReal (Real.sqrt c) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← Real.sqrt_mul (inv_pos.mpr hc).le,
      inv_mul_cancel₀ hc.ne', Real.sqrt_one, ENNReal.ofReal_one]
  have hloc' : ∀ x ∈ (univ : Set C), ∃ W ∈ 𝓝 x, ∀ a ∈ W, ∀ b ∈ W,
      riemannianEDistOf g (ψ a) (ψ b) = riemannianEDistOf g'' a b := fun x _ => by
    obtain ⟨U, hU, hd⟩ := hloc x
    refine ⟨U, hU, fun a ha b hb => ?_⟩
    rw [edistOf_scale, hd a ha b hb, ← mul_assoc, hsq, one_mul]
  have hdiff := isLocalDiffeomorphOn_of_locally_riemannianEDistOf_eq g'' g rfl isOpen_univ hloc'
  have hiso := (contMDiffOn_and_inner_mfderiv_eq_of_locally_riemannianEDistOf_eq g'' g hloc').2
  have hψ : IsLocalDiffeomorph (𝓡 m) (𝓡 m) ∞ ψ :=
    isLocalDiffeomorph_iff_isLocalDiffeomorphOn_univ.mpr hdiff
  have hf : IsLocalDiffeomorphAt (𝓡 m) (𝓡 m) ∞ ψ p := hψ p
  -- `dψ_p` is onto
  let e := hf.mfderivToContinuousLinearEquiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  obtain ⟨v₀, hv₀⟩ := e.surjective v
  obtain ⟨w₀, hw₀⟩ := e.surjective w
  have hv₀' : mfderiv (𝓡 m) (𝓡 m) ψ p v₀ = v := hv₀
  have hw₀' : mfderiv (𝓡 m) (𝓡 m) ψ p w₀ = w := hw₀
  subst hv₀' hw₀'
  -- the metric: `ψ^* g = g''`
  have hmetric : ∀ x ∈ (univ : Set C), ∀ a b : TangentSpace (𝓡 m) x,
      g''.inner x a b = g.inner (ψ x) (mfderiv (𝓡 m) (𝓡 m) ψ x a)
        (mfderiv (𝓡 m) (𝓡 m) ψ x b) := fun x hx a b => (hiso x hx a b).symm
  have hpull : localPullMetric g ψ hψ = g'' := by
    apply SmoothRiemannianMetric.ext_inner
    intro x a b
    rw [localPullMetric_inner]
    exact (hmetric x (mem_univ x) a b).symm
  -- Ricci
  have hric : ricciTensor g (ψ p) (mfderiv (𝓡 m) (𝓡 m) ψ p v₀)
      (mfderiv (𝓡 m) (𝓡 m) ψ p w₀) = ricciTensor g' p v₀ w₀ := by
    rw [← ricciTensor_localPull g ψ hψ p v₀ w₀, hpull]
    exact ricciTensor_scaleMetric c⁻¹ (inv_pos.mpr hc) g' p v₀ w₀
  -- Hessian: a global smooth function with the germ of `F` at `ψ p`
  have hFV : ContMDiffOn (𝓡 m) 𝓘(ℝ, ℝ) ∞ F hf.localInverse.source := by
    refine (hh.comp_contMDiffOn hf.contMDiffOn_localInverse).congr fun y hy => ?_
    simp only [Function.comp_apply]
    rw [← hFψ, hf.localInverse_right_inv hy]
  obtain ⟨F', hF', hF'eq⟩ := exists_smooth_germ hf.localInverse_open_source
    hf.localInverse_mem_source hFV
  have hcont : ContinuousAt ψ p := hf.contMDiffAt.continuousAt
  have hgerm : (F' ∘ ψ) =ᶠ[𝓝 p] h := by
    filter_upwards [hcont.eventually hF'eq] with x hx
    simp only [Function.comp_apply]
    rw [hx, hFψ]
  have hhess : hessFun g F (ψ p) (mfderiv (𝓡 m) (𝓡 m) ψ p v₀)
      (mfderiv (𝓡 m) (𝓡 m) ψ p w₀) = hessFun g' h p v₀ w₀ := by
    rw [← DifferentialGeometry.Geometry.Connection.hessFun_congr g hF'eq,
      ← RicciFlow.Geometry.ChartCutoff.hessFun_comp_of_local_isometry_on g'' g isOpen_univ hdiff
        hmetric hF' (mem_univ p) v₀ w₀,
      DifferentialGeometry.Geometry.Connection.hessFun_congr g'' hgerm]
    exact congrArg (fun T => T v₀ w₀) (hessFun_scaleMetric c⁻¹ (inv_pos.mpr hc) g' h p)
  rw [hric, hhess, hsol p v₀ w₀, ← hmetric p (mem_univ p) v₀ w₀, scaleMetric_inner]
  ring

/-- **`Box218ShrinkerPotentialStatement`** (R2) over the flow-side soliton identity (P2-1)
alone; (P2-2a) and (P2-2b) are proved. -/
theorem box218ShrinkerPotential_of_flowSoliton (hflow : Box218FlowSolitonPotentialStatement) :
    Box218ShrinkerPotentialStatement :=
  box218ShrinkerPotential_of_openChildren hflow box218ScaledLocalIsometrySolitonIdentity

end RicciFlow.Bamler.Structure
