/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PastChartSliceFlowGenProof

/-! # (F1): local flows of a linear family of jointly `C¹` fields

The child (F1) `ParametricLinearFieldFlowStatement` (`PastChartSliceFlowGenProof.lean:59`, job
J121) is closed here by `parametricLinearFieldFlow_of_euclid` over one Euclidean child:

* (F1a) `ParametricLinearFieldFlowEuclidStatement`: on `ℝᵈ`, fields `f τ a` jointly `C¹` in
  `(τ, x)` at `(τ₀, x₀)` have a local flow `ψ τ w x`, jointly continuous, with `ψ τ 0 x = x`,
  values in a prescribed open `V ∋ x₀`, and `s ↦ ψ τ (s w) x` a solution of
  `ẋ = Σₐ wₐ f τ a x` on `{s | |s w| < ε}` (Picard–Lindelöf for the augmented state
  `(τ, w, x)`, Lipschitz dependence on the initial point, and uniqueness for the
  reparametrization `s w`).

The chart transfer (F1b) is proved here (`isMIntegralCurveOn_extChartAt_symm_comp`), following
the transfer step of Mathlib's `exists_isMIntegralCurveAt_of_contMDiffAt`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Manifold
open scoped Manifold ContDiff
universe u
namespace RicciFlow.Bamler.Structure

/-- **Child (F1a): the Euclidean parametric linear flow.** For fields `f τ a : ℝᵈ → ℝᵈ`
(`τ ∈ ℝ`, `a : Fin k`) with `(τ, x) ↦ f τ a x` `C¹` at `(τ₀, x₀)`, an open `J₀ ∋ τ₀` and an open
`V ∋ x₀`, there are `ε > 0`, open `U ∋ x₀`, open `J ∋ τ₀` inside `J₀`, and `ψ` jointly continuous
on `J × B(0, ε) × U` with `ψ τ 0 x = x`, and for `s w ∈ B(0, ε)`: `ψ τ (s w) x ∈ V` and
`d/ds ψ τ (s w) x = Σₐ wₐ f τ a (ψ τ (s w) x)`.

*Why true.* The augmented field `F(τ, w, x) = (0, 0, Σₐ wₐ f τ a x)` is `C¹` near
`(τ₀, 0, x₀)`, hence Lipschitz and bounded on a closed ball `B̄` there, and `|F| = O(|w|)`.
Picard–Lindelöf with Lipschitz dependence on the initial point gives solutions `α_z(t)`,
`|t| ≤ T`, `z ∈ B̄'`, staying in `B̄`, continuous in `z`. Put `ψ τ w x = (α_{(τ, w / T, x)}(T))_x`
(the `x`-component). For `s₀ ≠ 0` the curve `t ↦ α_{(τ, s₀ w / T, x)}(t s / s₀)` solves the
system for `(τ, s w / T, x)` (linearity in `w`), so by uniqueness (Gronwall)
`ψ τ (s w) x = (α_{(τ, w / T, x)}(s T))_x` while `|s T| ≤ T`; near any `s` with `|s w| < ε` the
same identity holds after rescaling `w`, so `s ↦ ψ τ (s w) x` is differentiable with derivative
`Σₐ wₐ f τ a (ψ τ (s w) x)`. For `w = 0` the solution is constant.
Shrinking `ε` keeps the values in `V`. *Check.* `k = 0`: `B(0, ε) = {0}`, `ψ τ 0 x = x`,
derivative `0`. `d = 0`: every map into `ℝ⁰` is constant. -/
def ParametricLinearFieldFlowEuclidStatement : Prop :=
  ∀ (d k : ℕ) (f : ℝ → Fin k → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (J₀ : Set ℝ) (V : Set (EuclideanSpace ℝ (Fin d))) (τ₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)),
    IsOpen J₀ → τ₀ ∈ J₀ → IsOpen V → x₀ ∈ V →
    (∀ a, ContDiffAt ℝ 1 (fun q : ℝ × EuclideanSpace ℝ (Fin d) => f q.1 a q.2) (τ₀, x₀)) →
    ∃ (ε : ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) (J : Set ℝ)
      (ψ : ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      0 < ε ∧ IsOpen U ∧ x₀ ∈ U ∧ IsOpen J ∧ τ₀ ∈ J ∧ J ⊆ J₀ ∧
      ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) => ψ p.1 p.2.1 p.2.2)
        (J ×ˢ ball 0 ε ×ˢ U) ∧
      ∀ τ ∈ J, ∀ w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε, ∀ x ∈ U, ψ τ 0 x = x ∧
        ∀ s : ℝ, s • w ∈ ball (0 : EuclideanSpace ℝ (Fin k)) ε →
          ψ τ (s • w) x ∈ V ∧
          HasDerivAt (fun s : ℝ => ψ τ (s • w) x) (∑ a, w a • f τ a (ψ τ (s • w) x)) s

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **(F1b) chart transfer.** A curve `c` in the chart at `b₀` whose derivative is the chart
representation of `v` is, after `χ⁻¹`, an integral curve of `v` (the transfer step of
`exists_isMIntegralCurveAt_of_contMDiffAt`). -/
theorem isMIntegralCurveOn_extChartAt_symm_comp {b₀ : M} {v : (x : M) → TangentSpace I x}
    {c : ℝ → E} {S : Set ℝ}
    (h : ∀ t ∈ S, c t ∈ interior (extChartAt I b₀).target ∧
      HasDerivAt c (tangentCoordChange I ((extChartAt I b₀).symm (c t)) b₀
        ((extChartAt I b₀).symm (c t)) (v ((extChartAt I b₀).symm (c t)))) t) :
    IsMIntegralCurveOn ((extChartAt I b₀).symm ∘ c) v S := by
  intro t ht
  obtain ⟨hf3, hd⟩ := h t ht
  set xₜ : M := (extChartAt I b₀).symm (c t) with hxₜ
  have hf3' := mem_of_mem_of_subset hf3 interior_subset
  have hft1 : xₜ ∈ (extChartAt I b₀).source := (extChartAt I b₀).map_target hf3'
  have hft2 := mem_extChartAt_source (I := I) xₜ
  apply HasMFDerivAt.hasMFDerivWithinAt
  refine ⟨(continuousAt_extChartAt_symm'' hf3').comp hd.continuousAt,
    HasDerivWithinAt.hasFDerivWithinAt ?_⟩
  simp only [mfld_simps]
  apply HasDerivAt.hasDerivWithinAt
  change HasDerivAt ((extChartAt I xₜ ∘ (extChartAt I b₀).symm) ∘ c) (v xₜ) t
  have key : ∀ u : E, tangentCoordChange I b₀ xₜ xₜ (tangentCoordChange I xₜ b₀ xₜ u) = u :=
    fun u => by
      rw [tangentCoordChange_comp ⟨⟨hft2, hft1⟩, hft2⟩, tangentCoordChange_self hft2]
  refine HasDerivAt.congr_deriv (HasFDerivAt.comp_hasDerivAt t ?_ hd) (key (v xₜ))
  apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
    mem_nhds_iff.mpr ⟨interior (extChartAt I b₀).target,
      subset_trans interior_subset (extChartAt_target_subset_range ..),
      isOpen_interior, hf3⟩
  rw [← (extChartAt I b₀).right_inv hf3']
  exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩

end Transfer

/-- **(F1) over (F1a)**: pull the Euclidean flow of the chart representations back by the chart
at `b₀`. -/
theorem parametricLinearFieldFlow_of_euclid (hE : ParametricLinearFieldFlowEuclidStatement) :
    ParametricLinearFieldFlowStatement.{u} := by
  intro d k M _ _ _ _ Y J₀ τ₀ b₀ hJ₀ hτ₀ hC1
  have hV : IsOpen (extChartAt (𝓡 d) b₀).target := isOpen_extChartAt_target b₀
  obtain ⟨ε, U', J, ψ, hε, hU', hx₀, hJ, hτJ, hJsub, hψc, hψ⟩ :=
    hE d k (fun τ a x => tangentCoordChange (𝓡 d) ((extChartAt (𝓡 d) b₀).symm x) b₀
      ((extChartAt (𝓡 d) b₀).symm x) (Y τ a ((extChartAt (𝓡 d) b₀).symm x)))
      J₀ (extChartAt (𝓡 d) b₀).target τ₀ (extChartAt (𝓡 d) b₀ b₀) hJ₀ hτ₀ hV
      (mem_extChartAt_target b₀) hC1
  refine ⟨ε, (extChartAt (𝓡 d) b₀).source ∩ extChartAt (𝓡 d) b₀ ⁻¹' U', J,
    fun τ w b => (extChartAt (𝓡 d) b₀).symm (ψ τ w (extChartAt (𝓡 d) b₀ b)), hε,
    isOpen_extChartAt_preimage' b₀ hU', ⟨mem_extChartAt_source b₀, hx₀⟩, hJ, hτJ, hJsub,
    ?_, ?_⟩
  · have hin : MapsTo
        (fun p : ℝ × EuclideanSpace ℝ (Fin k) × M => (p.1, p.2.1, extChartAt (𝓡 d) b₀ p.2.2))
        (J ×ˢ ball 0 ε ×ˢ ((extChartAt (𝓡 d) b₀).source ∩ extChartAt (𝓡 d) b₀ ⁻¹' U'))
        (J ×ˢ ball 0 ε ×ˢ U') := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.2⟩
    have h1 : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin k) × M => (p.1, p.2.1, extChartAt (𝓡 d) b₀ p.2.2))
        (J ×ˢ ball 0 ε ×ˢ ((extChartAt (𝓡 d) b₀).source ∩ extChartAt (𝓡 d) b₀ ⁻¹' U')) :=
      continuousOn_fst.prodMk (continuous_snd.fst.continuousOn.prodMk
        ((continuousOn_extChartAt b₀).comp continuous_snd.snd.continuousOn
          fun p hp => hp.2.2.1))
    have hψV : MapsTo
        (fun p : ℝ × EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin d) => ψ p.1 p.2.1 p.2.2)
        (J ×ˢ ball 0 ε ×ˢ U') (extChartAt (𝓡 d) b₀).target := by
      intro p hp
      have h := ((hψ p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2).2 1 (by simpa using hp.2.1)).1
      simpa using h
    exact (continuousOn_extChartAt_symm b₀).comp (hψc.comp h1 hin) (hψV.comp hin)
  · intro τ hτ w hw b hb
    obtain ⟨h0, hs⟩ := hψ τ hτ w hw (extChartAt (𝓡 d) b₀ b) hb.2
    refine ⟨by simp only [h0]; exact (extChartAt (𝓡 d) b₀).left_inv hb.1, ?_⟩
    refine isMIntegralCurveOn_extChartAt_symm_comp (I := 𝓡 d) (b₀ := b₀)
      (c := fun s => ψ τ (s • w) (extChartAt (𝓡 d) b₀ b)) fun s hs' => ?_
    obtain ⟨hVs, hd⟩ := hs s hs'
    refine ⟨hV.interior_eq.symm ▸ hVs, ?_⟩
    have hlin : ∀ (L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (g : Fin k → EuclideanSpace ℝ (Fin d)), L (∑ a, w a • g a) = ∑ a, w a • L (g a) := by
      intro L g
      simp [map_sum, map_smul]
    convert hd using 1
    exact hlin _ _

end RicciFlow.Bamler.Structure
