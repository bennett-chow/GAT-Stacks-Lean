/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.CriticalHessian
import RicciFlow.Geometry.Manifold.SmoothMapTopology
import RicciFlow.Analysis.Calculus.CriticalPointMaxima
import RicciFlow.Analysis.Calculus.SmoothVaryingCompositionContinuity

/-! # Continuous branches of actual manifold maxima

Only joint first and second jets in one fixed chart are needed. Continuity in
the genuine smooth-function topology supplies these finite hypotheses.
Strict negativity of the actual intrinsic Hessian at the base critical point
produces a continuous local branch of actual critical points and strict maxima.
The uniform quadratic deficit is in one fixed chart, not in a metric distance.
-/
noncomputable section
open Manifold Set Filter Topology Metric IsManifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates

namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless]

/-- Actual scalar criticality is equivalent to coordinate criticality in any
chart containing the point, including away from the chart's center. -/
theorem mvfderiv_eq_zero_iff_chart (α : M) {f : M → ℝ} {x : M}
    (hx : x ∈ (chartAt H α).source) (hf : MDiffAt f x) :
    mvfderiv I f x = 0 ↔
      fderiv ℝ (f ∘ (extChartAt I α).symm) (extChartAt I α x) = 0 := by
  have hx' : x ∈ (extChartAt I α).source := by simpa only [extChartAt_source] using hx
  have hi : extChartAt I α x ∈ interior (extChartAt I α).target := by
    rw [(isOpen_extChartAt_target (I := I) α).interior_eq]
    exact (extChartAt I α).map_source hx'
  have hb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  have he (v : TangentSpace I x) := mfderiv_scalar_eq_chart_fderiv I α f hx hi hf v
  constructor
  · intro h
    ext w
    have hw := he (trivFromE I α x w)
    rw [h, zero_apply, trivToE_trivFromE I α hb] at hw
    exact hw.symm
  · intro h
    ext v
    rw [he, h]
    rfl
end DifferentialGeometry.Geometry.Connection

namespace SmoothMapTopology
variable {E M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [TopologicalSpace P]

omit [T2Space M] in
private theorem chart_jets {f : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : Continuous f)
    (α : M) (n : ℕ) :
    ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ n (fun y => f z.1 ((extChartAt 𝓘(ℝ, E) α).symm y)) z.2)
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) α).target) := by
  let e : SmoothMapTopology.Chart E M := ⟨chartAt E α, chart_mem_maximalAtlas α⟩
  have h := (SmoothMapTopology.continuous_iff_joint_chartJet f).mp hf e n
  have h' : Continuous (fun z : P × e.val.target =>
      iteratedFDeriv ℝ n (fun y => f z.1 (e.val.symm y)) z.2) := by
    apply h.congr
    intro z
    exact iteratedFDerivWithin_of_isOpen n e.val.open_target z.2.property
  have h'' : ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ n (fun y => f z.1 (e.val.symm y)) z.2)
      (univ ×ˢ e.val.target) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact h'.comp (continuous_subtype_val.fst.prodMk
      (continuous_subtype_val.snd.subtype_mk (fun z => z.property.2)))
  simpa [e] using h''

/-- Joint continuity of only the first and second actual jets in the fixed base
chart supplies a continuous branch of strict maxima and a common negative,
invertible chart Hessian neighborhood. Individual functions are smooth;
parameters are arbitrary topological, and joint value continuity is not required. -/
theorem exists_continuous_maximum_family_of_chart_jets
    (f : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p₀ : P) (x₀ : M)
    (hj1 : ContinuousOn (fun z : P × E => iteratedFDeriv ℝ 1
      (fun y => f z.1 ((extChartAt 𝓘(ℝ, E) x₀).symm y)) z.2)
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hj2 : ContinuousOn (fun z : P × E => iteratedFDeriv ℝ 2
      (fun y => f z.1 ((extChartAt 𝓘(ℝ, E) x₀).symm y)) z.2)
      (univ ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))
    (hcrit : mvfderiv 𝓘(ℝ, E) (f p₀) x₀ = 0)
    (hneg : ∀ v : TangentSpace 𝓘(ℝ, E) x₀, v ≠ 0 →
      abstractHessian q (f p₀) x₀ v v < 0) :
    ∃ μ > 0, ∃ U : Set P, ∃ W : Set M,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ x₀ ∈ W ∧
      W ⊆ (chartAt E x₀).source ∧ ∃ c : P → M,
        ContinuousOn c U ∧ c p₀ = x₀ ∧
        (∀ p ∈ U, c p ∈ W ∧ mvfderiv 𝓘(ℝ, E) (f p) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ W, mvfderiv 𝓘(ℝ, E) (f p) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ W, f p x ≤ f p (c p) - μ *
          ‖extChartAt 𝓘(ℝ, E) x₀ x - extChartAt 𝓘(ℝ, E) x₀ (c p)‖ ^ 2) ∧
        (∀ p ∈ U, IsLocalMax (f p) (c p) ∧
          ∀ᶠ x in 𝓝[≠] (c p), f p x < f p (c p)) ∧
        ∀ p ∈ U, ∀ x ∈ W,
          (fderiv ℝ (fderiv ℝ (f p ∘ (extChartAt 𝓘(ℝ, E) x₀).symm))
            (extChartAt 𝓘(ℝ, E) x₀ x)).IsInvertible ∧
          ∀ v : E, fderiv ℝ (fderiv ℝ (f p ∘ (extChartAt 𝓘(ℝ, E) x₀).symm))
            (extChartAt 𝓘(ℝ, E) x₀ x) v v ≤ -(2 * μ) * ‖v‖ ^ 2 := by
  let e := chartAt E x₀
  let a := e x₀
  let F : P → E → ℝ := fun p => f p ∘ e.symm
  have hx₀ : x₀ ∈ e.source := mem_chart_source E x₀
  have ha : a ∈ e.target := e.map_source hx₀
  have hs (p : P) : ContDiffOn ℝ ∞ (F p) e.target :=
    SmoothMapTopology.contDiffOn_chart ⟨e, chart_mem_maximalAtlas x₀⟩ (f p)
  have hj1' : ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ 1 (F z.1) z.2) (univ ×ˢ e.target) := by
    simpa [F, e, Function.comp_def] using hj1
  have hj2' : ContinuousOn (fun z : P × E =>
      iteratedFDeriv ℝ 2 (F z.1) z.2) (univ ×ˢ e.target) := by
    simpa [F, e, Function.comp_def] using hj2
  have hdf : ContinuousOn (fun z : P × E => fderiv ℝ (F z.1) z.2)
      (univ ×ˢ e.target) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (continuous_eval_const (0 : Fin 0 → E)).comp_continuousOn
        (ContinuousOn.iteratedFDeriv_fderiv 0 hj1')
  have hH : ContinuousOn (fun z : P × E => fderiv ℝ (fderiv ℝ (F z.1)) z.2)
      (univ ×ˢ e.target) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (continuous_eval_const (0 : Fin 0 → E)).comp_continuousOn
        (ContinuousOn.iteratedFDeriv_fderiv 0
          (ContinuousOn.iteratedFDeriv_fderiv 1 hj2'))
  have hscalar : scalarOnE (I := 𝓘(ℝ, E)) x₀ (f p₀) = F p₀ := by
    funext y
    simp [scalarOnE, F, e]
  have hcrit' : fderiv ℝ (F p₀) a = 0 := by
    have h := (mvfderiv_eq_zero_iff_centered_chart
      ((f p₀).contMDiff.contMDiffAt.mdifferentiableAt (by simp))).mp hcrit
    rw [hscalar] at h
    simpa [a, e] using h
  have hneg' : ∀ v : E, v ≠ 0 → fderiv ℝ (fderiv ℝ (F p₀)) a v v < 0 := by
    have h := (negative_abstractHessian_iff_centered_chart q isOpen_univ
      (f p₀).contMDiff.contMDiffOn (mem_univ x₀) hcrit).mp hneg
    rw [hscalar] at h
    simpa [a, e] using h
  obtain ⟨r, hr, μ, hμ, U, hU, hp₀, hball, d, hd, hd₀, hdspec, huniq, hHbound, hdef, _⟩ :=
    CriticalPoint.exists_continuous_maximum_family F e.open_target ha p₀
      (fun p => (hs p).of_le (by simp)) hdf hH hcrit' hneg'
  let W := e.source ∩ e ⁻¹' ball a r
  let c : P → M := fun p => e.symm (d p)
  have hW : IsOpen W := e.isOpen_inter_preimage isOpen_ball
  have hxW : x₀ ∈ W := ⟨hx₀, by simpa [a] using hr⟩
  have hdt (p : P) (hp : p ∈ U) : d p ∈ e.target := by
    apply hball
    exact closedBall_subset_closedBall (by linarith) (ball_subset_closedBall (hdspec p hp).1)
  have hcs (p : P) (hp : p ∈ U) : c p ∈ e.source := e.map_target (hdt p hp)
  have hec (p : P) (hp : p ∈ U) : e (c p) = d p := e.right_inv (hdt p hp)
  have hcW (p : P) (hp : p ∈ U) : c p ∈ W := by
    refine ⟨hcs p hp, ?_⟩
    change e (c p) ∈ ball a r
    rw [hec p hp]
    exact ball_subset_ball (by linarith) (hdspec p hp).1
  have hcritical (p : P) (hp : p ∈ U) : mvfderiv 𝓘(ℝ, E) (f p) (c p) = 0 := by
    apply (mvfderiv_eq_zero_iff_chart x₀ (hcs p hp)
      ((f p).contMDiff.contMDiffAt.mdifferentiableAt (by simp))).mpr
    simpa [e, ← hec p hp, F] using (hdspec p hp).2
  have hdef' (p : P) (hp : p ∈ U) (x : M) (hx : x ∈ W) :
      f p x ≤ f p (c p) - μ * ‖e x - e (c p)‖ ^ 2 := by
    have h := hdef p hp (e x) (ball_subset_closedBall hx.2)
    simpa only [F, Function.comp_apply, e.left_inv hx.1, c, hec p hp] using h
  refine ⟨μ, hμ, U, W, hU, hp₀, hW, hxW, inter_subset_left, c,
    e.continuousOn_symm.comp hd (fun p hp => hdt p hp), ?_,
    fun p hp => ⟨hcW p hp, hcritical p hp⟩, ?_, ?_, ?_, ?_⟩
  · change e.symm (d p₀) = x₀
    rw [hd₀]
    exact e.left_inv hx₀
  · intro p hp x hx hcritx
    have hcoord := (mvfderiv_eq_zero_iff_chart x₀ hx.1
      ((f p).contMDiff.contMDiffAt.mdifferentiableAt (by simp))).mp hcritx
    have hxcoord : fderiv ℝ (F p) (e x) = 0 := by simpa [F, e] using hcoord
    have he := huniq p hp (e x) (ball_subset_closedBall hx.2) hxcoord
    exact e.injOn hx.1 (hcs p hp) (he.trans (hec p hp).symm)
  · intro p hp x hx
    simpa [e] using hdef' p hp x hx
  · intro p hp
    constructor
    · filter_upwards [hW.mem_nhds (hcW p hp)] with x hx
      have h := hdef' p hp x hx
      nlinarith [sq_nonneg ‖e x - e (c p)‖]
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds (hcW p hp)),
        self_mem_nhdsWithin (a := c p) (s := {c p}ᶜ)] with x hx hne
      have hneq : e x ≠ e (c p) := fun he => hne (e.injOn hx.1 (hcs p hp) he)
      have hn := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hneq))
      have h := hdef' p hp x hx
      nlinarith
  · intro p hp x hx
    have hb := hHbound p hp (e x)
      (ball_subset_closedBall (ball_subset_ball (by linarith) hx.2))
    simpa [F, e] using hb


/-- A continuous scalar family with one strictly negative intrinsic Hessian
has a continuous branch of actual strict maxima. On one common neighborhood,
the actual Hessians in the fixed base chart are invertible and have a uniform
negative quadratic bound. Parameters remain merely topological. -/
theorem exists_continuous_maximum_family_with_chart_hessian
    (f : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hf : Continuous f)
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p₀ : P) (x₀ : M)
    (hcrit : mvfderiv 𝓘(ℝ, E) (f p₀) x₀ = 0)
    (hneg : ∀ v : TangentSpace 𝓘(ℝ, E) x₀, v ≠ 0 →
      abstractHessian q (f p₀) x₀ v v < 0) :
    ∃ μ > 0, ∃ U : Set P, ∃ W : Set M,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ x₀ ∈ W ∧
      W ⊆ (chartAt E x₀).source ∧ ∃ c : P → M,
        ContinuousOn c U ∧ c p₀ = x₀ ∧
        (∀ p ∈ U, c p ∈ W ∧ mvfderiv 𝓘(ℝ, E) (f p) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ W, mvfderiv 𝓘(ℝ, E) (f p) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ W, f p x ≤ f p (c p) - μ *
          ‖extChartAt 𝓘(ℝ, E) x₀ x - extChartAt 𝓘(ℝ, E) x₀ (c p)‖ ^ 2) ∧
        (∀ p ∈ U, IsLocalMax (f p) (c p) ∧
          ∀ᶠ x in 𝓝[≠] (c p), f p x < f p (c p)) ∧
        ∀ p ∈ U, ∀ x ∈ W,
          (fderiv ℝ (fderiv ℝ (f p ∘ (extChartAt 𝓘(ℝ, E) x₀).symm))
            (extChartAt 𝓘(ℝ, E) x₀ x)).IsInvertible ∧
          ∀ v : E, fderiv ℝ (fderiv ℝ (f p ∘ (extChartAt 𝓘(ℝ, E) x₀).symm))
            (extChartAt 𝓘(ℝ, E) x₀ x) v v ≤ -(2 * μ) * ‖v‖ ^ 2 := by
  exact exists_continuous_maximum_family_of_chart_jets f q p₀ x₀
    (chart_jets hf x₀ 1) (chart_jets hf x₀ 2) hcrit hneg

/-- A continuous family of smooth functions with one strictly negative intrinsic
Hessian has a continuous local branch of unique actual critical points and strict
maxima. The uniform deficit is measured in the fixed chart centered at `x₀`.
No derivative in the parameter or compactness assumption is needed. -/
theorem exists_continuous_maximum_family
    (f : P → C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hf : Continuous f)
    (q : SmoothRiemannianMetric 𝓘(ℝ, E) M) (p₀ : P) (x₀ : M)
    (hcrit : mvfderiv 𝓘(ℝ, E) (f p₀) x₀ = 0)
    (hneg : ∀ v : TangentSpace 𝓘(ℝ, E) x₀, v ≠ 0 →
      abstractHessian q (f p₀) x₀ v v < 0) :
    ∃ μ > 0, ∃ U : Set P, ∃ W : Set M,
      IsOpen U ∧ p₀ ∈ U ∧ IsOpen W ∧ x₀ ∈ W ∧
      W ⊆ (chartAt E x₀).source ∧ ∃ c : P → M,
        ContinuousOn c U ∧ c p₀ = x₀ ∧
        (∀ p ∈ U, c p ∈ W ∧ mvfderiv 𝓘(ℝ, E) (f p) (c p) = 0) ∧
        (∀ p ∈ U, ∀ x ∈ W, mvfderiv 𝓘(ℝ, E) (f p) x = 0 → x = c p) ∧
        (∀ p ∈ U, ∀ x ∈ W, f p x ≤ f p (c p) - μ *
          ‖extChartAt 𝓘(ℝ, E) x₀ x - extChartAt 𝓘(ℝ, E) x₀ (c p)‖ ^ 2) ∧
        (∀ p ∈ U, IsLocalMax (f p) (c p) ∧
          ∀ᶠ x in 𝓝[≠] (c p), f p x < f p (c p)) := by
  obtain ⟨μ, hμ, U, W, hU, hp₀, hW, hx₀, hchart, c, hc, hc₀, hcs, hu, hd, hm, _⟩ :=
    exists_continuous_maximum_family_with_chart_hessian f hf q p₀ x₀ hcrit hneg
  exact ⟨μ, hμ, U, W, hU, hp₀, hW, hx₀, hchart, c, hc, hc₀, hcs, hu, hd, hm⟩

end SmoothMapTopology
