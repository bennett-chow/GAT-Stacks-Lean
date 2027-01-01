/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.TimeDependentFlow

/-! # Jointly smooth local flows on manifolds

Mathlib provides, in a Banach space, local flows of a `C^1` field that are Lipschitz in the
initial point and jointly continuous (`IsPicardLindelof.exists_forall_mem_closedBall_eq_…`), and
`C^n` in time; it does not provide smooth dependence on initial data. That one fact is recorded
here as a named child, `FlowSmoothDependenceStatement`, stated in normed spaces.

Over it:

* `exists_smooth_localFlow` (autonomous): a `C^∞` vector field `X` on a boundaryless manifold
  has, near any `p`, a local flow `Φ` on `W × (-ε, ε)`, jointly `C^∞`, with `Φ(q, 0) = q`.
* `exists_smooth_timeDependent_localFlow` (time-dependent, by `timeDependentSuspension`): for a
  jointly `C^∞` time-dependent field, near any `(σ, p)` the solutions from all initial data
  `(σ', q)` in an open `W ∋ (σ, p)` exist on the common time interval `(-ε, ε)` and depend
  jointly smoothly on `(σ', q, t)`. In particular the set of initial data whose solution exists
  for times in `(-ε, ε)` contains a neighbourhood of `(σ, p)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold Bundle
open scoped Manifold ContDiff Topology

namespace RicciFlow.Analysis.Manifold

universe uE

/-- **Child: smooth dependence on initial data (normed spaces).** A `C^∞` vector field `f` on
an open subset `U` of a Banach space has, near any `x₀ ∈ U`, a local flow `α` on
`B(x₀, r) × (-ε, ε)` with values in `U`, `α x 0 = x`, `∂ₜ α x t = f (α x t)`, which is jointly
`C^∞`.

*Source and why true.* This is the fundamental theorem on smooth dependence on initial
conditions: Lang, *Fundamentals of Differential Geometry*, Ch. IV, Thm. 1.11 (Banach spaces);
Dieudonné, *Foundations of Modern Analysis*, (10.7.5); Hartman, *ODE*, Ch. V, Cor. 4.1. The
flow exists and is Lipschitz by Picard-Lindelöf (in Mathlib); its derivative in `x` solves the
variational equation `Ẏ = Df(α) Y`, and induction on the order gives `C^k` for every `k`. -/
def FlowSmoothDependenceStatement : Prop :=
  ∀ (F : Type uE) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : F → F) (U : Set F), IsOpen U → ContDiffOn ℝ ∞ f U → ∀ x₀ ∈ U,
    ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ α : F → ℝ → F,
      (∀ x ∈ Metric.ball x₀ r, α x 0 = x ∧ ∀ t ∈ Ioo (-ε) ε,
        α x t ∈ U ∧ HasDerivAt (α x) (f (α x t)) t) ∧
      ContDiffOn ℝ ∞ (fun z : F × ℝ => α z.1 z.2) (Metric.ball x₀ r ×ˢ Ioo (-ε) ε)

section Autonomous

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] in
/-- **Core of `exists_smooth_localFlow`.** The same local flow, assuming smooth dependence on
initial data only in the model space `E` (`hflowE`, the `E`-instance of
`FlowSmoothDependenceStatement`). -/
theorem exists_smooth_localFlow_of_flowAt
    (hflowE : ∀ (f : E → E) (U : Set E), IsOpen U → ContDiffOn ℝ ∞ f U →
      ∀ x₀ ∈ U, ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ α : E → ℝ → E,
        (∀ x ∈ Metric.ball x₀ r, α x 0 = x ∧ ∀ t ∈ Ioo (-ε) ε,
          α x t ∈ U ∧ HasDerivAt (α x) (f (α x t)) t) ∧
        ContDiffOn ℝ ∞ (fun z : E × ℝ => α z.1 z.2) (Metric.ball x₀ r ×ˢ Ioo (-ε) ε))
    {X : (x : M) → TangentSpace I x} {U : Set M} (hU : IsOpen U)
    (hX : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) U)
    {p : M} (hp : p ∈ U) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ ε > (0 : ℝ), ∃ Φ : M → ℝ → M,
      (∀ q ∈ W, Φ q 0 = q) ∧
      (∀ q ∈ W, ∀ t ∈ Ioo (-ε) ε, Φ q t ∈ U ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ q) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ q t)))) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => Φ z.1 z.2) (W ×ˢ Ioo (-ε) ε) := by
  set φ := extChartAt I p with hφ
  set S0 : Set M := U ∩ φ.source with hS0
  have hS0o : IsOpen S0 := hU.inter (isOpen_extChartAt_source p)
  set S : Set E := φ.target ∩ φ.symm ⁻¹' S0 with hS
  have hSo : IsOpen S :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hS0o
  -- the vector field in the chart
  have hX' := (contMDiffOn_iff.1 hX).2 p (⟨p, X p⟩ : TangentBundle I M)
  set v : E → E := fun y => ((extChartAt I.tangent (⟨p, X p⟩ : TangentBundle I M))
    ⟨φ.symm y, X (φ.symm y)⟩).2 with hv
  have hvS : ContDiffOn ℝ ∞ v S := by
    refine hX'.snd.mono ?_
    intro y hy
    refine ⟨hy.1, hy.2.1, ?_⟩
    simp only [mem_preimage, extChartAt_source, TangentBundle.mem_chart_source_iff]
    exact (extChartAt_source I p) ▸ hy.2.2
  have hx₀ : φ p ∈ S := ⟨mem_extChartAt_target p, by
    simp only [mem_preimage, hφ, extChartAt_to_inv]
    exact ⟨hp, mem_extChartAt_source p⟩⟩
  obtain ⟨r, hr, ε, hε, α, hα, hαs⟩ := hflowE v S hSo hvS (φ p) hx₀
  refine ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ p) r,
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      Metric.isOpen_ball,
    ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩, ε, hε,
    fun q t => φ.symm (α (φ q) t), ?_, ?_, ?_⟩
  · intro q hq
    simp only [(hα (φ q) hq.2).1]
    exact φ.left_inv hq.1
  · intro q hq t ht
    obtain ⟨hft, hderiv⟩ := (hα (φ q) hq.2).2 t ht
    refine ⟨hft.2.1, ?_⟩
    set f := α (φ q) with hf
    let xₜ : M := φ.symm (f t)
    have h : HasDerivAt f (x := t) <| fderivWithin ℝ (extChartAt I p ∘ (extChartAt I xₜ).symm)
        (range I) (extChartAt I xₜ xₜ) (X xₜ) := hderiv
    rw [← tangentCoordChange_def] at h
    have hf3' : f t ∈ φ.target := hft.1
    have hft1 : xₜ ∈ φ.source := φ.map_target hf3'
    have hft2 := mem_extChartAt_source (I := I) xₜ
    refine ⟨(continuousAt_extChartAt_symm'' hf3').comp h.continuousAt,
      HasDerivWithinAt.hasFDerivWithinAt ?_⟩
    simp only [mfld_simps, hasDerivWithinAt_univ]
    change HasDerivAt ((extChartAt I xₜ ∘ (extChartAt I p).symm) ∘ f) (X xₜ) t
    rw [← tangentCoordChange_self (I := I) (x := xₜ) (z := xₜ) (v := X xₜ) hft2,
      ← tangentCoordChange_comp (x := p) ⟨⟨hft2, hft1⟩, hft2⟩]
    apply HasFDerivAt.comp_hasDerivAt _ _ h
    apply HasFDerivWithinAt.hasFDerivAt (s := range I) _ <|
      mem_nhds_iff.mpr ⟨φ.target, extChartAt_target_subset_range .., isOpen_extChartAt_target p,
        hf3'⟩
    rw [← (extChartAt I p).right_inv hf3']
    exact hasFDerivWithinAt_tangentCoordChange ⟨hft1, hft2⟩
  · have hg : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E × ℝ) ∞ (fun z : M × ℝ => (φ z.1, z.2))
        ((φ.source ∩ φ ⁻¹' Metric.ball (φ p) r) ×ˢ Ioo (-ε) ε) := by
      refine ContMDiffOn.prodMk_space ?_ contMDiff_snd.contMDiffOn
      exact (contMDiffOn_extChartAt (n := ∞)).comp contMDiff_fst.contMDiffOn
        (fun z hz => by
          have h := hz.1.1
          rwa [hφ, extChartAt_source] at h)
    have hmaps : MapsTo (fun z : M × ℝ => (φ z.1, z.2))
        ((φ.source ∩ φ ⁻¹' Metric.ball (φ p) r) ×ˢ Ioo (-ε) ε)
        (Metric.ball (φ p) r ×ˢ Ioo (-ε) ε) := fun z hz => ⟨hz.1.2, hz.2⟩
    have hmaps2 : MapsTo (fun z : E × ℝ => α z.1 z.2) (Metric.ball (φ p) r ×ˢ Ioo (-ε) ε)
        φ.target := fun z hz => ((hα z.1 hz.1).2 z.2 hz.2).1.1
    exact (contMDiffOn_extChartAt_symm p).comp (hαs.contMDiffOn.comp hg hmaps)
      (fun z hz => hmaps2 (hmaps hz))

set_option backward.isDefEq.respectTransparency false in
/-- **Jointly smooth local flow of a smooth vector field.** Over the normed-space child, a
vector field `X` that is `C^∞` on an open `U ∋ p` has an open `W ∋ p`, `ε > 0` and
`Φ : M → ℝ → M` with `Φ(q, 0) = q`, `t ↦ Φ(q, t)` an integral curve of `X` inside `U` for
`|t| < ε`, and `Φ` jointly `C^∞` on `W × (-ε, ε)`. -/
theorem exists_smooth_localFlow (hflow : FlowSmoothDependenceStatement.{uE})
    {X : (x : M) → TangentSpace I x} {U : Set M} (hU : IsOpen U)
    (hX : ContMDiffOn I I.tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle I M)) U)
    {p : M} (hp : p ∈ U) :
    ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ ε > (0 : ℝ), ∃ Φ : M → ℝ → M,
      (∀ q ∈ W, Φ q 0 = q) ∧
      (∀ q ∈ W, ∀ t ∈ Ioo (-ε) ε, Φ q t ∈ U ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ q) t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (Φ q t)))) ∧
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun z : M × ℝ => Φ z.1 z.2) (W ×ˢ Ioo (-ε) ε) := by
  exact exists_smooth_localFlow_of_flowAt (fun f U hU hf x₀ hx₀ => hflow E f U hU hf x₀ hx₀)
    hU hX hp

end Autonomous

section TimeDependent

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [CompleteSpace E] [I.Boundaryless] in
/-- The suspension of a time-dependent field that is jointly `C^∞` on `O ⊆ ℝ × M` is a `C^∞`
vector field on `O`. -/
theorem contMDiffOn_timeDependentSuspension {V : ℝ → (x : M) → TangentSpace I x}
    {O : Set (ℝ × M)}
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) O) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun z : ℝ × M => (⟨z, timeDependentSuspension V z⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) O := by
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ).tangent ∞
      (fun z : ℝ × M => (⟨z.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)) := by
    intro z
    rw [contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_fst, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
    (M' := M) (n := ∞)).comp_contMDiffOn (h1.contMDiffOn.prodMk hV)

omit [CompleteSpace E] in
/-- **Core of `exists_smooth_timeDependent_localFlow`.** The same local flow, assuming smooth
dependence on initial data only in `ℝ × E` (`hflowE`, the `ℝ × E`-instance of
`FlowSmoothDependenceStatement`), the model space of the suspension. -/
theorem exists_smooth_timeDependent_localFlow_of_flowAt
    (hflowE : ∀ (f : ℝ × E → ℝ × E) (U : Set (ℝ × E)), IsOpen U → ContDiffOn ℝ ∞ f U →
      ∀ x₀ ∈ U, ∃ r > (0 : ℝ), ∃ ε > (0 : ℝ), ∃ α : ℝ × E → ℝ → ℝ × E,
        (∀ x ∈ Metric.ball x₀ r, α x 0 = x ∧ ∀ t ∈ Ioo (-ε) ε,
          α x t ∈ U ∧ HasDerivAt (α x) (f (α x t)) t) ∧
        ContDiffOn ℝ ∞ (fun z : (ℝ × E) × ℝ => α z.1 z.2) (Metric.ball x₀ r ×ˢ Ioo (-ε) ε))
    {V : ℝ → (x : M) → TangentSpace I x} {O : Set (ℝ × M)} (hO : IsOpen O)
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) O)
    {z₀ : ℝ × M} (hz₀ : z₀ ∈ O) :
    ∃ W : Set (ℝ × M), IsOpen W ∧ z₀ ∈ W ∧ ∃ ε > (0 : ℝ), ∃ Φ : ℝ × M → ℝ → M,
      (∀ z ∈ W, Φ z 0 = z.2) ∧
      (∀ z ∈ W, ∀ t ∈ Ioo (-ε) ε, (z.1 + t, Φ z t) ∈ O ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ z) t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (z.1 + t) (Φ z t)))) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) I ∞
        (fun w : (ℝ × M) × ℝ => Φ w.1 w.2) (W ×ˢ Ioo (-ε) ε) := by
  obtain ⟨W, hW, hz, ε, hε, Ψ, h0, hcurve, hsm⟩ :=
    exists_smooth_localFlow_of_flowAt (I := 𝓘(ℝ, ℝ).prod I) hflowE hO
      (contMDiffOn_timeDependentSuspension hV) hz₀
  have hfst : ∀ z ∈ W, ∀ t ∈ Ioo (-ε) ε, (Ψ z t).1 = z.1 + t := by
    intro z hzW
    have hd : ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun t => (Ψ z t).1) 1 t := by
      intro t ht
      have h := ((hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) (Ψ z t)).comp t
        (hcurve z hzW t ht).2).hasFDerivAt
      refine h.congr_fderiv ?_
      ext
      simp only [timeDependentSuspension]
      rfl
    have hmem : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have heq : EqOn (fun t => (Ψ z t).1) (fun t => z.1 + t) (Ioo (-ε) ε) :=
      isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
        (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
        (fun t _ => (differentiableAt_id.const_add z.1).differentiableWithinAt)
        (fun t ht => by simp [(hd t ht).deriv]) hmem (by simp [h0 z hzW])
    exact fun t ht => heq ht
  refine ⟨W, hW, hz, ε, hε, fun z t => (Ψ z t).2, fun z hzW => by simp [h0 z hzW], ?_,
    contMDiff_snd.comp_contMDiffOn hsm⟩
  intro z hzW t ht
  have hs1 := hfst z hzW t ht
  refine ⟨?_, ?_⟩
  · have h := (hcurve z hzW t ht).1
    rw [← hs1]
    exact h
  have h := (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := I) (Ψ z t)).comp t (hcurve z hzW t ht).2
  refine h.congr_mfderiv ?_
  ext
  simp only [timeDependentSuspension, hs1]
  rfl

/-- **Jointly smooth local flow of a time-dependent field.** Over the normed-space child, let
`(s, x) ↦ V s x` be jointly `C^∞` on an open `O ⊆ ℝ × M` and `z₀ ∈ O`. There are an open
`W ∋ z₀`, `ε > 0` and `Φ` such that for every initial datum `z = (σ, q) ∈ W` the curve
`t ↦ Φ z t` starts at `q`, solves `∂ₜ Φ z t = V (σ + t) (Φ z t)` with `(σ + t, Φ z t) ∈ O` for
`|t| < ε`, and `(z, t) ↦ Φ z t` is jointly `C^∞` on `W × (-ε, ε)`. In particular the initial
data whose solution exists on `(-ε, ε)` form a neighbourhood of `z₀`. -/
theorem exists_smooth_timeDependent_localFlow (hflow : FlowSmoothDependenceStatement.{uE})
    {V : ℝ → (x : M) → TangentSpace I x} {O : Set (ℝ × M)} (hO : IsOpen O)
    (hV : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)) O)
    {z₀ : ℝ × M} (hz₀ : z₀ ∈ O) :
    ∃ W : Set (ℝ × M), IsOpen W ∧ z₀ ∈ W ∧ ∃ ε > (0 : ℝ), ∃ Φ : ℝ × M → ℝ → M,
      (∀ z ∈ W, Φ z 0 = z.2) ∧
      (∀ z ∈ W, ∀ t ∈ Ioo (-ε) ε, (z.1 + t, Φ z t) ∈ O ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) I (Φ z) t ((1 : ℝ →L[ℝ] ℝ).smulRight (V (z.1 + t) (Φ z t)))) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, ℝ)) I ∞
        (fun w : (ℝ × M) × ℝ => Φ w.1 w.2) (W ×ˢ Ioo (-ε) ε) := by
  exact exists_smooth_timeDependent_localFlow_of_flowAt
    (fun f U hU hf x₀ hx₀ => hflow (ℝ × E) f U hU hf x₀ hx₀) hO hV hz₀

omit [CompleteSpace E] in
/-- **Uniqueness of time-dependent integral curves.** For a jointly `C^1` time-dependent field
on a Hausdorff manifold, two solutions of `β' = V s (β s)` on `(a, b)` that agree at one time
agree on `(a, b)`. -/
theorem timeDependent_integralCurve_eqOn [T2Space M] {V : ℝ → (x : M) → TangentSpace I x}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) 1
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle I M)))
    {a b σ : ℝ} (hσ : σ ∈ Ioo a b) {β₁ β₂ : ℝ → M}
    (h₁ : ∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I β₁ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (β₁ s))))
    (h₂ : ∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I β₂ s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (β₂ s))))
    (h : β₁ σ = β₂ σ) : EqOn β₁ β₂ (Ioo a b) := by
  have hlift : ∀ β : ℝ → M, (∀ s ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I β s
      ((1 : ℝ →L[ℝ] ℝ).smulRight (V s (β s)))) →
      IsMIntegralCurveOn (fun s => (s, β s)) (timeDependentSuspension V) (Ioo a b) := by
    intro β hβ s hs
    refine (((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) s).prodMk (hβ s hs)).congr_mfderiv ?_)
      |>.hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring (Prod.ext ?_ ?_)
    · change (1 : ℝ) = (1 : ℝ) • (1 : ℝ)
      rw [one_smul]
    · rfl
  have hsusp : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent 1
      (fun z : ℝ × M => (⟨z, timeDependentSuspension V z⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
    fun z => contMDiffAt_timeDependentSuspension (hV z)
  have heq := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hσ hsusp
    (hlift β₁ h₁) (hlift β₂ h₂) (by simp [h])
  exact fun s hs => congrArg Prod.snd (heq hs)

end TimeDependent

end RicciFlow.Analysis.Manifold
