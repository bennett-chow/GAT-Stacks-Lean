/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.LocalParametricStability

/-! Joint continuity of individually supplied reference solutions. -/
noncomputable section
open Set Filter Topology Function
open scoped ContDiff

namespace ParametricODE

/-- Individually supplied solutions of one local `C¹` field depend jointly continuously on
arbitrary continuous initial data throughout a common closed interval. -/
theorem continuous_reference_family {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set ℝ} {Ω : Set E} (hJ : IsOpen J) (hΩ : IsOpen Ω)
    {a b : ℝ} (hab : a ≤ b) (hIJ : Icc a b ⊆ J)
    {F : ℝ → E → E} (hF : ContDiffOn ℝ 1 (uncurry F) (J ×ˢ Ω))
    {ξ : P → E} (hξ : Continuous ξ) {γ : P → ℝ → E}
    (hγ : ∀ p, IsIntegralCurveOn (γ p) F (Icc a b))
    (hinit : ∀ p, γ p a = ξ p)
    (hstay : ∀ p t, t ∈ Icc a b → γ p t ∈ Ω) :
    Continuous (fun q : P × Icc a b => γ q.1 q.2) := by
  have hc (p : P) : ContinuousOn (γ p) (Icc a b) :=
    fun t ht => (hγ p t ht).continuousWithinAt
  have hu (p : P) : TendstoUniformlyOn γ (γ p) (𝓝 p) (Icc a b) := by
    have hi : TendstoUniformlyOn (fun q (_ : Unit) => γ q a)
        (fun _ : Unit => γ p a) (𝓝 p) {()} := by
      rw [tendstoUniformlyOn_singleton_iff_tendsto]
      simpa only [hinit] using hξ.continuousAt.tendsto (x := p)
    have h := (integralCurve_tendstoUniformlyOn_of_local_compact hJ hΩ hab hIJ
      (v := fun _ : P => F) (vInf := F)
      (fun _ q hq => (hF.contDiffAt ((hJ.prod hΩ).mem_nhds hq)).differentiableAt one_ne_zero)
      hF (fun _ _ _ u hu => Eventually.of_forall (fun _ _ _ => refl_mem_uniformity hu))
      (fun _ _ _ u hu => Eventually.of_forall (fun _ _ _ => refl_mem_uniformity hu))
      isCompact_singleton (fun p _ _ => hγ p) (fun _ _ => hγ p)
      ((hc p).comp continuousOn_snd (fun q hq => hq.2))
      (fun _ _ t ht => hstay p t ht) hi).1
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with q hq
    intro t ht
    exact hq ((), t) ⟨rfl, ht⟩
  rw [continuous_iff_continuousAt]
  intro q
  have he := tendstoUniformlyOn_iff_tendsto.mp (hu q.1)
  have hpair : Tendsto (fun r : P × Icc a b => (r.1, (r.2 : ℝ))) (𝓝 q)
      (𝓝 q.1 ×ˢ 𝓟 (Icc a b)) :=
    continuous_fst.continuousAt.tendsto.prodMk
      (tendsto_principal.mpr (Eventually.of_forall (fun r : P × Icc a b => r.2.property)))
  have hlim : Tendsto (fun r : P × Icc a b => γ q.1 r.2) (𝓝 q) (𝓝 (γ q.1 q.2)) :=
    ((hc q.1).domRestrict.comp continuous_snd).continuousAt
  exact hlim.congr_uniformity (he.comp hpair)

/-- The joint reference-continuity hypothesis for compact-tube continuation follows from
individual solution laws and continuous initial data; the initial set itself need not be compact. -/
theorem continuousOn_reference_family {P E : Type*} [TopologicalSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set ℝ} {Ω : Set E} {K : Set P} (hJ : IsOpen J) (hΩ : IsOpen Ω)
    {a b : ℝ} (hab : a ≤ b) (hIJ : Icc a b ⊆ J)
    {F : ℝ → E → E} (hF : ContDiffOn ℝ 1 (uncurry F) (J ×ˢ Ω))
    {ξ : P → E} (hξ : ContinuousOn ξ K) {γ : P → ℝ → E}
    (hγ : ∀ p ∈ K, IsIntegralCurveOn (γ p) F (Icc a b))
    (hinit : ∀ p ∈ K, γ p a = ξ p)
    (hstay : ∀ p ∈ K, ∀ t ∈ Icc a b, γ p t ∈ Ω) :
    ContinuousOn (uncurry γ) (K ×ˢ Icc a b) := by
  have hc := continuous_reference_family hJ hΩ hab hIJ hF hξ.domRestrict
    (fun p : K => hγ p p.property) (fun p : K => hinit p p.property)
    (fun (p : K) t ht => hstay p p.property t ht)
  rw [continuousOn_iff_continuous_domRestrict]
  exact hc.comp
    ((continuous_subtype_val.fst.subtype_mk (fun q => q.property.1)).prodMk
      (continuous_subtype_val.snd.subtype_mk (fun q => q.property.2)))

end ParametricODE
