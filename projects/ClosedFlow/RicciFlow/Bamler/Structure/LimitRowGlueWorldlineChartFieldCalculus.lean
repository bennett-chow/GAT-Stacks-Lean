/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.Instances.Icc

/-! # The field `-(d_zΨ)⁻¹ ∂_σΨ` of a space-time map into a manifold

For a map `Ψ : ℝ × F → N` into a manifold modelled on `E`, with `d_zΨ(q) = dΨ(q) ∘ inr`
invertible on an open set `V`, the field `X(q) = -(d_zΨ(q))⁻¹ dΨ(q)(1, 0)`
(`wcfField`) satisfies `dΨ(q)(1, X q) = 0` on `V` (`wcfField_spec`), is `C¹` at each point of
`V` where `Ψ` is smooth (`wcfField_contDiffAt`: in a fixed chart `e` about `Ψ q₀`,
`X = -(D_z(e ∘ Ψ))⁻¹ ∂_σ(e ∘ Ψ)` near `q₀`), hence Lipschitz on compact convex subsets of `V`
(`wcf_lipschitzOnWith`). `wcf_norm_le` is the bound `|X| ≤ δ` from coercivity of the pulled
back metric and smallness of the mixed coefficient `g(∂_σΨ, d_zΨ ·)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology NNReal
namespace RicciFlow.Bamler.Structure

section Algebra

variable {F W : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup W] [Module ℝ W]
  [TopologicalSpace W] [IsTopologicalAddGroup W] [ContinuousSMul ℝ W]

/-- **Invertibility from injectivity** in equal finite dimensions. -/
theorem wcf_isInvertible_of_injective [FiniteDimensional ℝ F] [FiniteDimensional ℝ W]
    [T2Space W] {A : F →L[ℝ] W}
    (hdim : Module.finrank ℝ F = Module.finrank ℝ W) (hinj : Function.Injective A) :
    A.IsInvertible := by
  refine ⟨((A : F →ₗ[ℝ] W).linearEquivOfInjective hinj hdim).toContinuousLinearEquiv, ?_⟩
  ext v
  rfl

/-- **Invertibility from coercivity** in equal finite dimensions. -/
theorem wcf_isInvertible_of_coercive [FiniteDimensional ℝ F] [FiniteDimensional ℝ W] [T2Space W]
    {A : F →L[ℝ] W} {G : W →L[ℝ] W →L[ℝ] ℝ} {cc : ℝ} (hcc : 0 < cc)
    (hdim : Module.finrank ℝ F = Module.finrank ℝ W)
    (h : ∀ v, cc * ‖v‖ ^ 2 ≤ G (A v) (A v)) : A.IsInvertible := by
  refine wcf_isInvertible_of_injective hdim ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := h v
  rw [hv, map_zero] at h1
  have h2 : ‖v‖ ^ 2 ≤ 0 := by
    by_contra hc
    push Not at hc
    linarith [mul_pos hcc hc]
  have h3 : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.1 h3

omit [IsTopologicalAddGroup W] [ContinuousSMul ℝ W] in
/-- **The bound `|X| ≤ δ`**: if `A X = -b`, `cc |X|² ≤ G(A X, A X)` and
`|G(b, A u)| ≤ cc δ` for `|u| ≤ 1`, then `|X| ≤ δ`. -/
theorem wcf_norm_le {G : W →L[ℝ] W →L[ℝ] ℝ} {A : F →L[ℝ] W} {b : W} {X : F} {cc δ : ℝ}
    (hcc : 0 < cc) (hδ : 0 ≤ δ) (hAX : A X = -b) (hlow : cc * ‖X‖ ^ 2 ≤ G (A X) (A X))
    (htime : ∀ u : F, ‖u‖ ≤ 1 → |G b (A u)| ≤ cc * δ) : ‖X‖ ≤ δ := by
  by_cases hX : X = 0
  · rw [hX, norm_zero]
    exact hδ
  have hn : 0 < ‖X‖ := norm_pos_iff.2 hX
  set u : F := ‖X‖⁻¹ • X with hu
  have hun : ‖u‖ ≤ 1 := by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hXu : X = ‖X‖ • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hAXu : A X = ‖X‖ • A u := by
    conv_lhs => rw [hXu]
    rw [map_smul]
  have hb : G (A X) (A X) = -(‖X‖ * G b (A u)) := by
    calc G (A X) (A X) = G (-b) (‖X‖ • A u) := by rw [← hAXu, hAX]
      _ = -(‖X‖ * G b (A u)) := by
        simp
  have ht := htime u hun
  have h1 : cc * ‖X‖ ^ 2 ≤ ‖X‖ * (cc * δ) := by
    rw [hb] at hlow
    have := neg_abs_le (G b (A u))
    nlinarith
  by_contra hc
  push Not at hc
  nlinarith [mul_pos hcc hn]

end Algebra

section Field

variable {F E N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace N] [ChartedSpace E N]

variable (E) in
/-- The spatial derivative `d_zΨ(q) = dΨ(q) ∘ inr` of a space-time map into a manifold. -/
def wcfSpaceDeriv (Ψ : ℝ × F → N) (q : ℝ × F) : F →L[ℝ] TangentSpace 𝓘(ℝ, E) (Ψ q) :=
  (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q).comp (ContinuousLinearMap.inr ℝ ℝ F)

variable (E) in
/-- The field `X(q) = -(d_zΨ(q))⁻¹ dΨ(q)(1, 0)`. -/
def wcfField (Ψ : ℝ × F → N) (q : ℝ × F) : F :=
  -(wcfSpaceDeriv E Ψ q).inverse (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q ((1 : ℝ), (0 : F)))

/-- `d_zΨ(q) X(q) = -dΨ(q)(1, 0)` where `d_zΨ(q)` is invertible. -/
theorem wcfSpaceDeriv_wcfField {Ψ : ℝ × F → N} {q : ℝ × F}
    (h : (wcfSpaceDeriv E Ψ q).IsInvertible) :
    wcfSpaceDeriv E Ψ q (wcfField E Ψ q) =
      -mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q ((1 : ℝ), (0 : F)) := by
  rw [wcfField, map_neg, h.self_apply_inverse]

/-- `dΨ(q)(1, X q) = 0` where `d_zΨ(q)` is invertible. -/
theorem wcfField_spec {Ψ : ℝ × F → N} {q : ℝ × F} (h : (wcfSpaceDeriv E Ψ q).IsInvertible) :
    mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q ((1 : ℝ), wcfField E Ψ q) = 0 := by
  have h1 : ((1 : ℝ), wcfField E Ψ q) = ((1 : ℝ), (0 : F)) + ((0 : ℝ), wcfField E Ψ q) := by
    simp
  have h2 : mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q ((1 : ℝ), wcfField E Ψ q) =
      mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q ((1 : ℝ), (0 : F)) +
        wcfSpaceDeriv E Ψ q (wcfField E Ψ q) :=
    (congrArg (fun v : ℝ × F => mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q v) h1).trans
      (map_add (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q) _ _)
  rw [h2, wcfSpaceDeriv_wcfField h]
  exact add_neg_cancel _

/-- The spatial slice derivative is `d_zΨ`. -/
theorem wcf_mfderiv_slice_right {Ψ : ℝ × F → N} {σ : ℝ} {z : F}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ (σ, z)) (v : F) :
    mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) (fun z' => Ψ (σ, z')) z v = wcfSpaceDeriv E Ψ (σ, z) v := by
  have hi : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × F) (fun z' : F => (σ, z')) z
      (ContinuousLinearMap.inr ℝ ℝ F) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const σ z).prodMk (hasFDerivAt_id z))
  rw [show (fun z' => Ψ (σ, z')) = Ψ ∘ (fun z' : F => (σ, z')) from rfl,
    (h.hasMFDerivAt.comp z hi).mfderiv]
  rfl

/-- The time slice derivative at `1` is `dΨ(1, 0)`. -/
theorem wcf_mfderiv_slice_left {Ψ : ℝ × F → N} {σ : ℝ} {z : F}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ (σ, z)) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun σ' => Ψ (σ', z)) σ 1 =
      mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ (σ, z) ((1 : ℝ), (0 : F)) := by
  have hi : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × F) (fun σ' : ℝ => (σ', z)) σ
      (ContinuousLinearMap.inl ℝ ℝ F) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id σ).prodMk (hasFDerivAt_const z σ))
  rw [show (fun σ' => Ψ (σ', z)) = Ψ ∘ (fun σ' : ℝ => (σ', z)) from rfl,
    (h.hasMFDerivAt.comp σ hi).mfderiv]
  rfl

/-- The chain rule through the chart `e` at `Ψ q₀`, pointwise. -/
theorem wcf_fderiv_chart_apply [IsManifold 𝓘(ℝ, E) 1 N] {Ψ : ℝ × F → N} {q q₀ : ℝ × F}
    (hs : Ψ q ∈ (chartAt E (Ψ q₀)).source)
    (hΨ : MDifferentiableAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q) (v : ℝ × F) :
    @Eq E (fderiv ℝ (extChartAt 𝓘(ℝ, E) (Ψ q₀) ∘ Ψ) q v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) (Ψ q₀)) (Ψ q)
        (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q v)) := by
  have h1 := (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hs).hasMFDerivAt
  have h3 := (h1.comp q hΨ.hasMFDerivAt).mfderiv
  have h4 := DFunLike.congr_fun h3 v
  rw [mfderiv_eq_fderiv] at h4
  exact h4

/-- **The field is `C¹`** at each point of an open set where `Ψ` is `C²` and `d_zΨ` is
invertible: near `q₀` it agrees with `-(D_z(e ∘ Ψ))⁻¹ ∂_σ(e ∘ Ψ)` for the chart `e` at
`Ψ q₀`. -/
theorem wcfField_contDiffAt [FiniteDimensional ℝ F] [FiniteDimensional ℝ E]
    [IsManifold 𝓘(ℝ, E) 2 N]
    (hdim : Module.finrank ℝ F = Module.finrank ℝ E) {Ψ : ℝ × F → N} {V : Set (ℝ × F)}
    (hV : IsOpen V) (hΨ : ∀ q ∈ V, ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) 2 Ψ q)
    (hA : ∀ q ∈ V, (wcfSpaceDeriv E Ψ q).IsInvertible) {q₀ : ℝ × F} (hq₀ : q₀ ∈ V) :
    ContDiffAt ℝ 1 (wcfField E Ψ) q₀ := by
  set e := extChartAt 𝓘(ℝ, E) (Ψ q₀) with he
  set Φ : ℝ × F → E := e ∘ Ψ with hΦ
  set S := (chartAt E (Ψ q₀)).source with hS
  have hsrc : S ∈ 𝓝 (Ψ q₀) :=
    (chartAt E (Ψ q₀)).open_source.mem_nhds (mem_chart_source E (Ψ q₀))
  have hW : ∀ᶠ q in 𝓝 q₀, q ∈ V ∧ Ψ q ∈ S :=
    Filter.Eventually.and (f := 𝓝 q₀) (hV.mem_nhds hq₀)
      ((hΨ q₀ hq₀).continuousAt.preimage_mem_nhds hsrc)
  have hesrc : ∀ q, Ψ q ∈ S → Ψ q ∈ e.source := by
    intro q hq
    rw [he, extChartAt_source]
    exact hq
  -- the derivative of `Φ` near `q₀`, pointwise
  have hchain : ∀ q, q ∈ V → Ψ q ∈ S → ∀ v : ℝ × F, @Eq E (fderiv ℝ Φ q v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (Ψ q) (mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q v)) :=
    fun q hqV hqs v =>
      wcf_fderiv_chart_apply hqs ((hΨ q hqV).mdifferentiableAt two_ne_zero) v
  have hT : ∀ q, Ψ q ∈ S → (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (Ψ q)).IsInvertible :=
    fun q hq => isInvertible_mfderiv_extChartAt (hesrc q hq)
  set L : ℝ × F → F →L[ℝ] E := fun q => (fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ F)
    with hL
  have hLinv : ∀ q, q ∈ V → Ψ q ∈ S → (L q).IsInvertible := by
    intro q hqV hqs
    refine wcf_isInvertible_of_injective hdim fun v₁ v₂ h12 => ?_
    have h3 : @Eq E (fderiv ℝ Φ q ((0 : ℝ), v₁)) (fderiv ℝ Φ q ((0 : ℝ), v₂)) := h12
    rw [hchain q hqV hqs, hchain q hqV hqs] at h3
    exact (hA q hqV).injective ((hT q hqs).injective h3)
  -- `Φ` is `C²` at `q₀`
  have hΦ2 : ContDiffAt ℝ 2 Φ q₀ :=
    contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (n := 2) (mem_chart_source E (Ψ q₀))).comp q₀ (hΨ q₀ hq₀))
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ Φ) q₀ := hΦ2.fderiv_right (by norm_num)
  have hLc : ContDiffAt ℝ 1 L q₀ := hfd.clm_comp contDiffAt_const
  obtain ⟨e₀, he₀⟩ := hLinv q₀ hq₀ (mem_chart_source E (Ψ q₀))
  have hinv : ContDiffAt ℝ 1 ContinuousLinearMap.inverse (L q₀) := by
    rw [← he₀]
    exact contDiffAt_map_inverse e₀
  set Y : ℝ × F → F := fun q => -(L q).inverse (fderiv ℝ Φ q ((1 : ℝ), (0 : F))) with hY
  have hYc : ContDiffAt ℝ 1 Y q₀ :=
    ((hinv.comp q₀ hLc).clm_apply (hfd.clm_apply contDiffAt_const)).neg
  refine hYc.congr_of_eventuallyEq ?_
  filter_upwards [hW] with q hq
  have hx := wcfSpaceDeriv_wcfField (hA q hq.1)
  have hx' : mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q ((0 : ℝ), -wcfField E Ψ q) =
      mfderiv 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) Ψ q ((1 : ℝ), (0 : F)) := by
    change wcfSpaceDeriv E Ψ q (-wcfField E Ψ q) = _
    rw [map_neg, hx, neg_neg]
  have key : (L q).inverse (fderiv ℝ Φ q ((1 : ℝ), (0 : F))) = -wcfField E Ψ q := by
    rw [(hLinv q hq.1 hq.2).inverse_apply_eq]
    change @Eq E (fderiv ℝ Φ q ((1 : ℝ), (0 : F))) (fderiv ℝ Φ q ((0 : ℝ), -wcfField E Ψ q))
    rw [hchain q hq.1 hq.2, hchain q hq.1 hq.2, hx']
  rw [hY]
  dsimp only
  rw [key, neg_neg]

end Field

/-- **Lipschitz on a compact convex set** from `C¹` at every point of an open neighbourhood. -/
theorem wcf_lipschitzOnWith {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {X : F → G} {V K : Set F} (hV : IsOpen V)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKV : K ⊆ V)
    (hX : ∀ q ∈ V, ContDiffAt ℝ 1 X q) : ∃ C : ℝ≥0, LipschitzOnWith C X K := by
  have hon : ContDiffOn ℝ 1 X V := fun q hq => (hX q hq).contDiffWithinAt
  have hcont : ContinuousOn (fderiv ℝ X) V := hon.continuousOn_fderiv_of_isOpen hV le_rfl
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hcont.mono hKV)
  refine ⟨C.toNNReal, hKc.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun q hq => (hX q (hKV hq)).differentiableAt one_ne_zero) (fun q hq => ?_)⟩
  rw [← NNReal.coe_le_coe, coe_nnnorm]
  exact (hC q hq).trans (Real.le_coe_toNNReal C)

end RicciFlow.Bamler.Structure
