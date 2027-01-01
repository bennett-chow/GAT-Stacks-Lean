/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216ClosurePrime
import RicciFlow.Bamler.Structure.Box211NashNonpos
import RicciFlow.Bamler.MetricFlow.DualTransport

/-! # Claim 22.9(a) in the (22.5′) form over named children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim 22.9(a) (l.7575–7586) and its
proof (l.7597–7598), from Lemma 22.2 (l.7491–7527) in the corrected (22.5′) form of box #11′.

* `scalar_eq_zero_of_isRicciFlat` (**proved**): `Ric ≡ 0` gives `R ≡ 0` in every chart.
* `box216Claim229a'_of_children` (**proved over children**): `Box216Claim229aStatement'`, over
  the three box #3 children behind `𝒩 ≤ 0` (`NoncollapsedRFLimit.nash_nonpos_of_children`),
  the volume transfer `Box216RegSliceVolumeTransferStatement` and the continuity of `𝒩`,
  `Box216NashSliceContinuityStatement`.

The proof: (a) at regular points, box #11′ at `ε/2` applied to the worldline
`σ ↦ φ_σ⁻¹ φ_t x` (whose `𝓛`-length `Λ` vanishes, since `R = 0`), and the volume transfer
through `φ_s`; (b) at all points, a limit along regular points `x' → x` (dense, by
`regular_iff` and `denseRange`), with the constant `C` of box #11′ doubled so that the open ball
of the limit radius is reached.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal ENNReal

namespace RicciFlow.Bamler.Structure

/-- **`Ric ≡ 0` gives `R ≡ 0`**: the scalar curvature, read in the chart `chartAt x` of the
atlas, is the trace of the vanishing Ricci tensor. -/
theorem scalar_eq_zero_of_isRicciFlat {I : Set ℝ} {𝓜 : Type*} [TopologicalSpace 𝓜]
    {𝓢 : RicciFlow.Geometry.RicciFlowSpacetime I 𝓜} (h : 𝓢.IsRicciFlat) (x : 𝓜) :
    𝓢.scalar x = 0 := by
  unfold RicciFlow.Geometry.RicciFlowSpacetime.scalar
  split_ifs with hd
  · exact Finset.sum_eq_zero fun i _ => h _ (𝓢.chartAt_mem_atlas x) hd _ _ _
  · rfl

/-- **Child: the regular slice volume is at most the `g_X`-volume of the image in `ℛ*_X`.**
Source: proof of Claim 22.9(a), l.7597 (the volume bound (22.5′) of Lemma 22.2, l.7491–7527,
is for `|B(x(s), r) ∩ ℛ_s|_{g_s}`, and the claim reads it as `|B(x(s), r) ∩ ℛ*_X|_{g_X}`
through `ℛ_s ≅ ℛ*_X`, l.7562–7566). *Content:* for every `A ⊆ 𝒳_s`,
`|A ∩ ℛ_s|_{g_s} ≤ |ι⁻¹(φ_s(A))|_{g_X}`. *Why true:* `regSliceVolume` is the supremum of
`Σ_j |U_j|_{g'_{j,s}}` over finitely many atlas charts `φ_j` and open `U_j` with pairwise
disjoint slice images inside `A`. By `regular_metric`, each `φ_j` has a lift
`ψ_j : M'_j → ℛ*_X` with `ι ∘ ψ_j = φ_s ∘ φ_j(·, s)`, a local isometry of the length metrics
`g'_{j,s} → g_X`; `ψ_j` is injective (the chart map, `φ_s` and `ι` are), so by Myers–Steenrod
it is a smooth Riemannian isometry onto an open set, which preserves volume:
`|U_j|_{g'_{j,s}} = |ψ_j(U_j)|_{g_X}`. The sets `ψ_j(U_j)` are pairwise disjoint (the slice
images are) and lie in `ι⁻¹(φ_s(A))`, so the sum is at most the right side. (A chart of
dimension `≠ n` cannot occur: its image is open in `ℛ` and `φ_s` maps it into the
`n`-manifold `ℛ*_X` by a local isometry.) Only the inequality is used here. -/
def Box216RegSliceVolumeTransferStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.regSpacetime.IsRicciFlat → ∀ (S : Box216Star L) (s : L.limit.times)
      (A : Set (L.flow.Slice s)),
      L.regSliceVolume s A ≤
        riemannianVolumeMeasure (𝓡 n) S.R S.g (S.ι ⁻¹' (S.Sm.slice s '' A))

/-- **Child: `x ↦ 𝒩_x(τ)` is continuous on a slice of the limit.** Source: the limit argument
of l.7598 ("The second part follows from the first part via a limit argument"), with Bamler I
(arXiv:2008.07093, Thm 5.9: variation of `𝒩` in the base point) passed to the limit
by Theorem 2.10 (box #3). *Content:* for `t ∈ (-T_∞, 0)` and `τ > 0` with `t - τ ∈ (-T_∞, 0)`,
`x ↦ 𝒩_x(τ)` is continuous on `𝒳_t`. *Why true:* on the rows,
`R ≥ -n / (2 (t + T_i))` (maximum principle), uniformly on `[t - τ, t]` since `T_i → T_∞`;
Bamler I, Thm 5.9 gives `|𝒩_{x₁}(τ) - 𝒩_{x₂}(τ)| ≤ (n / (2τ) + C)^{1/2} d_{W_1}(ν_{x₁;s'},
ν_{x₂;s'})` for points of a common slice and `s' ∈ [t - τ, t)`. Given `x₁, x₂ ∈ 𝒳_t`, pick row
points converging to them within the correspondence (Bamler II, Def 6.10): their kernels at
`s'` converge, so the `W_1`-distances converge; by Theorem 2.10 the entropies converge to
`𝒩_{x₁}(τ)`, `𝒩_{x₂}(τ)`. Hence `|𝒩_{x₁}(τ) - 𝒩_{x₂}(τ)| ≤ (n / (2τ) + C)^{1/2} d_t(x₁, x₂)`
on the limit (its kernels are `W_1`-`1`-Lipschitz). The hypothesis `Ric = 0` is not needed. -/
def Box216NashSliceContinuityStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    L.regSpacetime.IsRicciFlat → ∀ (t : L.limit.times) (τ : ℝ), 0 < τ →
      (t : ℝ) - τ ∈ L.limit.times → Continuous fun x : L.flow.Slice t => L.nash t x τ

/-- **Claim 22.9(a), (22.5′) form** (`Box216Claim229aStatement'`), over the box #3 children
for `𝒩 ≤ 0`, the volume transfer and the continuity of `𝒩`. -/
theorem box216Claim229a'_of_children (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hnull : Box210NullEveryStatement)
    (hvol : Box216RegSliceVolumeTransferStatement)
    (hcont : Box216NashSliceContinuityStatement) : Box216Claim229aStatement' := by
  intro h222' n _ Y₀ τ₀ Tinf L hRic S ε hε
  obtain ⟨c, C, hc, hC, hbox⟩ := h222' n Y₀ τ₀ (ε / 2) (half_pos hε)
  have hscal : ∀ z, L.regSpacetime.scalar z = 0 := scalar_eq_zero_of_isRicciFlat hRic
  -- (a) regular points: box #11′ along the worldline `σ ↦ φ_σ⁻¹ φ_t x`
  have hreg : ∀ (s t : L.limit.times) (hst : s < t), ENNReal.ofReal (ε - s) ≤ Tinf →
      ∀ x : L.flow.Slice t, (⟨t, x⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart →
        ProbabilityMeasure.wassersteinOne
            (⟨Measure.dirac ((S.Sm.slice s).symm (S.Sm.slice t x)), inferInstance⟩ :
              ProbabilityMeasure (L.flow.Slice s))
            (L.flow.kernelProbability s t hst.le x) ≤
          ENNReal.ofReal (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) *
            Real.sqrt ((t : ℝ) - s)) ∧
        ENNReal.ofReal (c * Real.exp (L.nash t x ((t : ℝ) - s)) *
            ((t : ℝ) - s) ^ ((n : ℝ) / 2)) ≤
          riemannianVolumeMeasure (𝓡 n) S.R S.g (S.ι ⁻¹' ball (S.Sm.slice t x)
            (C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s))) := by
    intro s t hst hT x hx
    have hmem : S.Sm.slice t x ∈ range S.ι := (S.regular_iff t x).1 hx
    classical
    let γ : ℝ → L.flow.regularPart := fun σ => if hσ : σ ∈ L.limit.times then
        ⟨⟨⟨σ, hσ⟩, (S.Sm.slice ⟨σ, hσ⟩).symm (S.Sm.slice t x)⟩,
          (S.regular_iff _ _).2 (by rw [IsometryEquiv.apply_symm_apply]; exact hmem)⟩
      else ⟨⟨t, x⟩, hx⟩
    have hγ : ∀ (σ : ℝ) (hσ : σ ∈ L.limit.times), (γ σ : L.flow.SpaceTime) =
        ⟨⟨σ, hσ⟩, (S.Sm.slice ⟨σ, hσ⟩).symm (S.Sm.slice t x)⟩ := fun σ hσ => by
      simp [γ, hσ]
    have hw := (S.worldline γ _ hmem hγ).mono (L.ordConnected.out s.2 t.2)
    have hγt : (γ t : L.flow.SpaceTime) = ⟨t, x⟩ := by
      rw [hγ t t.2]
      simp
    have hγs : (γ s : L.flow.SpaceTime) = ⟨s, (S.Sm.slice s).symm (S.Sm.slice t x)⟩ :=
      hγ s s.2
    have hs0 : (s : ℝ) < 0 := (L.limit.subset s.2).1
    have hTs : ENNReal.ofReal (ε / 2 - s) < Tinf :=
      ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)).trans_le hT
    have h := hbox L s t hst γ x _ hTs hw hγt hγs
    simp only [hscal, mul_zero, intervalIntegral.integral_zero, zero_div, add_zero] at h
    have hN := L.nash_nonpos_of_children hrow hlim hnull t x (sub_pos.2 hst)
    obtain ⟨h1, h2⟩ := h.2 (by linarith)
    refine ⟨h1, h2.trans ((hvol L hRic S s _).trans (le_of_eq ?_))⟩
    rw [IsometryEquiv.image_ball, IsometryEquiv.apply_symm_apply]
  -- (b) all points: a limit along regular points, with `2 C`
  refine ⟨c, 2 * C, hc, by positivity, fun s t hst hT x => ?_⟩
  have hτ : 0 < (t : ℝ) - s := sub_pos.2 hst
  have hNc : Continuous fun x' => L.nash t x' ((t : ℝ) - s) :=
    hcont L hRic t _ hτ (by rw [sub_sub_cancel]; exact s.2)
  have hρc : Continuous fun x' =>
      C * Real.sqrt (1 - L.nash t x' ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s) := by
    fun_prop
  have hρ0 : ∀ x', 0 ≤ C * Real.sqrt (1 - L.nash t x' ((t : ℝ) - s)) *
      Real.sqrt ((t : ℝ) - s) := fun x' => by positivity
  have hρpos : 0 < C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s) := by
    have hN := L.nash_nonpos_of_children hrow hlim hnull t x hτ
    have : 0 < Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) := Real.sqrt_pos.2 (by linarith)
    have : 0 < Real.sqrt ((t : ℝ) - s) := Real.sqrt_pos.2 hτ
    positivity
  let Reg : Set (L.flow.Slice t) := {x' | (⟨t, x'⟩ : L.flow.SpaceTime) ∈ L.flow.regularPart}
  have hReg : Reg = S.Sm.slice t ⁻¹' range S.ι := by
    ext x'
    exact S.regular_iff t x'
  have hdense : Dense Reg := by
    rw [hReg]
    exact S.denseRange.preimage (S.Sm.slice t).toHomeomorph.isOpenMap
  have : (𝓝[Reg] x).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hdense.closure_eq ▸ mem_univ x)
  have hev : ∀ᶠ x' in 𝓝[Reg] x, x' ∈ Reg := self_mem_nhdsWithin
  have hlimf : ∀ {f : L.flow.Slice t → ℝ}, Continuous f →
      Tendsto (fun x' => ENNReal.ofReal (f x')) (𝓝[Reg] x) (𝓝 (ENNReal.ofReal (f x))) :=
    fun hf => (ENNReal.continuous_ofReal.tendsto _).comp
      (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  constructor
  · have key : ∀ x' ∈ Reg,
        ProbabilityMeasure.wassersteinOne
            (⟨Measure.dirac ((S.Sm.slice s).symm (S.Sm.slice t x)), inferInstance⟩ :
              ProbabilityMeasure (L.flow.Slice s))
            (L.flow.kernelProbability s t hst.le x) ≤
          ENNReal.ofReal (2 * dist x' x + C * Real.sqrt (1 - L.nash t x' ((t : ℝ) - s)) *
            Real.sqrt ((t : ℝ) - s)) := by
      intro x' hx'
      have hd : ProbabilityMeasure.wassersteinOne
            (⟨Measure.dirac ((S.Sm.slice s).symm (S.Sm.slice t x)), inferInstance⟩ :
              ProbabilityMeasure (L.flow.Slice s))
            ⟨Measure.dirac ((S.Sm.slice s).symm (S.Sm.slice t x')), inferInstance⟩ =
          edist x' x := by
        rw [edist_comm]
        exact (ProbabilityMeasure.wassersteinOne_dirac_dirac _ _).trans (by
          rw [IsometryEquiv.edist_eq, IsometryEquiv.edist_eq])
      have hk := wassersteinOne_kernel_le_edist L.flow s t hst.le x' x
      have h1 := (hreg s t hst hT x' hx').1
      calc _ ≤ _ := ProbabilityMeasure.wassersteinOne_triangle _
              (⟨Measure.dirac ((S.Sm.slice s).symm (S.Sm.slice t x')), inferInstance⟩ :
                ProbabilityMeasure (L.flow.Slice s)) _
        _ ≤ _ := add_le_add le_rfl (ProbabilityMeasure.wassersteinOne_triangle _
              (L.flow.kernelProbability s t hst.le x') _)
        _ ≤ edist x' x + (ENNReal.ofReal (C * Real.sqrt (1 - L.nash t x' ((t : ℝ) - s)) *
              Real.sqrt ((t : ℝ) - s)) + edist x' x) := by
          rw [hd]
          exact add_le_add le_rfl (add_le_add h1 hk)
        _ = _ := by
          rw [two_mul, ENNReal.ofReal_add (by positivity) (hρ0 x'),
            ENNReal.ofReal_add dist_nonneg dist_nonneg, ← edist_dist]
          ring
    have hW := ge_of_tendsto (hlimf (f := fun x' => 2 * dist x' x +
        C * Real.sqrt (1 - L.nash t x' ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s))
        (by fun_prop)) (by filter_upwards [hev] with x' hx' using key x' hx')
    refine hW.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [dist_self, mul_zero, zero_add]
    nlinarith
  · have hev2 : ∀ᶠ x' in 𝓝[Reg] x,
        C * Real.sqrt (1 - L.nash t x' ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s) + dist x' x <
          2 * C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s) := by
      refine Tendsto.eventually_lt_const (v := C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) *
        Real.sqrt ((t : ℝ) - s) + dist x x) ?_
        (((hρc.add (continuous_id.dist continuous_const)).continuousAt.tendsto).mono_left
          nhdsWithin_le_nhds)
      rw [dist_self, add_zero]
      nlinarith
    refine le_of_tendsto (hlimf (f := fun x' => c * Real.exp (L.nash t x' ((t : ℝ) - s)) *
        ((t : ℝ) - s) ^ ((n : ℝ) / 2)) (by fun_prop)) ?_
    filter_upwards [hev, hev2] with x' hx' hlt
    refine (hreg s t hst hT x' hx').2.trans (measure_mono (preimage_mono (ball_subset_ball' ?_)))
    rw [IsometryEquiv.dist_eq]
    exact hlt.le

end RicciFlow.Bamler.Structure
