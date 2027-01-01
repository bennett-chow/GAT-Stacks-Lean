/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box216Claim229aNullAtNash
import RicciFlow.Bamler.Structure.Box216Claim229aPrime

/-! # Claim 22.9(a) in the (22.5′) form, over the per-limit null condition

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim 22.9(a) (l.7575–7586) and its
proof (l.7597–7598). The proof needs `𝒩 ≤ 0` and the continuity of `x ↦ 𝒩_x(τ)` on the
limit `L` at hand, and these need only the null condition of a limit with the same flow and
Nash entropy as `L` (l.608 along a subsequence, Theorem 15.28(b)); no global null statement.

* `box216Claim229a'_at` (**proved**): the conclusion of `Box216Claim229aStatement'` for one `L`,
  given `𝒩 ≤ 0` and the slice continuity of `𝒩` for that `L`, with box #11′ and `hvol`. The
  proof is that of `box216Claim229a'_of_children`.
* `Box216SubseqNullAtStatement`: every limit has a subsequence limit with its null condition.
* `box216Claim229a'_of_subseqNullAt` (**proved over `hrow`, `hlim`, `hsub`, `hvol`**).
* `box216Claim229a'_of_nullAt` (**proved over `hrow`, `hlim`, `hcov`, `hmass`, `hvol`**): the
  nullity source is `exists_nullAt_subseq` (Theorem 15.28(b) along the `Lem_tdrrm`
  subsequence), valid for every `T_∞`. Since `L.subseq κ` has the flow and Nash entropy of `L`
  (`subseq_flow`, `subseq_nash`, both `rfl`), its `𝒩 ≤ 0` and continuity are those of `L`.

`Box210NullEveryStatement`, `Box216NashSliceContinuityStatement`, `Thm214Nash` and
`Thm1528NullSliceEveryStatement` are not used.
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

/-- **Claim 22.9(a), (22.5′) form, for one limit**, from `𝒩 ≤ 0` and the slice continuity of
`𝒩` on that limit (the proof of `box216Claim229a'_of_children`). -/
theorem box216Claim229a'_at (h222' : BamStructBoxes.bamStruct_lemma_22_2_worldline_Statement')
    (hvol : Box216RegSliceVolumeTransferStatement) {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ}
    {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf) (hRic : L.regSpacetime.IsRicciFlat)
    (S : Box216Star L)
    (hNL : ∀ (t : L.limit.times) (x : L.flow.Slice t) (τ : ℝ), 0 < τ → L.nash t x τ ≤ 0)
    (hcontL : ∀ (t : L.limit.times) (τ : ℝ), 0 < τ → (t : ℝ) - τ ∈ L.limit.times →
      Continuous fun x : L.flow.Slice t => L.nash t x τ) :
    ∀ ε > (0 : ℝ), ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (s t : L.limit.times) (hst : s < t), ENNReal.ofReal (ε - s) ≤ Tinf →
      ∀ x : L.flow.Slice t,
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
  intro ε hε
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
    have hN := hNL t x _ (sub_pos.2 hst)
    obtain ⟨h1, h2⟩ := h.2 (by linarith)
    refine ⟨h1, h2.trans ((hvol L hRic S s _).trans (le_of_eq ?_))⟩
    rw [IsometryEquiv.image_ball, IsometryEquiv.apply_symm_apply]
  -- (b) all points: a limit along regular points, with `2 C`
  refine ⟨c, 2 * C, hc, by positivity, fun s t hst hT x => ?_⟩
  have hτ : 0 < (t : ℝ) - s := sub_pos.2 hst
  have hNc : Continuous fun x' => L.nash t x' ((t : ℝ) - s) :=
    hcontL t _ hτ (by rw [sub_sub_cancel]; exact s.2)
  have hρc : Continuous fun x' =>
      C * Real.sqrt (1 - L.nash t x' ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s) := by
    fun_prop
  have hρ0 : ∀ x', 0 ≤ C * Real.sqrt (1 - L.nash t x' ((t : ℝ) - s)) *
      Real.sqrt ((t : ℝ) - s) := fun x' => by positivity
  have hρpos : 0 < C * Real.sqrt (1 - L.nash t x ((t : ℝ) - s)) * Real.sqrt ((t : ℝ) - s) := by
    have hN := hNL t x _ hτ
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

/-- **Child: every limit has a subsequence limit with its own null condition** (Bamler III,
l.608 for `𝒮*(κ)`, Theorem 15.28(b), `Thm_SS_dimension_bound_limit`, l.4988–5016, along the
subsequence `κ` of `Lem_tdrrm`, l.4741–4761). *Content:* for every `L` (any `T_∞`) there is a
strictly increasing `κ` with `NoncollapsedRFLimitNullAt (L.subseq κ hκ)`: `ν_{x;s}(𝒮*(κ)_s) = 0`
for every limit point `x` at time `t` and limit time `s < t`.
*Why true:* proved by `exists_nullAt_subseq` from the uniform `Δ = 3` cover of `𝒮*(κ)` at every
time (`NoncollapsedRFLimitSubseqStarCoverUnifStatement`) and the pole mass bound
`μ_{∞,t}(P*(q; r) ∩ 𝒳_t) ≤ C r^n` (`NoncollapsedRFLimitPoleMassStatement`): the cover has
`≤ C r^{-n+1-η}` neighbourhoods of mass `≤ C r^n` each after the kernel bound, so the mass is
`≤ C r^{1-η} → 0`. *Refute pass:* the statement does not ask for `𝒮*(L)` itself (whose
definition depends on the full sequence) nor for `s = t` (where `ν_{x;t} = δ_x` would charge a
singular `x`); `T_∞ = ⊤` is not needed, the limit times are `(-T_∞, 0)` in every case. -/
def Box216SubseqNullAtStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∃ (κ : ℕ → ℕ) (hκ : StrictMono κ), NoncollapsedRFLimitNullAt (L.subseq κ hκ)

/-- **The subsequence null condition from the cover and the pole mass** (`exists_nullAt_subseq`). -/
theorem box216SubseqNullAt_of_children (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement)
    (hmass : NoncollapsedRFLimitPoleMassStatement) : Box216SubseqNullAtStatement :=
  fun L => exists_nullAt_subseq hcov hmass L

/-- **Claim 22.9(a), (22.5′) form** (`Box216Claim229aStatement'`), over the box #3 children
`hrow`, `hlim`, the subsequence null condition and the volume transfer. `𝒩 ≤ 0` and the
continuity of `𝒩` are read on `L.subseq κ`, whose flow and Nash entropy are those of `L`. -/
theorem box216Claim229a'_of_subseqNullAt (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement) (hsub : Box216SubseqNullAtStatement)
    (hvol : Box216RegSliceVolumeTransferStatement) : Box216Claim229aStatement' := by
  intro h222' n _ Y₀ τ₀ Tinf L hRic S
  obtain ⟨κ, hκ, hnκ⟩ := hsub L
  exact box216Claim229a'_at h222' hvol L hRic S
    (fun t x τ hτ => box216NashNonposOfNullAt hrow hlim (L.subseq κ hκ) hnκ t x τ hτ)
    (fun t τ hτ hs => box216NashSliceContinuityOfNullAt hrow hlim (L.subseq κ hκ) hnκ t τ hτ hs)

/-- **Claim 22.9(a), (22.5′) form** (`Box216Claim229aStatement'`), over `hrow`, `hlim`, the
uniform subsequence cover, the pole mass bound and the volume transfer. -/
theorem box216Claim229a'_of_nullAt (hrow : Box210RowNashStatement)
    (hlim : Box210IntrinsicConvergenceStatement)
    (hcov : NoncollapsedRFLimitSubseqStarCoverUnifStatement)
    (hmass : NoncollapsedRFLimitPoleMassStatement)
    (hvol : Box216RegSliceVolumeTransferStatement) : Box216Claim229aStatement' :=
  box216Claim229a'_of_subseqNullAt hrow hlim (box216SubseqNullAt_of_children hcov hmass) hvol

end RicciFlow.Bamler.Structure
