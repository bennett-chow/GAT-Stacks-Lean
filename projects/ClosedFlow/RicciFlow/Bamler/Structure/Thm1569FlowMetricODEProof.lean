/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569FlowMapMetricProof
import RicciFlow.Bamler.Structure.Thm1569FlowMapSmoothProof

/-! # Theorem 15.69, (FG-ode): reduction to the base time (J778)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69, (15.70) (l.5585), proof
l.5730–5732.

`Thm1569FlowMetricODEStatement` (`Thm1569FlowMapMetricProof.lean`) asks, for a coherent family
`Ψ_σ : ℛ_t → ℛ_σ` (`σ < 0`) along flow lines of `∂_𝔱 - ∇f`, for the derivative of
`y(σ) = g_σ(dΨ_σ v, dΨ_σ w)` at every `σ < 0`. It is closed here in
`thm1569FlowMetricODE_of_base` over the same claim at the base time `σ = t` only:

* `Thm1569FlowMetricODEBaseStatement` (fg-base, below): `y'(t) = y(t)/t`.

## The argument (proved here)

Fix `σ < 0`. Completeness (`Thm1569Complete`) gives a flow line `Γ_p` through every point `p` of
the slice manifold at `σ`; put `Ψ'_τ p := Γ_p(τ)`, a family from the base time `σ`, smooth by
(FM-s) (`thm1569FlowMapSmooth`, J768). Uniqueness of flow lines (`thm1569_flowLine_eqOn`) gives
the cocycle `Ψ_τ = Ψ'_τ ∘ Ψ_σ` for all `τ < 0`, and the chain rule gives
`dΨ_τ = dΨ'_τ ∘ dΨ_σ`. So `y` is the scalar of the family `Ψ'` at `p = Ψ_σ z` with vectors
`dΨ_σ v, dΨ_σ w`, and (fg-base) for `Ψ'` at its base time `σ` is the claim at `σ`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **(fg-base) The pulled-back metric along the flow, at the base time** (TeX l.5585, (15.70)).
In the setting of `Thm1569FlowMetricODEStatement`, for `t < 0` and a coherent family of smooth
maps `Ψ_σ : ℛ_t → ℛ_σ` (`σ < 0`) along flow lines of `∂_𝔱 - ∇f`, the scalar
`y(σ) = g_σ(dΨ_σ v, dΨ_σ w)` has derivative `y(t)/t` at the base time `σ = t`.

*Why true.* This is the case `σ = t` of `Thm1569FlowMetricODEStatement`. Take a regular chart `c`
around `z` with `t` an interior chart time and `Θ_σ` the chart flow of `-∇_{g_σ} f` from time `t`
(`exists_smooth_timeDependent_localFlow_fd`, as in `thm1569FlowSmoothLocal`). By uniqueness of
flow lines, near `z` and for `σ` near `t`, `Ψ_σ ∘ ι_t = ι_σ ∘ Θ_σ` (`ι_σ = c(·, σ)` the slice
maps), so `y(σ) = G_σ(Θ_σ p)(DΘ_σ u, DΘ_σ u')` with `G` the chart metric and `u, u'` the chart
vectors of `v, w`. The variational equation `∂_σ DΘ_σ|_{σ=t} = D(-∇f)` gives
`y'(t) = (∂_σ G + L_{-∇f} G)(u, u') = (-2Ric - 2∇²f)(u, u')` (Ricci flow in the chart,
Definition 9.11 (2); `L_{∇f} G = 2∇²f`), which by `Thm1569SolitonEq` (`τ = -t`) is
`-G(u, u')/τ = y(t)/t`. Split: (fg-1) the chart Lie-derivative formula with `hessFun`
(`hessFun_eq_chartForm_at`, J758) for a smooth time-dependent metric and field, ~100 lines;
(fg-1u) `Ψ_σ ∘ ι_t = ι_σ ∘ Θ_σ` near `z` (`thm1569_flowLine_eqOn`, `thm1569FlowSmoothLocal`), ~60;
(fg-3) slice/chart transport (`SliceManifold.inner_metric_eq`), `∂_σ G = -2Ric`, the soliton
identity, ~60. -/
def Thm1569FlowMetricODEBaseStatement (n Δ : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  CanonicalSplittingRegularity.{u} n Δ → 4 ≤ Δ →
  ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y), Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → Thm1569WindowSetting Z φ R C →
      ∀ x₀ : R.flow.SpaceTime, (x₀.time : ℝ) = 0 → ∀ W : ℝ, Thm1569CaseB E R x₀ W →
        Thm1569SolitonEq R.flow n x₀ → Thm1569ScalarEq R.flow n x₀ W →
        Thm1569KernelIdentity R.flow n x₀ → Thm1569Complete R.flow n x₀ →
        ∀ t : ℝ, t < 0 →
        ∀ Ψ : ∀ σ : ℝ, σ < 0 → SliceManifold R.flow t n → SliceManifold R.flow σ n,
          Thm1569FlowFamilyLines R n x₀ t Ψ →
          (∀ (σ : ℝ) (hσ : σ < 0), ContMDiff (𝓡 n) (𝓡 n) ∞ (Ψ σ hσ)) →
          ∀ (z : SliceManifold R.flow t n) (v w : TangentSpace (𝓡 n) z),
            HasDerivAt (thm1569FlowMetricValue R n t Ψ z v w)
              (thm1569FlowMetricValue R n t Ψ z v w t / t) t

/-- **(FG-ode) over (fg-base).** The family restarted at `σ` (completeness, (FM-s)) satisfies the
cocycle `Ψ_τ = Ψ'_τ ∘ Ψ_σ` (uniqueness of flow lines), so the scalar of `Ψ` is the scalar of
`Ψ'` and the base-time claim for `Ψ'` is the claim at `σ`. -/
theorem thm1569FlowMetricODE_of_base {n Δ : ℕ}
    (hbase : Thm1569FlowMetricODEBaseStatement.{u} E n Δ) :
    Thm1569FlowMetricODEStatement.{u} E n Δ := by
  intro _ hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp t ht Ψ hfam hsm
    z v w σ hσ
  have hR : R.times = Iic 0 := hZ.2.1
  have hK : (thm1569Neg R).times = Iio 0 := by
    change Iio 0 ∩ R.times = Iio 0
    rw [hR]
    exact inter_eq_left.mpr Iio_subset_Iic_self
  have hTsub : (thm1569Neg R).times ⊆ R.times ∩ Iio (x₀.time : ℝ) := fun τ hτ => by
    rw [hx₀]
    exact ⟨hτ.2, hτ.1⟩
  -- a flow line through every point of the slice at `σ`
  have hline : ∀ p : SliceManifold R.flow σ n, ∃ Γ : ℝ → R.flow.SpaceTime,
      Γ σ = ((p : R.flow.regularPart) : R.flow.SpaceTime) ∧
      Thm1569IsFlowLine R.flow (thm1569Potential R.flow n x₀) Γ (thm1569Neg R).times := by
    intro p
    have hpt : (((p : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) = σ := p.time_val
    obtain ⟨Γ, h0, hΓ⟩ := hcomp _ (p : R.flow.regularPart).2 (by rw [hpt, hx₀]; exact hσ)
    exact ⟨Γ, (congrArg Γ hpt.symm).trans h0, fun τ hτ => hΓ τ (hTsub hτ)⟩
  choose Γ hΓσ hΓ using hline
  -- the family restarted at `σ`
  have hex : ∀ (τ : ℝ) (_ : τ < 0) (p : SliceManifold R.flow σ n),
      ∃ q : SliceManifold R.flow τ n,
        ((q : R.flow.regularPart) : R.flow.SpaceTime) = Γ p τ := by
    intro τ hτ p
    have hτR : τ ∈ (thm1569Neg R).times := by rw [hK]; exact hτ
    obtain ⟨h1, h2, -⟩ := hΓ p τ hτR
    exact thm1569_exists_sliceManifold_coe hlim hZ hW hn hτ _ h1 h2
  choose Ψ' hΨ' using hex
  have hfam' : Thm1569FlowFamilyLines R n x₀ σ Ψ' :=
    fun p => ⟨Γ p, hΓσ p, fun τ hτ => (hΨ' τ hτ p).symm, hΓ p⟩
  have hsm' : ∀ (τ : ℝ) (hτ : τ < 0), ContMDiff (𝓡 n) (𝓡 n) ∞ (Ψ' τ hτ) := fun τ hτ =>
    thm1569FlowMapSmooth hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp σ τ hσ
      hτ (Ψ' τ hτ) (fun p => ⟨Γ p, hΓσ p, (hΨ' τ hτ p).symm, hΓ p⟩)
  -- the cocycle `Ψ_τ = Ψ'_τ ∘ Ψ_σ`
  have hcoc : ∀ (τ : ℝ) (hτ : τ < 0), Ψ τ hτ = Ψ' τ hτ ∘ Ψ σ hσ := by
    intro τ hτ
    funext z'
    obtain ⟨γ, -, hγs, hγ⟩ := hfam z'
    have hΓz := hΓ (Ψ σ hσ z')
    rw [hK] at hγ hΓz
    have hE := thm1569_flowLine_eqOn hR hx₀ isOpen_Iio subset_rfl hγ hΓz isPreconnected_Iio
      subset_rfl hσ ((hγs σ hσ).trans (hΓσ _).symm)
    exact SliceManifold.ext (Subtype.ext
      ((hγs τ hτ).symm.trans ((hE hτ).trans (hΨ' τ hτ _).symm)))
  -- the scalar of `Ψ` is the scalar of the restarted family
  have hy : thm1569FlowMetricValue R n t Ψ z v w =
      thm1569FlowMetricValue R n σ Ψ' (Ψ σ hσ z) (mfderiv (𝓡 n) (𝓡 n) (Ψ σ hσ) z v)
        (mfderiv (𝓡 n) (𝓡 n) (Ψ σ hσ) z w) := by
    funext τ
    unfold thm1569FlowMetricValue
    split_ifs with hτ
    · rw [hcoc τ hτ, mfderiv_comp z ((hsm' τ hτ).mdifferentiableAt (by simp))
        ((hsm σ hσ).mdifferentiableAt (by simp))]
      rfl
    · rfl
  rw [hy]
  exact hbase hn hcsr hΔ Y Z hlim φ R C hZ hW x₀ hx₀ W hB hsol hsc hker hcomp σ hσ Ψ' hfam' hsm'
    (Ψ σ hσ z) (mfderiv (𝓡 n) (𝓡 n) (Ψ σ hσ) z v) (mfderiv (𝓡 n) (𝓡 n) (Ψ σ hσ) z w)

end RicciFlow.Bamler.Structure
