/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioStaticSplit

/-! # The radial mass child of RowRadiusRatio′, over three local children

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(lines 5826–5829, `eq_intint_bigger_la2` for small `τ'`).

`codimTwoTdrrmRatioRadialMass_of_children` closes `CodimTwoTdrrmRatioRadialMassStatementGen`
over

* `CodimTwoTdrrmRatioKernelConcentrationStatementGen` (`ν_{x'ᵢ, t'; t}(B_t(x'ᵢ, ρ)) ≥ 1 - η` for
  `t' - t ≤ 2τ` small, uniformly on late rows);
* `CodimTwoTdrrmRatioRadialLocalLowerStatementGen` (`q^{(r)}ᵢ ≥ (3/4) q∞(z)` on
  `[t' - 2τ₂, t'] × B_t(x'ᵢ, ρ)` on late rows);
* `CodimTwoTdrrmRatioRadialIntegrableStatementGen` (integrability on the window).

Proved here: with `η = 1/3`, `∫ (q^{(r)}ᵢ)₊ dν_t ≥ (3/4) q∞(z) · (2/3) = q∞(z) / 2` at each `t` of
the window, and the time average over `[t' - 2τ, t' - τ]` is then `≥ q∞(z) / 2`.
`codimTwoTdrrmRowRadiusRatio'_of_massChildren` gives RowRadiusRatio′ over the three children.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- A lower bound `c` on a Borel set `B` gives `∫ f₊ ≥ c μ(B)` for a finite measure. -/
theorem integral_max_zero_ge_of_le_on {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hμ : IsFiniteMeasure μ) (f : α → ℝ) {B : Set α} (hB : MeasurableSet B) {c : ℝ}
    (hf : ∀ x ∈ B, c ≤ f x) (hint : Integrable (fun x => max (f x) 0) μ) :
    c * μ.real B ≤ ∫ x, max (f x) 0 ∂μ := by
  calc c * μ.real B = ∫ _x in B, c ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in B, max (f x) 0 ∂μ :=
        setIntegral_mono_on (integrable_const c).integrableOn hint.integrableOn hB
          fun x hx => (hf x hx).trans (le_max_left _ _)
    _ ≤ ∫ x, max (f x) 0 ∂μ :=
        setIntegral_le_integral hint (Eventually.of_forall fun x => le_max_right _ _)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The children -/

variable (E) in
/-- **Child (short-time concentration of `ν_{x'ᵢ, t'}` near `x'ᵢ`, uniformly in `i`).** For
every `z`, radius `ρ > 0` and `η > 0` there is `τ₁ > 0` such that for `τ ∈ (0, τ₁]`, on late
rows, for every `t ∈ [t' - 2τ, t' - τ]` (`t' = Tᵢ - s`) the conjugate kernel `ν_{x'ᵢ, t'; t}`
gives mass `≥ 1 - η` to the `g_t`-ball `B(x'ᵢ, ρ)`.

Why true. The chart points have a uniform curvature-radius floor `r₀` at `t'`
(`SliceConvergence.radius_lower` on `{z}`); on `P(x'ᵢ, t'; r₀)` the metrics are uniformly
equivalent, and the `H_n`-concentration (`Var ν_t ≤ H_n (t' - t)`, `IsHnCenter`) with the
centre of `ν_t` within `C √(t' - t)` of `x'ᵢ` (local Gaussian bounds, Bamler II
`Prop_loc_conc`) gives `ν_t(B(x'ᵢ, ρ)ᶜ) ≤ C (t' - t) / ρ²` for `t' - t ≤ c(r₀, ρ)`. -/
def CodimTwoTdrrmRatioKernelConcentrationStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ s : ℝ, 0 < s →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-s)
        (MetricFlow.SliceManifold.metric R.flow (-s) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -s)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-s) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-s) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-s) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -s)) χ q →
        ∀ z, ∀ ρ : ℝ, 0 < ρ → ∀ η : ℝ, 0 < η → ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Ioc (0 : ℝ) τ₁,
          ∀ᶠ i in atTop,
          ∀ t ∈ Icc ((X (φ (σ (χ i)))).T + -s - 2 * τ) ((X (φ (σ (χ i)))).T + -s - τ),
            1 - η ≤ (conjugateKernelMeasure (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -s) (L.chart (χ i) z) t).real
              (riemannianBallOf ((X (φ (σ (χ i)))).S.base.metric t) (L.chart (χ i) z) ρ)

variable (E) in
/-- **Child (the almost radial potential is `≥ (3/4) q∞(z)` near `(x'ᵢ, t')`).** For every
`z` with `q∞(z) > 0` and pole scale `r > 0` there are `ρ, τ₂ > 0` such that on late rows,
for `t ∈ [t' - 2τ₂, t']` and `x` in the `g_t`-ball `B(x'ᵢ, ρ)`,
`q^{(r)}ᵢ(t, x) ≥ (3/4) q∞(z)`.

Why true (the source, line 5827, "locally smooth convergence `qᵢ → q∞`"). At `t'` the radial
functions converge smoothly in the charts (`L.FunctionLimit`), and
`q^{(r)}ᵢ - q^{(1)}ᵢ = 4(Tᵢ - t)(𝒩(1) - 𝒩(r²)) → 0`; on `P(x'ᵢ, t'; r₀)` the curvature floor,
the kernel density floor (`SliceConvergence.density_lower`) and interior parabolic estimates
bound `∂_t f`, `∇f`, `∂_t y`, `∇y` uniformly, so `q^{(r)}ᵢ` is equicontinuous there. -/
def CodimTwoTdrrmRatioRadialLocalLowerStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ s : ℝ, 0 < s →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-s)
        (MetricFlow.SliceManifold.metric R.flow (-s) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -s)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-s) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-s) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-s) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -s)) χ q →
        ∀ z, 0 < q z → ∀ r : ℝ, 0 < r → ∃ ρ : ℝ, 0 < ρ ∧ ∃ τ₂ : ℝ, 0 < τ₂ ∧ ∀ᶠ i in atTop,
          ∀ t ∈ Icc ((X (φ (σ (χ i)))).T + -s - 2 * τ₂) ((X (φ (σ (χ i)))).T + -s),
          ∀ x ∈ riemannianBallOf ((X (φ (σ (χ i)))).S.base.metric t) (L.chart (χ i) z) ρ,
            3 / 4 * q z ≤ almostRadialPotential
              (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              (X (φ (σ (χ i)))).T r (X (φ (σ (χ i)))).p
              (y (φ (σ (χ i)))) t x

variable (E) in
/-- **Child (integrability on the window).** For every `z`, `r > 0` and `τ > 0`, on late rows,
`x ↦ (q^{(r)}ᵢ(t, x))₊` is `ν_{x'ᵢ, t'; t}`-integrable for every `t ∈ [t' - 2τ, t' - τ]`, and
`t ↦ ∫ (q^{(r)}ᵢ(t, ·))₊ dν_t` is interval integrable on `[t' - 2τ, t' - τ]`.

Why true. On late rows the window lies inside the open row slab and the scale-`1` splitting
band; there `q^{(r)}ᵢ` is jointly continuous (`almostRadialPotential_contMDiffOn`), the kernel is
jointly continuous and positive, and `M` is compact, so `t ↦ ∫ (q^{(r)}ᵢ)₊ dν_t` is continuous
on the closed window. -/
def CodimTwoTdrrmRatioRadialIntegrableStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ) (δ : ℕ → ℝ),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) → Tendsto δ atTop (𝓝 0) →
    (∀ i, IsStrongSplittingMap (X i).S.base.metric (X i).K (X i).T (X i).tolerance 1
      (X i).p (y i)) →
    (∀ᶠ i in atTop, IsAlmostStatic (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    (∀ᶠ i in atTop, IsAlmostSelfsimilar (X i).S (X i).K (X i).T (δ i) 1 (X i).p) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ s : ℝ, 0 < s →
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-s)
        (MetricFlow.SliceManifold.metric R.flow (-s) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -s)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-s) n z)) →
      ∀ χ : ℕ → ℕ, StrictMono χ →
      ∀ (yinf : Fin (codimTwoSplitDim n) → MetricFlow.SliceManifold R.flow (-s) n → ℝ)
        (q : MetricFlow.SliceManifold R.flow (-s) n → ℝ),
        L.CoordinateLimit y χ yinf →
        L.FunctionLimit (fun i => (X i).toLimitRow.radial (y i) ((X i).T + -s)) χ q →
        ∀ z, ∀ r : ℝ, 0 < r → ∀ τ : ℝ, 0 < τ → ∀ᶠ i in atTop,
          (∀ t ∈ Icc ((X (φ (σ (χ i)))).T + -s - 2 * τ) ((X (φ (σ (χ i)))).T + -s - τ),
            Integrable (fun x => max (almostRadialPotential
              (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              (X (φ (σ (χ i)))).T r (X (φ (σ (χ i)))).p
              (y (φ (σ (χ i)))) t x) 0)
              (conjugateKernelMeasure (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -s) (L.chart (χ i) z) t)) ∧
          IntervalIntegrable (fun t => ∫ x, max (almostRadialPotential
              (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              (X (φ (σ (χ i)))).T r (X (φ (σ (χ i)))).p
              (y (φ (σ (χ i)))) t x) 0
              ∂conjugateKernelMeasure (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K
              ((X (φ (σ (χ i)))).T + -s) (L.chart (χ i) z) t) MeasureTheory.volume
            ((X (φ (σ (χ i)))).T + -s - 2 * τ) ((X (φ (σ (χ i)))).T + -s - τ)

/-! ## The assembly -/

/-- **The radial mass child over the concentration, local lower bound and integrability
children.** -/
theorem codimTwoTdrrmRatioRadialMass_of_children {n : ℕ}
    (hK : CodimTwoTdrrmRatioKernelConcentrationStatementGen.{u} E n)
    (hC : CodimTwoTdrrmRatioRadialLocalLowerStatementGen.{u} E n)
    (hM : CodimTwoTdrrmRatioRadialIntegrableStatementGen.{u} E n) :
    CodimTwoTdrrmRatioRadialMassStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq
    z hz r hr
  obtain ⟨ρ, hρ, τ₂, hτ₂, hlow⟩ := hC hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ
    L hpt χ hχ yinf q hy hq z hz r hr
  obtain ⟨τ₁, hτ₁, hconc⟩ := hK hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ
    L hpt χ hχ yinf q hy hq z ρ hρ (1 / 3) (by norm_num)
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, fun τ hτ => ?_⟩
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  filter_upwards [hconc τ ⟨hτ.1, hτ.2.trans (min_le_left _ _)⟩, hlow,
    hM hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq z r hr
      τ hτ.1,
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (s + 2 * τ)]
    with i hci hli hmi hstart
  set Z := X (φ (σ (χ i))) with hZ
  have hτ0 : 0 < τ := hτ.1
  have hττ₂ : τ ≤ τ₂ := hτ.2.trans (min_le_right _ _)
  have hab : Z.T + -s - 2 * τ ≤ Z.T + -s - τ := by linarith
  -- the pointwise lower bound on the window
  have hpt' : ∀ t ∈ Icc (Z.T + -s - 2 * τ) (Z.T + -s - τ), q z / 2 ≤
      ∫ x, max (almostRadialPotential Z.S.base.metric Z.K Z.T r Z.p (y (φ (σ (χ i)))) t x) 0
        ∂conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + -s) (L.chart (χ i) z) t := by
    intro t ht
    have h1 : splittingStart Z.T Z.tolerance 1 ≤ t := by linarith [ht.1]
    have hP := Z.toLimitRow.heatKernel.isProbabilityMeasure_conjugate h1
      (show t ≤ Z.T + -s by linarith [ht.2]) (show Z.T + -s ≤ Z.T by linarith) (L.chart (χ i) z)
    have hB : MeasurableSet (riemannianBallOf (Z.S.base.metric t) (L.chart (χ i) z) ρ) :=
      (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist _ _)
        continuous_const).measurableSet
    have hP' : IsProbabilityMeasure
        (conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + -s) (L.chart (χ i) z) t) := hP
    have hmain := integral_max_zero_ge_of_le_on _ inferInstance _ hB
      (hli t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (hmi.1 t ht)
    have hmass := hci t ht
    have hq0 := hz.le
    nlinarith
  have hconst : ∫ _t in (Z.T + -s - 2 * τ)..(Z.T + -s - τ), q z / 2 = τ * (q z / 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const hmi.2 hpt'
  rw [hconst] at hmono
  calc q z / 2 = τ⁻¹ * (τ * (q z / 2)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hτ0.le)

/-- **RowRadiusRatio′ over the three local radial mass children.** -/
theorem codimTwoTdrrmRowRadiusRatio'_of_massChildren {n : ℕ}
    (hK : CodimTwoTdrrmRatioKernelConcentrationStatementGen.{u} E n)
    (hC : CodimTwoTdrrmRatioRadialLocalLowerStatementGen.{u} E n)
    (hM : CodimTwoTdrrmRatioRadialIntegrableStatementGen.{u} E n) :
    CodimTwoTdrrmRowRadiusRatioStatementGen'.{u} E n :=
  codimTwoTdrrmRowRadiusRatio'_of_radialMass (codimTwoTdrrmRatioRadialMass_of_children hK hC hM)

end RicciFlow.Bamler.Structure
