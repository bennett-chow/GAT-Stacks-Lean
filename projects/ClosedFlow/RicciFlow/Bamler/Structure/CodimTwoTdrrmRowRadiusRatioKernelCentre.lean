/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioRadialIntegrable
import RicciFlow.Bamler.Variance.CenterBallConcentration
import RicciFlow.Analysis.Heat.Evolving.KernelConnected

/-! # Kernel concentration from centre proximity

`codimTwoTdrrmRatioKernelConcentration_of_centre` proves
`CodimTwoTdrrmRatioKernelConcentrationStatementGen` over
`CodimTwoTdrrmRatioCentreProximityStatementGen`: some `H_n`-centre `w` of `ν_{x'ᵢ, t'; t}` lies
within `ρ` of `x'ᵢ` (in `g_t`) for `t' - t ≤ 2τ` small, on late rows. The rest is the
second-moment (Chebyshev) bound `ν_t(B(w, ρ/2)) ≥ 1 - H_n (t' - t) / (ρ/2)²`
(`IsHnCenter.one_sub_variance_div_le_ball_mass`) and `B(w, ρ/2) ⊆ B(x'ᵢ, ρ)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

variable (E) in
/-- **Child (an `H_n`-centre of `ν_{x'ᵢ, t'; t}` stays near `x'ᵢ` for short times, uniformly
in `i`).** For every `z` and `ρ > 0` there is `τ₁ > 0` such that for `τ ∈ (0, τ₁]`, on late rows,
for every `t ∈ [t' - 2τ, t' - τ]` (`t' = Tᵢ - s`) some `H_n`-centre `w` of `ν_{x'ᵢ, t'; t}`
satisfies `d_{g_t}(x'ᵢ, w) < ρ`.

Why true. Bamler II (Inventiones 2023) Lemma 9.19(a) in smooth form: a curvature bound
`|Rm| ≤ r₀⁻²` on `P(x'ᵢ, t'; r₀)` gives `d_{W₁}^{g_t}(δ_{x'ᵢ}, ν_t) ≤ C(n) √(t' - t)` for
`t' - t ≤ c r₀²`, and `d_{W₁}(δ_w, ν_t) ≤ √(H_n (t' - t))`, so `d_t(x'ᵢ, w) ≤ C' √(t' - t)`.
The floor `r₀` is uniform in `i` (`SliceConvergence.radius_lower` on `{z}`). The metric-flow
version is `RegularChart.exists_kernel_image_ball_ge_one_sub`; no smooth-row form exists yet. -/
def CodimTwoTdrrmRatioCentreProximityStatementGen (n : ℕ) : Prop :=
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
        ∀ z, ∀ ρ : ℝ, 0 < ρ → ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Ioc (0 : ℝ) τ₁, ∀ᶠ i in atTop,
          ∀ t ∈ Icc ((X (φ (σ (χ i)))).T + -s - 2 * τ) ((X (φ (σ (χ i)))).T + -s - τ), ∃ w,
            IsHnCenter (X (φ (σ (χ i)))).S.base.metric (X (φ (σ (χ i)))).K (L.chart (χ i) z)
              ((X (φ (σ (χ i)))).T + -s) t w ∧
            riemannianEDistOf ((X (φ (σ (χ i)))).S.base.metric t) (L.chart (χ i) z) w <
              ENNReal.ofReal ρ

/-- **Kernel concentration over centre proximity.** -/
theorem codimTwoTdrrmRatioKernelConcentration_of_centre {n : ℕ}
    (hW : CodimTwoTdrrmRatioCentreProximityStatementGen.{u} E n) :
    CodimTwoTdrrmRatioKernelConcentrationStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq
    z ρ hρ η hη
  obtain ⟨τc, hτc, hcen⟩ := hW hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ
    L hpt χ hχ yinf q hy hq z (ρ / 2) (half_pos hρ)
  have hH := Hn_pos (Module.finrank ℝ E)
  set H := Hn (Module.finrank ℝ E) with hHdef
  refine ⟨min τc (η * (ρ / 2) ^ 2 / (2 * H)), lt_min hτc (by positivity), fun τ hτ => ?_⟩
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  have hτ0 : 0 < τ := hτ.1
  have hτ2 : τ ≤ η * (ρ / 2) ^ 2 / (2 * H) := hτ.2.trans (min_le_right _ _)
  filter_upwards [hcen τ ⟨hτ0, hτ.2.trans (min_le_left _ _)⟩,
    CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (s + 2 * τ)]
    with i hci hstart t ht
  set Z := X (φ (σ (χ i))) with hZ
  obtain ⟨w, hw, hd⟩ := hci t ht
  have h1 : splittingStart Z.T Z.tolerance 1 ≤ t := by linarith [ht.1]
  have hpc : PreconnectedSpace Z.M :=
    Z.toLimitRow.heatKernel.preconnectedSpace Z.toLimitRow.start_lt
  have hP := Z.toLimitRow.heatKernel.isProbabilityMeasure_conjugate h1
    (show t ≤ Z.T + -s by linarith [ht.2]) (show Z.T + -s ≤ Z.T by linarith) (L.chart (χ i) z)
  have hP' : IsProbabilityMeasure
      (conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + -s) (L.chart (χ i) z) t) := hP
  have hm := hw.one_sub_variance_div_le_ball_mass Z.toLimitRow.heatKernel h1
    (show Z.T + -s ≤ Z.T by linarith) (half_pos hρ)
  have hm' : 1 - H * (Z.T + -s - t) / (ρ / 2) ^ 2 ≤
      (conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + -s) (L.chart (χ i) z) t).real
        (riemannianBallOf (Z.S.base.metric t) w (ρ / 2)) := hm
  have hsub : riemannianBallOf (Z.S.base.metric t) w (ρ / 2) ⊆
      riemannianBallOf (Z.S.base.metric t) (L.chart (χ i) z) ρ := by
    intro v hv
    change riemannianEDistOf (Z.S.base.metric t) w v < ENNReal.ofReal (ρ / 2) at hv
    change riemannianEDistOf (Z.S.base.metric t) (L.chart (χ i) z) v < ENNReal.ofReal ρ
    calc riemannianEDistOf (Z.S.base.metric t) (L.chart (χ i) z) v
        ≤ riemannianEDistOf (Z.S.base.metric t) (L.chart (χ i) z) w +
            riemannianEDistOf (Z.S.base.metric t) w v :=
          DifferentialGeometry.riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (ρ / 2) + ENNReal.ofReal (ρ / 2) := ENNReal.add_lt_add hd hv
      _ = ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
  have hmono := measureReal_mono (μ := conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + -s)
    (L.chart (χ i) z) t) hsub (measure_ne_top _ _)
  have hgap : Z.T + -s - t ≤ 2 * τ := by linarith [ht.1]
  have hρ2 : 0 < (ρ / 2) ^ 2 := by positivity
  have htail : H * (Z.T + -s - t) / (ρ / 2) ^ 2 ≤ η := by
    rw [div_le_iff₀ hρ2]
    have h2 : H * (2 * τ) ≤ η * (ρ / 2) ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at hτ2
      linarith
    have h3 : H * (Z.T + -s - t) ≤ H * (2 * τ) := mul_le_mul_of_nonneg_left hgap hH.le
    linarith
  linarith

/-- **RowRadiusRatio′ over centre proximity and the local lower bound** (integrability proved). -/
theorem codimTwoTdrrmRowRadiusRatio'_of_centre_localLower {n : ℕ}
    (hW : CodimTwoTdrrmRatioCentreProximityStatementGen.{u} E n)
    (hC : CodimTwoTdrrmRatioRadialLocalLowerStatementGen.{u} E n) :
    CodimTwoTdrrmRowRadiusRatioStatementGen'.{u} E n :=
  codimTwoTdrrmRowRadiusRatio'_of_massChildren
    (codimTwoTdrrmRatioKernelConcentration_of_centre hW) hC codimTwoTdrrmRatioRadialIntegrable

end RicciFlow.Bamler.Structure
