/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsFlatDevelopmentWAEarlyFarSC

/-! # (KP-lo‴-s) and (D-K‴-s) (job J685)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_weak_bckwds_pseudo`,
lines 7186–7199 (static split cone limit), 7244–7283 (`Cl_x_pp_no_expansion`).

Children 3 and 6 of J666's split of (T‴) (`WeakBckwdsFlatDevelopmentWAEarlyFarTerminal.lean`).

## (KP-lo‴-s) `WeakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPointStatement`

The frozen route is `weakBckwdsDevKPlo'_of_bandSurvival'`:
`weakBckwdsDevStaticConeBaseMomentLower'_of_slabSeparation hKSL` ∘
`weakBckwdsDevStaticConeBasePoleDrift_of_secondMoment weakBckwdsDevOffAxisPoleSecondMoment`, i.e.
(KP-lo′) ⇐ (KS) ∧ (PD-b), (KS) ⇐ (KS-L) = hKSL, (PD-b) ⇐ (OA-PD) ⇐ (OA-G′) ⇐ (OA-C) ⇐ (OA-y) ∧ (FP).
Here:

* (KS) ⇐ hKSL is the proved glue `weakBckwdsDevStaticConeBaseKernelSeparation_of_slab`, applied
  to the opaque binder hKSL;
* (OA-PD‴) ⇐ (FP‴) is J677's proved chain (`WeakBckwdsFlatDevelopmentWAEarlyFarSC.lean`);
* (PD-b‴) ⇐ (OA-PD‴) copies `weakBckwdsDevStaticConeBasePoleDrift_of_offAxis` (pole `(q, t)`),
  threading the early separation of `(q, t)`;
* (KP-lo‴) ⇐ (KS) ∧ (PD-b‴) copies `weakBckwdsDevStaticConeBaseMomentLower'_of_children`, with
  the proved row-level step `integral_sub_le_poleDrift_add_of_lipschitz`.

## (D-K‴-s) `WeakBckwdsDevWideSlabCentreCurvEarlyOfStaticConeStatement`

Copy of `weakBckwdsDevWideSlabCentreCurv_of_staticCone` (`WeakBckwdsDevStaticConeLimitSplit.lean`
:237) with (SC‴), (FX‴) for (SC), (FX). The `H_n`-centre `cᵢ` of `ν_{x', T; T - 125}` has
`∫ d_{T-125}(cᵢ, ·) dν_{x', T; T-125} ≤ √(125 H_n)`, so its early separation is
`≥ A - √(125 H_n)` by `weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar` (once `Dᵢ ≥ 133`); the
threshold gets the extra term `A₀ + √(125 H_n)`.

Nothing here uses hstar, `NashRow*`, `hessTensorAt`, `Box216BridgeTransport`, hDevWA, a spine
box, `d_s|ℛ = d_g`, a single-circle link or time-shift invariance. No frozen statement changes.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Geometry.ModelChange RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## (KP-lo‴-s) -/

variable (E) in
/-- **(PD-b‴)** The frozen (PD-b) `WeakBckwdsDevStaticConeBasePoleDriftStatement`
(`WeakBckwdsDevStaticConeBaseMomentLowerPrimeProof.lean`) with the extra hypothesis
`A₀ ≤ weakBckwdsDevEarlyKernelSeparation X t q`. Weaker than (PD-b). -/
def WeakBckwdsDevStaticConeBasePoleDriftEarlyStatement : Prop :=
  ∀ n : ℕ, Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (Y : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E) (D ε : ℕ → ℝ)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (ψ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M),
  WeakBckwdsRowHyps n Y X D ε y U ψ →
  ∀ t : ℕ → ℝ, (∀ i, (X i).time - t i ∈ Icc (1 : ℝ) 2) →
  ∀ L : SplitConeLimitGen n (n - 2) 1 X y t, L.toSplitStaticLimitGen.IsRowMaximal →
  ∀ Cy : ℝ, ∃ B A₀ : ℝ, ∀ D' : ℝ, ∀ᶠ k in atTop,
    ∀ s₀ ∈ Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)),
    ∀ q : (X (L.subsequence k)).data.M,
      A₀ ≤ (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) →
      A₀ ≤ weakBckwdsDevEarlyKernelSeparation (X (L.subsequence k)) (t (L.subsequence k)) q →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) (t (L.subsequence k)) q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (X (L.subsequence k)).time
            (X (L.subsequence k)).data.basepoint (t (L.subsequence k)))) ≤ D' →
      (∀ j, |y (L.subsequence k) j (t (L.subsequence k)) q| ≤ Cy) →
      (∫ w, weakBckwdsDevDist (X (L.subsequence k)) s₀ q w
          ∂(conjugateKernelMeasure (X (L.subsequence k)).data.S.base.metric
            (X (L.subsequence k)).kernel (t (L.subsequence k)) q s₀)) ≤ B

/-- **(PD-b‴) from (OA-PD‴).** Copy of `weakBckwdsDevStaticConeBasePoleDrift_of_offAxis`: the
pole is `(q, t)` itself (`ν_{q, t; t} = δ_q`), and the early separation of `(q, t)` is passed
through. -/
theorem weakBckwdsDevStaticConeBasePoleDriftEarly_of_offAxisEarly
    (hOA : WeakBckwdsDevOffAxisPoleDriftEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeBasePoleDriftEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨B, A₀, hOA'⟩ := hOA n hdim h2n Y X D ε y U ψ hrows t ht L hL (max Cy 0)
  refine ⟨B, A₀, fun D' => ?_⟩
  filter_upwards [hOA' D'] with k hk s₀ hs₀ q hA hearly hD hy
  refine hk s₀ hs₀ q ⟨hA, hD, q, t (L.subsequence k), le_rfl, ?_, fun j => ?_, ?_⟩ hearly
  · linarith [(ht (L.subsequence k)).1]
  · exact (hy j).trans (le_max_left _ _)
  · simp only [conjugateKernelMeasure_self, integral_dirac, weakBckwdsDevDist,
      riemannianEDistOf_self, ENNReal.toReal_zero]
    exact le_max_right _ _

/-- **(KP-lo‴) over (KS) and (PD-b‴).** Copy of
`weakBckwdsDevStaticConeBaseMomentLower'_of_children`: (KS) needs no early separation; (PD-b‴)
receives the early separation of `(q, t)`, the new hypothesis of (KP-lo‴). -/
theorem weakBckwdsDevStaticConeBaseMomentLowerEarly_of_children
    (hKS : WeakBckwdsDevStaticConeBaseKernelSeparationStatement.{u} E)
    (hPD : WeakBckwdsDevStaticConeBasePoleDriftEarlyStatement.{u} E) :
    WeakBckwdsDevStaticConeBaseMomentLowerEarlyStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨B₁, A₁, hKS'⟩ := hKS n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  obtain ⟨B₂, A₂, hPD'⟩ := hPD n hdim h2n Y X D ε y U ψ hrows t ht L hL Cy
  refine ⟨B₁ + B₂, max A₁ A₂, fun D' => ?_⟩
  filter_upwards [hKS' D', hPD' D',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 131)]
    with k hk1 hk2 hwin s₀ hs₀ q hA hearly hD hy
  have hts := ht (L.subsequence k)
  have has : (X (L.subsequence k)).kernelStart ≤ s₀ := by
    linarith [hrows.kernel_start (L.subsequence k), hs₀.1]
  obtain ⟨h, hlip, hsep⟩ := hk1 s₀ hs₀ q ((le_max_left _ _).trans hA) hD hy
  have hP := hk2 s₀ hs₀ q ((le_max_right _ _).trans hA) ((le_max_right _ _).trans hearly) hD hy
  have hrow := integral_sub_le_poleDrift_add_of_lipschitz (X (L.subsequence k)) has hs₀.2
    (by linarith [hts.1]) q h hlip
  linarith

/-- **(KP-lo‴-s) `WeakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPointStatement`, PROVED**:
(KS) ⇐ hKSL by the proved glue `weakBckwdsDevStaticConeBaseKernelSeparation_of_slab`; (OA-PD‴) ⇐
(FP‴) by J677's proved chain; then (PD-b‴) and (KP-lo‴). -/
theorem weakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPoint :
    WeakBckwdsDevStaticConeBaseMomentLowerEarlyOfFarPointStatement.{u} E := fun hKSL hFP =>
  weakBckwdsDevStaticConeBaseMomentLowerEarly_of_children
    (weakBckwdsDevStaticConeBaseKernelSeparation_of_slab hKSL)
    (weakBckwdsDevStaticConeBasePoleDriftEarly_of_offAxisEarly
      (weakBckwdsDevOffAxisPoleDriftEarly_of_curvFlatEarly
        (weakBckwdsDevOffAxisCurvFlatEarly_of_earlyChartEarly
          (weakBckwdsDevOffAxisEarlyChartEarly_of_farPointEarly hFP))))

/-! ## (D-K‴-s) -/

/-- An `H_n`-centre `z` of `ν_{x, T; s}` has `∫ d_s(z, ·) dν_{x, T; s} ≤ √(H_n (T - s))`. Copy of
the private helper `integral_self_le_of_isHnCenter` (`WeakBckwdsDevStaticConeLimitSplit.lean`). -/
private theorem integral_self_le_of_isHnCenter_kpdk (X : ClosedUnitRicciSource.{u} E)
    {s : ℝ} (has : X.kernelStart ≤ s) {x z : X.data.M}
    (hz : IsHnCenter X.data.S.base.metric X.kernel x X.time s z) :
    ∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) := by
  have h1 := weakBckwdsDevDist_integral_le_of_isHnCenter X has (c := z) hz
  have h0 : weakBckwdsDevDist X s z z = 0 := by
    simp only [weakBckwdsDevDist, riemannianEDistOf_self, ENNReal.toReal_zero]
  rwa [h0, zero_add] at h1

/-- **(D-K‴-s) `WeakBckwdsDevWideSlabCentreCurvEarlyOfStaticConeStatement`, PROVED.** Copy of
`weakBckwdsDevWideSlabCentreCurv_of_staticCone`: at the slice `T - 125`, (FX‴) with
`C = √(125 H_n)` puts the centre `cᵢ` in the far window `[A/2 - B, R + B]` with `|y| ≤ B`; `x'`
early-far by `A ≥ A₀ + C` gives the early separation `≥ A₀` of `(cᵢ, T - 125)`; (SC‴) with
`C = B`, `η = 1`, `ρ = r`, `D' = R + B` gives the curvature on `B_s(cᵢ, r)`,
`s ∈ [T - 130, T - 120]`. -/
theorem weakBckwdsDevWideSlabCentreCurvEarlyOfStaticCone :
    WeakBckwdsDevWideSlabCentreCurvEarlyOfStaticConeStatement.{u} E := by
  intro hSC hFX n hdim h2n Y X D ε y U ψ hrows t ht L hL r hr
  set C : ℝ := Real.sqrt (Hn (Module.finrank ℝ E) * 125) with hC
  obtain ⟨B, A₁, hF⟩ := hFX n hdim h2n Y X D ε y U ψ hrows t ht L hL C
  obtain ⟨A₀, hS⟩ := hSC n hdim h2n Y X D ε y U ψ hrows t ht L hL B 1 one_pos r hr
  refine ⟨max A₁ (max (2 * (A₀ + B)) (A₀ + C)), fun A hA R x' hx' c hc => ?_⟩
  have hA1 : A₁ ≤ A := le_trans (le_max_left _ _) hA
  have hA2 : 2 * (A₀ + B) ≤ A :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hA
  have hA3 : A₀ + C ≤ A :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hA
  filter_upwards [hF A hA1 R x' hx', hS (R + B), L.strictMono.tendsto_atTop.eventually hc,
    L.strictMono.tendsto_atTop.eventually hx',
    L.strictMono.tendsto_atTop.eventually (hrows.window_tendsto.eventually_ge_atTop 133)]
    with k hk hsc hck hfar0 hwin s hs w hw
  obtain ⟨-, hfarE, -⟩ := hfar0
  have hstart := hrows.kernel_start (L.subsequence k)
  have has : (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - 125 := by
    linarith
  have has' : (X (L.subsequence k)).kernelStart ≤ (X (L.subsequence k)).time - 133 := by
    linarith
  have hcC := integral_self_le_of_isHnCenter_kpdk (X (L.subsequence k)) has hck
  rw [show (X (L.subsequence k)).time - ((X (L.subsequence k)).time - 125) = 125 by ring,
    ← hC] at hcC
  have hearly := weakBckwdsDevEarlyKernelSeparation_ge_of_earlyFar (X (L.subsequence k))
    (hrows.regular _) has' (by linarith) (by linarith) hfarE hcC
  have hts := ht (L.subsequence k)
  have hs₀ : (X (L.subsequence k)).time - 125 ∈
      Icc ((X (L.subsequence k)).time - 131) (t (L.subsequence k)) :=
    ⟨by linarith, by linarith [hts.2]⟩
  obtain ⟨hlo, hup, hy⟩ := hk _ hs₀ (c (L.subsequence k)) hcC
  obtain ⟨-, hcurv⟩ := hsc _ hs₀ (c (L.subsequence k)) (by linarith) (by linarith) hup hy
  have hsI : s ∈ Icc ((X (L.subsequence k)).time - 131) (X (L.subsequence k)).time :=
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcn : RicciFlow.Pseudolocality.curvatureNorm
      ((X (L.subsequence k)).data.S.base.metric s) w =
        Real.sqrt (normSq0S ((X (L.subsequence k)).data.S.base.metric s) w 4
          ((X (L.subsequence k)).data.S.base.rm04 s w)) := by
    simp only [RicciFlow.Pseudolocality.curvatureNorm, SolutionFamily.rm04, metricRm04_apply]
  rw [hcn]
  exact hcurv s hsI s hsI w (ENNReal.toReal_lt_of_lt_ofReal hw)

end RicciFlow.Bamler.Structure
