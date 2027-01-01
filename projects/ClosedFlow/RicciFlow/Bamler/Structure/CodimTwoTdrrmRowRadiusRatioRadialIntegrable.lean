/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioRadialMass
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity

/-! # The integrability child of the radial mass step

`codimTwoTdrrmRatioRadialIntegrable` proves `CodimTwoTdrrmRatioRadialIntegrableStatementGen`.
On late rows the window `[t' - 2τ, t' - τ]` (`t' = Tᵢ - s`) lies in the scale-`1` splitting
band, where the almost radial potential is jointly smooth; the positive part is jointly
continuous, hence integrable against each probability `ν_t` on the closed manifold, and its
expectation is continuous in `t` (`continuousOn_conjugate_moving_integral`).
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

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **The integrability child, proved.** -/
theorem codimTwoTdrrmRatioRadialIntegrable {n : ℕ} :
    CodimTwoTdrrmRatioRadialIntegrableStatementGen.{u} E n := by
  intro _ hdim Y X y δ htol hδ hsplitY hst hss φ R C hRC s hs σ hσ L hpt χ hχ yinf q hy hq
    z r hr τ hτ
  have hψ : Tendsto (fun i => φ (σ (χ i))) atTop atTop :=
    (hRC.1.comp (hσ.comp hχ)).tendsto_atTop
  filter_upwards [CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (s + 2 * τ),
    (htol.comp hψ).eventually (gt_mem_nhds hs)] with i hstart htolS
  set Z := X (φ (σ (χ i))) with hZ
  have htolS' : Z.tolerance < s := htolS
  have hab : Z.T + -s - 2 * τ ≤ Z.T + -s - τ := by linarith
  have hband : Icc (Z.T + -s - 2 * τ) (Z.T + -s - τ) ⊆
      Icc (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) := by
    refine Icc_subset_Icc (by linarith) ?_
    simp only [splittingEnd, one_pow, mul_one]
    linarith
  have hbefore : Icc (Z.T + -s - 2 * τ) (Z.T + -s - τ) ⊆
      Ico (splittingStart Z.T Z.tolerance 1) Z.T :=
    fun t ht => ⟨(hband ht).1, by linarith [ht.2]⟩
  have hys (j : Fin (codimTwoSplitDim n)) :=
    ((hsplitY (φ (σ (χ i)))).smooth j).mono (prod_mono hband Subset.rfl)
  have hq' := almostRadialPotential_contMDiffOn Z.toLimitRow.heatKernel le_rfl hbefore hys r Z.p
  have hF : ContinuousOn (Function.uncurry fun t x => max (almostRadialPotential
      Z.S.base.metric Z.K Z.T r Z.p (y (φ (σ (χ i)))) t x) 0)
      (Icc (Z.T + -s - 2 * τ) (Z.T + -s - τ) ×ˢ univ) :=
    continuous_max.comp_continuousOn
      (hq'.continuousOn.prodMk (continuousOn_const (c := (0 : ℝ))))
  have hst' : splittingStart Z.T Z.tolerance 1 < Z.T + -s := by linarith
  refine ⟨fun t ht => ?_, ?_⟩
  · have h1 : splittingStart Z.T Z.tolerance 1 ≤ t := (hband ht).1
    have hP := Z.toLimitRow.heatKernel.isProbabilityMeasure_conjugate h1
      (show t ≤ Z.T + -s by linarith [ht.2]) (show Z.T + -s ≤ Z.T by linarith) (L.chart (χ i) z)
    have hP' : IsProbabilityMeasure
        (conjugateKernelMeasure Z.S.base.metric Z.K (Z.T + -s) (L.chart (χ i) z) t) := hP
    have hc : Continuous fun x => max (almostRadialPotential
        Z.S.base.metric Z.K Z.T r Z.p (y (φ (σ (χ i)))) t x) 0 := by
      rw [← continuousOn_univ]
      exact hF.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun x _ => ⟨ht, mem_univ x⟩)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · have hcont := Z.toLimitRow.heatKernel.continuousOn_conjugate_moving_integral
      Z.toLimitRow.locallySmooth hst' (show Z.T + -s ≤ Z.T by linarith) (L.chart (χ i) z)
      (fun t ht => ⟨(hband ht).1, by linarith [ht.2]⟩) _ hF
    exact (hcont.mono (uIcc_of_le hab).le).intervalIntegrable

end RicciFlow.Bamler.Structure
