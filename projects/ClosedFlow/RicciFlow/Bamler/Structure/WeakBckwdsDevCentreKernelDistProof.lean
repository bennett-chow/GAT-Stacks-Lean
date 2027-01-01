/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarCentreEarlyChartProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevOffAxisPoleDriftProof

/-! # (CB-lo) and (CB-up): a far point's centre against the base kernel (job J591)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7216 (b) and 7262–7268; Bamler I, arXiv:2008.07093v3, `Lem_monotonicity_W1`.

* **(CB-lo)** `weakBckwdsDevCentreKernelDistLower` proves
  `WeakBckwdsDevCentreKernelDistLowerStatement`: Kantorovich–Rubinstein through the pivot `z`
  (`integral_sub_le_pivot_add_of_lipschitz`, J567) with the far witness, and
  `IsHnCenter.mean_distance_le` for `∫ d_s(z, ·) dν_{x', T; s}`.
* **(CB-up)** `weakBckwdsDevCentreKernelDistUpper` proves
  `WeakBckwdsDevCentreKernelDistUpperStatement`: the `W₁` triangle through `δ_z`,
  `IsHnCenter.mean_distance_le`, and `W₁`-monotonicity of the conjugate kernels of `(x', T)` and
  `(x, T)` from `T` to `s`. Only the window `[s, T]` is regular; the kernel is restricted to it
  by `ClosedUnitRicciSource.isKernel_restrict` (a lower collar from the openness of the regular
  times). For `s = T` the kernel is `δ_x` and the centre is `x'`.
* **Reduced closer** `weakBckwdsDevFarCentreEarlyChart_of_coordBound`: (E12) over (CB-y) and
  (FP) alone.

Guard: no lemma proved through SC, SC-a, FX, WC1/WC2, PW-*, K′, D, D-K, K1, K1-a, `CurvBall` or
`Lem_weak_bckwds_pseudo` is used; no `hstar`, no `hessTensorAt`, no spine box.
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

/-- **(CB-lo) proved.** With the far witness `h`:
`A ≤ ∫ h dν_{x'} - ∫ h dν_x ≤ ∫ d_s(z, ·) dν_{x'} + ∫ d_s(z, ·) dν_x` and
`∫ d_s(z, ·) dν_{x'} ≤ √(Hₙ (T - s))`. -/
theorem weakBckwdsDevCentreKernelDistLower :
    WeakBckwdsDevCentreKernelDistLowerStatement.{u} E := by
  intro X s A x' z hks hsT hfar hz
  obtain ⟨h, hlip, hA⟩ := hfar
  have hpiv := integral_sub_le_pivot_add_of_lipschitz X s
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hks hsT le_rfl x')
    (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hks hsT le_rfl
      X.data.basepoint) z h hlip
  simp only [coe_conjugateKernelProbability] at hpiv
  have hmean : (∫ w, weakBckwdsDevDist X s z w
      ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s)) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) :=
    IsHnCenter.mean_distance_le X.isKernel hks le_rfl hz
  linarith

/-- **(CB-up) proved.** `∫ d_s(z, ·) dν_x ≤ ∫ d_s(z, ·) dν_{x'} + d_{W₁}^{g_s}(ν_{x'}, ν_x)`
(triangle through `δ_z`), `∫ d_s(z, ·) dν_{x'} ≤ √(Hₙ (T - s))` and
`d_{W₁}^{g_s}(ν_{x'}, ν_x) ≤ d_T(x', x)` (`W₁`-monotonicity on the regular window `[s, T]`). -/
theorem weakBckwdsDevCentreKernelDistUpper :
    WeakBckwdsDevCentreKernelDistUpperStatement.{u} E := by
  intro X s x' z hks hsT hreg hz
  rcases hsT.lt_or_eq with hlt | heq
  · have hK := X.isKernel_restrict hks hlt le_rfl hreg
    have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric s X.time :=
      X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
    have hSR : ∀ v ∈ Ioo s X.time, ∀ (p : X.data.M) (w : TangentSpace 𝓘(ℝ, E) p),
        -2 * ricciTensor (X.data.S.base.metric v) p w w ≤
          deriv (fun u => (X.data.S.base.metric u).inner p w w) v := by
      intro v hv p w
      have hh := (metricDerivAt X.data.S X.data.isSolution
        ⟨v, hreg (Ioo_subset_Icc_self hv)⟩ p w w).deriv
      simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
        metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
    have hW := hK.wassersteinOne_conjugate_le hg le_rfl hlt.le le_rfl hSR x' X.data.basepoint
    have hW' := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) hW
    have htri := riemannianWassersteinOne_toReal_triangle (X.data.S.base.metric s)
      (Measure.dirac z).toProbabilityMeasure
      (conjugateKernelProbability X.data.S.base.metric X.kernel hK le_rfl hlt.le le_rfl x')
      (conjugateKernelProbability X.data.S.base.metric X.kernel hK le_rfl hlt.le le_rfl
        X.data.basepoint)
    rw [riemannianWassersteinOne_dirac_toReal_eq_integral,
      riemannianWassersteinOne_dirac_toReal_eq_integral] at htri
    simp only [coe_conjugateKernelProbability] at htri
    have hmean : (∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s)) ≤
        Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) :=
      IsHnCenter.mean_distance_le X.isKernel hks le_rfl hz
    have hd : (riemannianEDistOf (X.data.S.base.metric X.time) x' X.data.basepoint).toReal =
        weakBckwdsDevDist X X.time X.data.basepoint x' :=
      weakBckwdsDevDist_comm X X.time x' X.data.basepoint
    change (∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time X.data.basepoint s)) ≤
      (∫ w, weakBckwdsDevDist X s z w
        ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x' s)) + _ at htri
    linarith
  · subst heq
    have hzx : z = x' := (isHnCenter_same_time_iff _ _ _ _ _).mp hz
    subst hzx
    simp only [conjugateKernelMeasure_self, integral_dirac, sub_self, mul_zero, Real.sqrt_zero,
      zero_add]
    exact (weakBckwdsDevDist_comm X X.time _ _).le

/-- **(E12) over (CB-y) and (FP) alone**: `weakBckwdsDevFarCentreEarlyChart_of_children` with
the proved (CB-lo) and (CB-up). -/
theorem weakBckwdsDevFarCentreEarlyChart_of_coordBound
    (hCy : WeakBckwdsDevFarCentreCoordBoundStatement.{u} E)
    (hFP : WeakBckwdsDevStaticConeFarPointLimitStatement.{u} E) :
    WeakBckwdsDevFarCentreEarlyChartStatement.{u} E :=
  weakBckwdsDevFarCentreEarlyChart_of_children weakBckwdsDevCentreKernelDistLower
    weakBckwdsDevCentreKernelDistUpper hCy hFP

end RicciFlow.Bamler.Structure
