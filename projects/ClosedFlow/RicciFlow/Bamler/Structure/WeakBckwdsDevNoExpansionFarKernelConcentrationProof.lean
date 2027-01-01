/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarKernelConcentrationProof

/-! # The far-kernel concentration is equivalent to the mass-ball child (K1)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Claim `Cl_x_pp_no_expansion`,
lines 7240–7288. Target: `WeakBckwdsDevNoExpansionFarKernelConcentrationStatement`
(`WeakBckwdsDevNoExpansionFarPotentialLowerProof.lean:76`): for far points `x'ᵢ`,
`d_{W₁}^{tᵢ}(δ_{x'ᵢ}, ν_{x'ᵢ,Tᵢ; tᵢ}) ≤ C₁` eventually, with `C₁` fixed before `A` and `R`.

**Why no route through the pole or the variance bound alone.** The variance bound and the
existence of `Hₙ`-centres (proved: `exists_isHnCenter_of_regular`,
`IsHnCenter.mean_distance_le`) reduce the target to `d_{tᵢ}(x'ᵢ, cᵢ) ≤ C` for an `Hₙ`-centre
`cᵢ` of `ν_{x'ᵢ; tᵢ}`. Any bound on this through the pole passes through
`d_{W₁}^{tᵢ}(ν_{xᵢ; tᵢ}, ν_{x'ᵢ; tᵢ})`, which is `≥ A` by the far hypothesis and `≤ R` by
`W₁`-monotonicity; but `C₁` is chosen before `A` and `R`. The bound is local at `x'ᵢ` and fails
for general flows (a point on a thin cigar-like region of scale `ρ` has its centre at distance
`≈ τ/ρ`). At time `Tᵢ` the slice near `x'ᵢ` is almost Euclidean (hypothesis (v)), but passing to
the earlier slice `tᵢ` needs either backward pseudolocality (`Thm_bckwds_pseudo`, line 1160,
proved at line 7835 from the limit structure theory, which rests on `Prop_reg_codim_4` and so on
this lemma: circular) or the source's flatness of the limit at the far points plus forward
pseudolocality from `t*` and the `P*`-containment (lines 7262–7285), which is (K1).

**This file.** `weakBckwdsDevFarKernelMassBall_of_concentration` proves (K1)
`WeakBckwdsDevFarKernelMassBallStatement` from the target (`zᵢ = x'ᵢ`, `A' = 2 max C₁ 0 + 1`,
Markov). With `weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall`
(`WeakBckwdsDevFarKernelConcentrationProof.lean`) the two statements are equivalent
(`weakBckwdsDevNoExpansionFarKernelConcentration_iff_massBall`): any proof of the target is a
proof of (K1).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **A first-moment bound puts more than half the kernel's mass near the base point.** On one
row with a slice `s ∈ [kernelStart, T]`: if `∫ h dν_{p,T; s} ≤ h(p) + C` for every `h` that is
`1`-Lipschitz for `d_s`, then `ν_{p,T; s}(B_s(p, 2 max C 0 + 1)) > 1/2` (Markov for `d_s(p, ·)`). -/
theorem weakBckwdsDevKernelHalfBall_of_concentration (X : ClosedUnitRicciSource.{u} E)
    {s C : ℝ} {p : X.data.M} (has : X.kernelStart ≤ s) (hsT : s ≤ X.time)
    (hconc : ∀ h : X.data.M → ℝ, (∀ a b, |h a - h b| ≤ weakBckwdsDevDist X s a b) →
      ∫ z, h z ∂(conjugateKernelMeasure X.data.S.base.metric X.kernel X.time p s) ≤ h p + C) :
    1 / 2 < (conjugateKernelMeasure X.data.S.base.metric X.kernel X.time p s).real
      {w | weakBckwdsDevDist X s p w < 2 * max C 0 + 1} := by
  let : PseudoMetricSpace X.data.M := (X.data.S.base.metric s).toPseudoMetricSpace
  have := X.isKernel.isProbabilityMeasure_conjugate has hsT le_rfl p
  set ν := conjugateKernelMeasure X.data.S.base.metric X.kernel X.time p s
  have hdc : Continuous (fun w => dist p w) := continuous_const.dist continuous_id
  have hdi : Integrable (fun w => dist p w) ν :=
    hdc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdC : ∫ w, dist p w ∂ν ≤ C := by
    have h := hconc (fun w => dist p w) fun a b => by
      change |dist p a - dist p b| ≤ dist a b
      rw [dist_comm p a, dist_comm p b]
      exact abs_dist_sub_le a b p
    simpa only [dist_self, zero_add] using h
  set a := 2 * max C 0 + 1 with ha
  have hM : 0 ≤ max C 0 := le_max_right _ _
  have hCM : C ≤ max C 0 := le_max_left _ _
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (Eventually.of_forall fun w => (dist_nonneg : 0 ≤ dist p w)) hdi a
  have hcl : MeasurableSet {w | a ≤ dist p w} :=
    (isClosed_le continuous_const hdc).measurableSet
  have hcomp : {w | weakBckwdsDevDist X s p w < a} = {w | a ≤ dist p w}ᶜ := by
    ext w
    change weakBckwdsDevDist X s p w < a ↔ ¬ a ≤ dist p w
    exact not_le.symm
  rw [hcomp, probReal_compl_eq_one_sub hcl]
  nlinarith

/-- **(K1) from the concentration.** With `A₀, C₁` from the target take `zᵢ = x'ᵢ` and
`A' = 2 max C₁ 0 + 1`: `d_{tᵢ}(x'ᵢ, x'ᵢ) = 0 ≤ A'`, and Markov for `d_{tᵢ}(x'ᵢ, ·)`
(`weakBckwdsDevKernelHalfBall_of_concentration`) gives `ν_{x'ᵢ; tᵢ}(B_{tᵢ}(x'ᵢ, A')) > 1/2`. -/
theorem weakBckwdsDevFarKernelMassBall_of_concentration
    (hconc : WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E) :
    WeakBckwdsDevFarKernelMassBallStatement.{u} E := by
  intro n hdim h2n Y X D ε y U ψ hrows t ht L hL
  obtain ⟨A₀, C₁, hC⟩ := hconc n hdim h2n Y X D ε y U ψ hrows t ht L hL
  have hσ : Tendsto L.subsequence atTop atTop := L.strictMono.tendsto_atTop
  refine ⟨A₀, 2 * max C₁ 0 + 1, fun A hA R x' hx' => ?_⟩
  filter_upwards [hC A hA R x' hx', hσ.eventually (hrows.eventually_slice ht)] with i hi hsl
  refine ⟨x' (L.subsequence i), ?_,
    weakBckwdsDevKernelHalfBall_of_concentration _ hsl.1 hsl.2 hi⟩
  let : PseudoMetricSpace (X (L.subsequence i)).data.M :=
    ((X (L.subsequence i)).data.S.base.metric (t (L.subsequence i))).toPseudoMetricSpace
  have h0 : weakBckwdsDevDist (X (L.subsequence i)) (t (L.subsequence i))
      (x' (L.subsequence i)) (x' (L.subsequence i)) = 0 := dist_self (x' (L.subsequence i))
  rw [h0]
  have := le_max_right C₁ 0
  linarith

/-- **The concentration child and (K1) are equivalent.** -/
theorem weakBckwdsDevNoExpansionFarKernelConcentration_iff_massBall :
    WeakBckwdsDevNoExpansionFarKernelConcentrationStatement.{u} E ↔
      WeakBckwdsDevFarKernelMassBallStatement.{u} E :=
  ⟨weakBckwdsDevFarKernelMassBall_of_concentration,
    weakBckwdsDevNoExpansionFarKernelConcentration_of_massBall⟩

end RicciFlow.Bamler.Structure
