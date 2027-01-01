/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Lem222Worldline
import RicciFlow.Bamler.Structure.LimitRowSliceEngineProved
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioScalar
import RicciFlow.Bamler.Structure.Box210BoundsSmooth
import RicciFlow.Bamler.Structure.Thm1569PotentialTimeDerivProof
import RicciFlow.Bamler.Structure.Thm1569CutoffAlongFlowLineDerivProof
import RicciFlow.Bamler.Structure.LimitRowKernelTendstoFinalTimeProof

/-! # Lemma 22.2, child `R ≥ 0` on `ℛ_{<0}`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Lemma 22.2 (`Lem_LL_in_XX`,
l.7508–7527, where the radicand of (22.4) is `≥ 1`). `lem222ScalarNonneg` proves the frozen
child `Lem222ScalarNonnegStatement E` (`Lem222Worldline.lean`) with no hypotheses.

*Proof.* The scalar curvature `scalar z` of `lem222Spacetime hZ` reads a chart of its atlas, which
is a restricted regular chart `c.toRegularPartChart` of `R.flow`
(`IsHConcentrated.regularPartSpacetime_atlas`, by definition). At a chart time `s < 0` the proved
limit-row slice engine (`limitRowSliceEngine`, Bamler II Thms 9.31/9.58 with `ℛ* = ℛ`) gives
`c.dim = dim E` and a slice convergence of the rows at times `Tᵢ + s` to `(c.Carrier, c.metric s)`;
along it the row scalar curvatures at the chart images converge to `R_{c.metric s}`
(`SliceConvergence.tendsto_metricScalarAt_ratio`). Each row is a Ricci flow on its window
`[Tᵢ - εᵢ⁻¹, Tᵢ]`, so at time `Tᵢ + s` it has past room `s + εᵢ⁻¹` and, by the maximum
principle (Bamler I, `Lem_lower_scal`; `scalar_ge_of_past_room`),
`R ≥ -n / (2 (s + εᵢ⁻¹))`, which tends to `0` since `εᵢ → 0`. Hence the limit is `≥ 0`.

Also proved here (Theorem 15.69, (15.70), TeX l.5585–5586):

* `thm1569PotentialGradientSqBound'`: child (B) `Thm1569PotentialGradientSqBoundStatement'`
  (`Thm1569CutoffAlongFlowLineDerivProof.lean`), `τ |∇f|² ≤ f - W`, from the trace identity
  `thm1569SolitonTraceIdentity` (J256) and `R ≥ 0` in regular charts;
* `thm1569BackwardCutoffMass'_of_chainRule_sectionVolume`: `hmass′` over (A)
  `Thm1569CutoffFlowLineChainRuleStatement` and CT-2/3 `Thm1569CutoffSectionVolumeStatement'`
  alone (`hR`, CT-F, (B) and `hP` proved).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The row bound, eventually `≥ -δ`** (Bamler I, `Lem_lower_scal`): along rows with
tolerances `εᵢ → 0`, for a fixed time `s ≤ 0` and every `δ > 0`, eventually
`R(g_{Tᵢ + s}) ≥ -δ` on the whole row (the past room at `Tᵢ + s` is `s + εᵢ⁻¹ → ∞`). -/
theorem limitRow_eventually_scalar_ge_neg [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {s : ℝ} (hs : s ≤ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ y : (Z i).M,
      -δ ≤ metricScalarAt ((Z i).S.base.metric ((Z i).T + s)) y := by
  set m : ℝ := (Module.finrank ℝ E : ℝ) with hm
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  set A : ℝ := -s + m / (2 * δ) + 1 with hA
  have hq : 0 ≤ m / (2 * δ) := by positivity
  have hApos : 0 < A := by linarith
  filter_upwards [hlim.eventually (gt_mem_nhds (inv_pos.mpr hApos))] with i hi y
  have hε := (Z i).tolerance_mem
  have hinv : A < (Z i).tolerance⁻¹ := by
    have h := inv_strictAnti₀ hε.1 hi
    rwa [inv_inv] at h
  set c : ℝ := s + (Z i).tolerance⁻¹ with hc
  have hc1 : m / (2 * δ) ≤ c := by linarith
  have hcpos : 0 < c := by linarith
  have hstart : splittingStart (Z i).T (Z i).tolerance 1 = (Z i).T - (Z i).tolerance⁻¹ := by
    simp [splittingStart]
  have h := scalar_ge_of_past_room (Z i).flow hcpos
    (a := splittingStart (Z i).T (Z i).tolerance 1) (s := (Z i).T + s)
    (by rw [hstart, hc]; linarith)
    (fun r hr => (Z i).window ⟨hr.1, by linarith [hr.2]⟩) y
  have hkey : m / (2 * c) ≤ δ := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hc1
    nlinarith
  rw [neg_div] at h
  linarith

/-- **`R ≥ 0` in a regular chart of `R.flow` at a chart time `s < 0`**, with `c.dim = dim E`
(the limit-row slice engine and the row bound). -/
theorem lem222_regularChart_dim_and_scalar_nonneg [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {𝓒 : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R 𝓒) (c : R.flow.RegularChart) {s : ℝ}
    (hs : s ∈ c.times) (hs0 : s < 0) (p : c.Carrier) :
    c.dim = Module.finrank ℝ E ∧ 0 ≤ metricScalarAt (c.metric s) p := by
  obtain ⟨hdim, ⟨L⟩⟩ := limitRowSliceEngine.{u} (E := E) Y Z hlim φ R 𝓒 hZ c s hs hs0
  have hdE : c.dim = Module.finrank ℝ E := hdim ⟨p⟩
  refine ⟨hdE, ?_⟩
  have htend := L.tendsto_metricScalarAt_ratio hdE p
  by_contra hneg'
  have hneg := not_le.mp hneg'
  set v := metricScalarAt (c.metric s) p with hv
  have hδ : 0 < -v / 2 := by linarith
  have hev := hZ.1.tendsto_atTop.eventually (limitRow_eventually_scalar_ge_neg hlim hs0.le hδ)
  have hge : -(-v / 2) ≤ v := ge_of_tendsto htend (hev.mono fun i hi => hi _)
  linarith

/-- **`R ≥ 0` at every chart point of time `< 0`** of a chart of `lem222Spacetime hZ`. -/
theorem lem222_scalarCurv_nonneg_of_mem_atlas [NeZero (Module.finrank ℝ E)] {Y : ℝ}
    {Z : ℕ → LimitRow.{u} E Y} (hlim : Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0))
    {φ : ℕ → ℕ} {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {𝓒 : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} (hZ : IsLimitRowSlabLimit Z φ R 𝓒)
    {ψ : RicciFlow.Geometry.SpacetimeChart R.times R.flow.regularPart
      (lem222Spacetime hZ).time} (hψ : ψ ∈ (lem222Spacetime hZ).atlas) (hd : ψ.dim ≠ 0)
    (p : ψ.Carrier × ψ.times) (hp : (p.2 : ℝ) < 0) :
    have : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin ψ.dim))) := ⟨by simpa using hd⟩
    0 ≤ scalarCurv (I := 𝓡 ψ.dim) (ψ.metric p.2) p.1 := by
  intro _
  obtain ⟨c, rfl⟩ := hψ
  rw [← metricScalar_eq_scal]
  exact (lem222_regularChart_dim_and_scalar_nonneg hlim hZ c (c.openTimes_subset p.2.2) hp
    p.1).2

/-- **`Lem222ScalarNonnegStatement`, proved**: `R ≥ 0` on `ℛ_{<0}` (see the module docstring). -/
theorem lem222ScalarNonneg : Lem222ScalarNonnegStatement.{u} E := by
  intro _ Y Z hlim φ R 𝓒 hZ _hW z hz
  unfold RicciFlow.Geometry.RicciFlowSpacetime.scalar
  split_ifs with hd
  · have hp := ((lem222Spacetime hZ).mem_range_chartAt z).choose_spec
    have ht : (((lem222Spacetime hZ).mem_range_chartAt z).choose.2 : ℝ) < 0 := by
      have h := (lem222Spacetime hZ).time_chart_apply ((lem222Spacetime hZ).chartAt z)
        ((lem222Spacetime hZ).mem_range_chartAt z).choose
      rw [hp, lem222Spacetime_time] at h
      rw [← h]
      exact hz
    exact lem222_scalarCurv_nonneg_of_mem_atlas hlim hZ
      ((lem222Spacetime hZ).chartAt_mem_atlas z) hd _ ht
  · exact le_rfl

/-! ## (B): `τ |∇f|² ≤ f - W` -/

/-- **(B) `Thm1569PotentialGradientSqBoundStatement'`, proved** (its `Lem222ScalarNonneg`
antecedent is not needed: `R ≥ 0` is `lem222_regularChart_dim_and_scalar_nonneg`). The trace
`R + Δf = n/(2τ)` (`thm1569SolitonTraceIdentity`, J256) in the second line of (15.70),
`τ(2Δf - |∇f|² + R) + f - n = W`, gives `τ |∇f|² = f - W - τ R ≤ f - W`, `τ = -t`. -/
theorem thm1569PotentialGradientSqBound' {n Δ : ℕ} :
    Thm1569PotentialGradientSqBoundStatement'.{u} E n Δ := by
  intro _hR _ hn _hCS _h3 Y Z hlim φ R C hZ _hW x₀ hx₀ W _hB hsol hsc c t ht ht0 p
  have hO : t ∈ c.openTimes := thm1569_mem_openTimes ht
  have hsx : t < x₀.time := by rw [hx₀]; exact ht0
  obtain ⟨hdim, hR0⟩ :=
    lem222_regularChart_dim_and_scalar_nonneg hlim hZ c (interior_subset ht) ht0 p
  have hcn : c.dim = n := hdim.trans hn
  have hfsm := thm1569_potential_slice_contMDiff hZ.2.1 n x₀ c ht hsx
  have htr := thm1569SolitonTraceIdentity hsol c hcn hO hsx hfsm p
  have hsc' := hsc c t hO hsx p
  unfold DifferentialGeometry.PDE.RicciFlow.Entropy.perelmanDifferentialBracket at hsc'
  rw [finrank_euclideanSpace_fin] at hsc'
  have hn' : (c.dim : ℝ) = n := by exact_mod_cast hcn
  rw [hn', hx₀] at hsc'
  rw [hx₀] at htr
  set f : c.Carrier → ℝ := fun q =>
    thm1569Potential R.flow n x₀ (c.toSpaceTime (q, ⟨t, interior_subset ht⟩)) with hf
  set Lap := laplacian (LeviCivita (c.metric t)) (c.metric t) f p with hLap
  set G := normGradSqFun (c.metric t) f p with hG
  set Rs := metricScalarAt (c.metric t) p with hRs
  have htpos : 0 < -t := by linarith
  have hmul : (0 - t) * (Rs + Lap) = (n : ℝ) / 2 := by
    have ht0' : (0 : ℝ) - t ≠ 0 := by linarith
    rw [htr]
    field_simp
  have key : -t * G = f p - W - (-t) * Rs := by
    linear_combination (-1 : ℝ) * hsc' + 2 * hmul
  have hRs0 : 0 ≤ (-t) * Rs := mul_nonneg htpos.le hR0
  change -t * G ≤ f p - W
  linarith

/-- **`hmass′` over (A) and CT-2/3 only**: `hR` (`lem222ScalarNonneg`), CT-F
(`thm1569FlowLinePotentialConst'`, J256), (B) (`thm1569PotentialGradientSqBound'`) and `hP`
(`thm1569PotentialSublevelPStar`) are proved. -/
theorem thm1569BackwardCutoffMass'_of_chainRule_sectionVolume {n Δ : ℕ}
    (hA : Thm1569CutoffFlowLineChainRuleStatement.{u})
    (hSec : Thm1569CutoffSectionVolumeStatement'.{u} E n Δ) :
    Thm1569BackwardCutoffMassStatement'.{u} E n Δ :=
  thm1569BackwardCutoffMass'_of_scalarNonneg lem222ScalarNonneg thm1569FlowLinePotentialConst' hA
    thm1569PotentialGradientSqBound' hSec thm1569PotentialSublevelPStar

end RicciFlow.Bamler.Structure
