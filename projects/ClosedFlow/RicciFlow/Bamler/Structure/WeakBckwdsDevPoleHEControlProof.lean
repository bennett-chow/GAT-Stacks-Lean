/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevStaticConeFarKernelSplit
import RicciFlow.Bamler.Structure.CentredPolePStarLinearBoundProof

/-! # (FC-H) `WeakBckwdsDevPoleHEControlStatement`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_splitting_map_HE_control_beyond`
(l.6454, proof l.6476–6489), with `Prop_inheriting_bounds` (l.2586) and `Prop_int_ealphaf`
(l.2192), run at an arbitrary pole `(q, T)`.

This is the route of `weakBckwdsDevSplitHEControl` (`WeakBckwdsDevSplitSupProof.lean`) with the
pole `q` in place of the basepoint. That proof uses the basepoint only through the entropy
`X.entropy = 𝒩_{p,T}(1)` and the second moments of the strong splitting map; here both are
hypotheses at `q`. The comparison is set up directly at the point `(z, s₀)`: `D₀ = 133`,
comparison time `s = T - 132`, `W₁` time `r = s₀` (so `ν_{z, s₀; r} = δ_z` and the `W₁`
hypothesis is `∫ d_{s₀}(z, ·) dν_{q, T; s₀} ≤ C`), `L₀ = 131`, `L₁ = 0`, `D = C⁺`,
`R = -131 n / 2` (from `R(s) > -n/2`, one unit after the slab start), and the entropy constant
`A + (n/2) log Q` at scale `132` by `pointedNashEntropy_two_scale`. Then the reproduction
formula, `dν_{z, s₀; s} ≤ C_w e^{f/4} dν_{q, T; s}`, Young
`e^{f/4} |u| ≤ u²/2 + e^{f/2}/2`, `∫ u² dν_{q; s} ≤ Cm` and `∫ e^{f/2} dν_{q; s} ≤ e^{33.5 n}`
(`integral_exp_kernelPotential_le`) give `|yⱼ(s₀, z)| ≤ C_w (Cm/2 + e^{33.5 n}/2)`.

Results used (all row level): `weighted_kernel_measure_comparison_bound`,
`pointedNashEntropy_two_scale`, `scalar_lower_bound_from_earlier_slice`,
`integral_exp_kernelPotential_le`, `ClosedUnitRicciSource.isKernel_restrict`, the kernel
reproduction formula and `riemannianWassersteinOne_dirac_toReal_eq_integral`. No use of
`LemWeakBckwdsPseudoStatement`, (WC1), (WC2), (PW-S/P/R/W), (K′), (D), (D-K), (K1)/(K1-a),
(SC) or (FX).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open MeasureTheory.ProbabilityMeasure DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Variance RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-! ## The constants -/

/-- The scalar constant `R = -131 n / 2` of the comparison (`R / (r - s) ≤ -n/2`). -/
def poleHER (n : ℕ) : ℝ := -(n : ℝ) * 131 / 2

/-- The two-scale entropy factor at `τ₁ = 1`, `τ₂ = 132`, `R₀ = -n / 2`. -/
def poleHEQ (n : ℕ) : ℝ := 132 / 1 * (1 - (2 * (-(n : ℝ) / 2) / n) * (132 - 1))

/-- The entropy constant at the comparison scale `132`. -/
def poleHEEnt (n : ℕ) (A : ℝ) : ℝ := A + (n : ℝ) / 2 * Real.log (poleHEQ n)

/-- The measure-comparison constant `C_w`. -/
def poleHECw (n : ℕ) (A C : ℝ) : ℝ :=
  weightedKernelComparisonConstant n (1 / 4) 0 (poleHER n) (poleHEEnt n A)
    ((C.toNNReal : ℝ≥0) : ℝ) ((131 : ℝ≥0) : ℝ) ((0 : ℝ≥0) : ℝ)

/-- The final constant `C_w (Cm/2 + e^{(n + 66 n)/2}/2)`. -/
def poleHEConst (n : ℕ) (A C Cm : ℝ) : ℝ :=
  poleHECw n A C *
    (1 / 2 * Cm + 1 / 2 * Real.exp (((n : ℝ) - 132 * (-(n : ℝ) / 2)) * (1 / 2)))

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **(FC-H), proved.** `D₀ = 133`, `Cb = poleHEConst n A C Cm`. -/
theorem weakBckwdsDevPoleHEControl : WeakBckwdsDevPoleHEControlStatement.{u} E := by
  intro hn A C
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  refine ⟨133, by norm_num, fun Cm => ⟨poleHEConst (Module.finrank ℝ E) A C Cm, ?_⟩⟩
  intro X k y q hreg hks hsm hheat hN hmom s₀ hs₀ z hz j
  have : Nonempty X.data.M := ⟨q⟩
  set T := X.time with hT_def
  obtain ⟨s, hs_def⟩ : ∃ s : ℝ, s = T - 132 := ⟨_, rfl⟩
  -- the slab `[T - 133, T]`
  have hab : T - 133 < T := by linarith
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (T - 133) T X.kernel :=
    X.isKernel_restrict hks hab le_rfl hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric (T - 133) T :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hflow : Ioo (T - 133) T ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hcar : Icc (T - 133) T ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have has : T - 133 ≤ s := by rw [hs_def]; linarith
  have hsr : s < s₀ := by rw [hs_def]; linarith [hs₀.1]
  have hs₀T : s₀ ≤ T := by linarith [hs₀.2]
  have hsT : s < T := by linarith
  have hrs1 : 1 ≤ s₀ - s := by rw [hs_def]; linarith [hs₀.1]
  have hrs2 : s₀ - s ≤ 131 := by rw [hs_def]; linarith [hs₀.2]
  have hn0 : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  -- scalar curvature at `s`, one unit after the slab start
  have hlow : ∀ x, -(Module.finrank ℝ E : ℝ) / 2 < X.data.S.scalar s x := by
    intro x
    have h := scalar_lower_bound_from_earlier_slice X.data.S X.data.isSolution
      (by linarith : T - 133 < s)
      (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩) x
    have e : s - (T - 133) = 1 := by rw [hs_def]; ring
    rwa [e, mul_one] at h
  have hR : ∀ x, poleHER (Module.finrank ℝ E) / (s₀ - s) ≤
      metricScalarAt (X.data.S.base.metric s) x := by
    intro x
    refine le_trans ?_ (hlow x).le
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < s₀ - s)]
    unfold poleHER
    nlinarith [mul_nonneg hn0 (sub_nonneg.mpr hrs2)]
  -- Nash entropy at `s` from `𝒩_{q,T}(1) ≥ -A`
  have hNs : -poleHEEnt (Module.finrank ℝ E) A ≤
      pointedNashEntropy X.data.S.base.metric X.kernel s T q := by
    have e : T - 132 = s := hs_def.symm
    have h2 := pointedNashEntropy_two_scale X.data.S X.data.isSolution hK hg le_rfl hflow hcar
      hn one_pos (by norm_num : (1 : ℝ) ≤ 132) (by linarith : (132 : ℝ) ≤ T - (T - 133)) q
      (R₀ := -(Module.finrank ℝ E : ℝ) / 2)
      (by rw [e]; exact fun x => (hlow x).le)
    obtain ⟨-, h2, -⟩ := h2
    rw [e] at h2
    have h3 : pointedNashEntropy X.data.S.base.metric X.kernel (T - 1) T q -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (poleHEQ (Module.finrank ℝ E)) ≤
        pointedNashEntropy X.data.S.base.metric X.kernel s T q := h2
    unfold poleHEEnt
    linarith
  -- the `W₁` input at `r = s₀`, where `ν_{z, s₀; s₀} = δ_z`
  have hW : (riemannianWassersteinOne (X.data.S.base.metric s₀)
      (conjugateKernelProbability X.data.S.base.metric X.kernel hK (has.trans hsr.le) hs₀T
        le_rfl q)
      (conjugateKernelProbability X.data.S.base.metric X.kernel hK (has.trans hsr.le) le_rfl
        hs₀T z)).toReal ≤ (C.toNNReal : ℝ) * Real.sqrt (s₀ - s) := by
    rw [conjugateKernelProbability_self, riemannianWassersteinOne_comm,
      riemannianWassersteinOne_dirac_toReal_eq_integral]
    have h1 : (1 : ℝ) ≤ Real.sqrt (s₀ - s) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt hrs1
    calc _ ≤ C := hz
      _ ≤ (C.toNNReal : ℝ) := Real.le_coe_toNNReal C
      _ ≤ _ := le_mul_of_one_le_right (NNReal.coe_nonneg _) h1
  -- `Prop_inheriting_bounds` at `r = s₀`
  have hcomp := weighted_kernel_measure_comparison_bound (α₀ := 1 / 4) (α₁ := 0)
    (by norm_num) (by norm_num) (poleHER (Module.finrank ℝ E))
    (poleHEEnt (Module.finrank ℝ E) A) C.toNNReal 131 0
    (by simp) X.data.S X.data.isSolution hK hg hflow hcar has hsr hs₀T le_rfl le_rfl hs₀T q z
    hR
    (by push_cast; linarith [hs₀.1])
    (by simp) hW (Or.inl hNs)
  -- probability measures
  have h1prob : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s) :=
    hK.isProbabilityMeasure_conjugate has hsr.le hs₀T z
  have h0prob : IsProbabilityMeasure
      (conjugateKernelMeasure X.data.S.base.metric X.kernel T q s) :=
    hK.isProbabilityMeasure_conjugate has hsT.le le_rfl q
  -- continuity of the slices
  have hsmem : s ∈ Icc (T - 133) T := ⟨has, hsT.le⟩
  have hu : Continuous (y j s) :=
    continuousOn_univ.mp ((hsm j).continuousOn.uncurry_left s hsmem)
  have hf : Continuous (kernelPotential X.data.S.base.metric X.kernel s T q) :=
    (kernelPotential_contMDiff hK has hsT le_rfl q).continuous
  -- the reproduction formula
  have hrep : y j s₀ z =
      ∫ x, y j s x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s := by
    have hsub : Icc s s₀ ⊆ Icc (T - 133) T := Icc_subset_Icc has hs₀T
    have hh := hK.eq_kernelEvolution_of_heat_solution_on_subinterval has hsr hs₀T
      (isHeatSolution_of_contMDiffOn X.data.S.base.metric s s₀ (y j)
        ((hsm j).mono (prod_mono hsub Subset.rfl))
        (fun t ht x => (hheat j t (hsub ht) x).mono hsub)) s₀ ⟨hsr.le, le_rfl⟩ z
    rw [hK.kernelEvolution_eq_integral has hsr.le hs₀T z (y j s)] at hh
    exact hh
  -- the second moment at `q`
  have hF := hmom j s hsmem
  -- `Prop_int_ealphaf`
  have hE : (∫ x, Real.exp (1 / 2 * kernelPotential X.data.S.base.metric X.kernel s T q x)
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T q s) ≤
        Real.exp (((Module.finrank ℝ E : ℝ) - 132 * (-(Module.finrank ℝ E : ℝ) / 2)) *
          (1 / 2)) := by
    have h := integral_exp_kernelPotential_le X.data.S X.data.isSolution
      hflow hg hK has hsT le_rfl q
      (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2))
      (Rmin := -(Module.finrank ℝ E : ℝ) / 2) (fun x => (hlow x).le)
    have e : T - s = 132 := by rw [hs_def]; ring
    rwa [e] at h
  -- the measure comparison without the trivial weight
  set u := y j s with hu_def
  set f := kernelPotential X.data.S.base.metric X.kernel s T q with hf_def
  set Cw := poleHECw (Module.finrank ℝ E) A C with hCw_def
  have hCw : 0 < Cw := weightedKernelComparisonConstant_pos _ _ _ _ _ _ _ _
  have hcomp' : conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s ≤
      ENNReal.ofReal Cw • (conjugateKernelMeasure X.data.S.base.metric X.kernel T q s).withDensity
        (fun x => ENNReal.ofReal (Real.exp (1 / 4 * f x))) := by
    have h1 : (conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s).withDensity
        (fun x => ENNReal.ofReal (Real.exp (0 *
          kernelPotential X.data.S.base.metric X.kernel s s₀ z x))) =
        conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s := by
      simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one]
      exact withDensity_one
    rw [← h1]
    exact hcomp
  -- the pointwise Young inequality
  let G : X.data.M → ℝ := fun x => 1 / 2 * u x ^ 2 + 1 / 2 * Real.exp (1 / 2 * f x)
  have hG0 : ∀ x, 0 ≤ G x := fun x => by positivity
  have hpt : ∀ x, ENNReal.ofReal (Real.exp (1 / 4 * f x)) * ENNReal.ofReal |u x| ≤
      ENNReal.ofReal (G x) := by
    intro x
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hsq : Real.exp (1 / 2 * f x) = Real.exp (1 / 4 * f x) ^ 2 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have key : G x - Real.exp (1 / 4 * f x) * |u x| =
        (|u x| - Real.exp (1 / 4 * f x)) ^ 2 / 2 := by
      simp only [G]
      rw [hsq, ← sq_abs (u x)]
      ring
    have hnn : 0 ≤ (|u x| - Real.exp (1 / 4 * f x)) ^ 2 / 2 := by positivity
    linarith
  have huint : Integrable u (conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s) :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGc : Continuous G := by
    simp only [G]
    fun_prop
  have hGint : Integrable G (conjugateKernelMeasure X.data.S.base.metric X.kernel T q s) :=
    hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : ∫⁻ x, ENNReal.ofReal |u x|
      ∂conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s ≤
      ENNReal.ofReal Cw * ∫⁻ x, ENNReal.ofReal (G x)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T q s := by
    have hwm : Measurable fun x => ENNReal.ofReal (Real.exp (1 / 4 * f x)) :=
      (Real.continuous_exp.comp (continuous_const.mul hf)).measurable.ennreal_ofReal
    have hum : Measurable fun x => ENNReal.ofReal |u x| :=
      hu.abs.measurable.ennreal_ofReal
    calc _ ≤ ∫⁻ x, ENNReal.ofReal |u x| ∂(ENNReal.ofReal Cw •
          (conjugateKernelMeasure X.data.S.base.metric X.kernel T q s).withDensity
            (fun x => ENNReal.ofReal (Real.exp (1 / 4 * f x)))) :=
          lintegral_mono' hcomp' le_rfl
      _ = ENNReal.ofReal Cw * ∫⁻ x, ENNReal.ofReal |u x| ∂(conjugateKernelMeasure
          X.data.S.base.metric X.kernel T q s).withDensity
            (fun x => ENNReal.ofReal (Real.exp (1 / 4 * f x))) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ = ENNReal.ofReal Cw * ∫⁻ x, ENNReal.ofReal (Real.exp (1 / 4 * f x)) *
          ENNReal.ofReal |u x| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T q s := by
          rw [lintegral_withDensity_eq_lintegral_mul _ hwm hum]
          rfl
      _ ≤ _ := by gcongr with x; exact hpt x
  have hA2 : (∫ x, |u x| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s) ≤
      Cw * ∫ x, G x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T q s := by
    rw [← ofReal_integral_eq_lintegral_ofReal huint.abs
        (Eventually.of_forall fun x => abs_nonneg (u x)),
      ← ofReal_integral_eq_lintegral_ofReal hGint (Eventually.of_forall hG0),
      ← ENNReal.ofReal_mul hCw.le] at hL
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hCw.le (integral_nonneg hG0))).mp hL
  have hA3 : (∫ x, G x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T q s) =
      1 / 2 * (∫ x, u x ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T q s)
        + 1 / 2 * ∫ x, Real.exp (1 / 2 * f x)
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T q s := by
    have h2 : Integrable (fun x => u x ^ 2)
        (conjugateKernelMeasure X.data.S.base.metric X.kernel T q s) :=
      (hu.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3 : Integrable (fun x => Real.exp (1 / 2 * f x))
        (conjugateKernelMeasure X.data.S.base.metric X.kernel T q s) :=
      (Real.continuous_exp.comp (continuous_const.mul hf)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp only [G]
    rw [integral_add (h2.const_mul _) (h3.const_mul _), integral_const_mul, integral_const_mul]
  -- the final estimate
  have hfin : 1 / 2 * (∫ x, u x ^ 2 ∂conjugateKernelMeasure X.data.S.base.metric
      X.kernel T q s) + 1 / 2 * (∫ x, Real.exp (1 / 2 * f x)
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T q s) ≤
      1 / 2 * Cm + 1 / 2 *
        Real.exp (((Module.finrank ℝ E : ℝ) - 132 * (-(Module.finrank ℝ E : ℝ) / 2)) *
          (1 / 2)) := by
    linarith
  calc |y j s₀ z|
      ≤ ∫ x, |u x| ∂conjugateKernelMeasure X.data.S.base.metric X.kernel s₀ z s := by
        rw [hrep]; exact abs_integral_le_integral_abs
    _ ≤ Cw * ∫ x, G x ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T q s := hA2
    _ ≤ Cw * (1 / 2 * Cm + 1 / 2 *
          Real.exp (((Module.finrank ℝ E : ℝ) - 132 * (-(Module.finrank ℝ E : ℝ) / 2)) *
            (1 / 2))) := by
        rw [hA3]; exact mul_le_mul_of_nonneg_left hfin hCw.le
    _ = poleHEConst (Module.finrank ℝ E) A C Cm := by
        rw [hCw_def]; rfl

end RicciFlow.Bamler.Structure
