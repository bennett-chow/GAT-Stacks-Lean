/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSubconvergeVarying
import RicciFlow.Bamler.Structure.LimitRowRegularStarParabolic
import RicciFlow.Bamler.Kernel.NashGaussian
import RicciFlow.Bamler.Variance.GaussianTail
import RicciFlow.Bamler.Variance.Centers
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # The Gaussian transport bound on a limit row, import-clean

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(l.5915–5949); Bamler I, arXiv:2008.07093v3, `Thm_HK_pointwise_Gaussian`
(`eq_Gaussian_HK_bound_1`, `ε = 1`) and `Prop_NN_basic_properties` (monotonicity of `𝒩` in the
scale and the two-scale comparison under a scalar lower bound).

`limitRowRegularScaleTransport'` proves `LimitRowRegularScaleTransportStatement' E`
(`LimitRowRegularScaleSubconvergeVarying.lean`).

The row lemmas `start_lt_of_half_le'`, `slab_superRicci'` and `kernel_le_gaussian_at_center'`
are ported (same proofs) from `Thm1560RowSlabGaussianProof.lean`, whose import closure is not
clean. New here:

* `LimitRow.dirac_wassersteinOnePrimal_slabConjugate_le`: the transport distance from a point
  mass at `w` to the pole kernel of the slab pair at time `t` is at most `d(c, w) + √(H_n |t|)`
  for an `H_n`-centre `c` of the pole kernel at `T + t`;
* `LimitRow.pointedNash_ge_of_scale`: `𝒩_{p,T}(s) ≥ -Y - (n/2) log(1 + 4a)` for
  `0 < s ≤ 2a` with `shiftStart ≤ -2s`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Bamler.HeatKernelBootstrap
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow Bamler.SmoothFlow
open RicciFlow.Geometry.ModelChange RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Integral.Measure
open scoped ENNReal Topology NNReal Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRow

variable {Y : ℝ}

private local instance (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-- Integral of a constant plus a function against a probability measure. -/
theorem lintegral_const_add_of_prob' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (C : ℝ≥0∞) (g : α → ℝ≥0∞) :
    ∫⁻ v, (C + g v) ∂μ = C + ∫⁻ v, g v ∂μ := by
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]

/-- The row start lies strictly below `T + s` for `s ≥ shiftStart / 2`. -/
theorem start_lt_of_half_le' (X : LimitRow.{u} E Y) {s : ℝ} (hs : X.shiftStart / 2 ≤ s) :
    splittingStart X.T X.tolerance 1 < X.T + s := by
  have h1 := X.shiftStart_eq
  have h2 := X.shiftStart_lt
  linarith

/-- Super-Ricci flow inequality on the open row slab. -/
theorem slab_superRicci' (X : LimitRow.{u} E Y) :
    ∀ r ∈ Ioo (splittingStart X.T X.tolerance 1) X.T, ∀ (x : X.M)
      (v : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (X.S.base.metric r) x v v ≤
        deriv (fun q => (X.S.base.metric q).inner x v v) r := by
  intro r hr x v
  have hh := (metricDerivAt X.S X.isSolutionOn ⟨r, X.regularSlab hr⟩ x v v).deriv
  simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
    metricRicciAt_apply_eq_ricciTensor] using hh.symm.le

/-- **The smooth width-`9` Gaussian bound at an `H_n`-centre on a limit row** (ported). -/
theorem kernel_le_gaussian_at_center' [NeZero (Module.finrank ℝ E)] (X : LimitRow.{u} E Y)
    {s t : ℝ} (hs : X.shiftStart / 2 ≤ s) (hst : s < t) (ht : t ≤ 0) (x c y : X.M)
    (hc : IsHnCenter X.S.base.metric X.K x (X.T + t) (X.T + s) c) :
    X.K x (X.T + t) y (X.T + s) ≤
      gaussianKernelBound (Module.finrank ℝ E) (-(Module.finrank ℝ E : ℝ) / 2) 1 *
        (t - s) ^ (-((Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-pointedNashEntropy X.S.base.metric X.K (X.T + s) (X.T + t) x) *
        Real.exp (-((riemannianEDistOf (X.S.base.metric (X.T + s)) c y).toReal ^ 2 /
          (9 * (t - s)))) := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hstart := X.start_lt_of_half_le' hs
  have hss := X.shiftStart_eq
  have hs0 := X.shiftStart_lt
  have hτ : 0 < t - s := sub_pos.2 hst
  have hst' : X.T + s < X.T + t := by linarith
  have htb : X.T + t ≤ X.T := by linarith
  have hR : ∀ y : X.M, -(Module.finrank ℝ E : ℝ) / (2 * (t - s)) ≤
      metricScalarAt (X.S.family.metric (X.T + s)) y := by
    intro y
    have : Nonempty X.M := ⟨y⟩
    have h := scalar_lower_bound_from_earlier_slice X.S X.isSolutionOn hstart
      ((Icc_subset_Icc_right (by linarith)).trans X.window)
      ((Ioo_subset_Ioo_right (by linarith)).trans X.regularSlab) y
    refine le_trans ?_ h.le
    have hgap : t - s ≤ X.T + s - splittingStart X.T X.tolerance 1 := by linarith
    have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hn'.le (by linarith) (by linarith)
  have h := (kernel_gaussian_bounds X.S X.isSolutionOn X.heatKernel X.locallySmooth
    X.regularSlab X.window hstart.le hst' htb hn _ hR one_pos x).1 c hc y
  have hts : X.T + t - (X.T + s) = t - s := by ring
  have hRτ : -(Module.finrank ℝ E : ℝ) / (2 * (t - s)) * (t - s) =
      -(Module.finrank ℝ E : ℝ) / 2 := by
    field_simp
  rw [hts, hRτ, show (8 : ℝ) + 1 = 9 by norm_num, neg_div (9 * (t - s))] at h
  exact h

/-- **Transport from a point mass to the pole kernel of the slab pair, through an
`H_n`-centre.** -/
theorem dirac_wassersteinOnePrimal_slabConjugate_le [NeZero (Module.finrank ℝ E)]
    (X : LimitRow.{u} E Y) (t : X.slabPair.times) (w : X.slabPair.flow.Slice t) (c : X.M)
    (hc : IsHnCenter X.S.base.metric X.K X.p X.T (X.T + t) c) :
    wassersteinOnePrimal (Measure.dirac w).toProbabilityMeasure
        (X.slabPair.conjugate.probability t) ≤
      ENNReal.ofReal ((riemannianEDistOf (X.S.base.metric (X.T + t)) c
        (show X.M from w.val)).toReal +
        Real.sqrt (Hn (Module.finrank ℝ E) * (-(t : ℝ)))) := by
  let t' : Icc X.shiftStart 0 := t
  have ht0 : (t' : ℝ) ≤ 0 := t'.2.2
  have hstart : splittingStart X.T X.tolerance 1 ≤ X.T + t' := by
    have h1 := X.shiftStart_eq
    have h2 : X.shiftStart ≤ (t' : ℝ) := t'.2.1
    linarith
  have htT : X.T + (t' : ℝ) ≤ X.T := by linarith
  have hmean := IsHnCenter.mean_distance_le X.heatKernel hstart le_rfl hc
  rw [show X.T - (X.T + (t : ℝ)) = -(t : ℝ) by ring] at hmean
  have hmetric : X.shiftMetric t' = X.S.base.metric (X.T + t') := X.shiftMetric_apply t'
  have hed : ∀ v w : X.M, edist (α := X.slabFlow.Slice t') v w =
      ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + t')) v w).toReal := by
    intro v w
    have hne : edist (α := X.slabFlow.Slice t') v w ≠ ⊤ := edist_ne_top _ _
    have he : edist (α := X.slabFlow.Slice t') v w =
        riemannianEDistOf (X.S.base.metric (X.T + t')) v w := by
      change riemannianEDistOf (X.shiftMetric t') v w = _
      rw [hmetric]
    rw [he] at hne ⊢
    rw [ENNReal.ofReal_toReal hne]
  have hP : IsProbabilityMeasure
      (conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t')) :=
    X.heatKernel.isProbabilityMeasure_conjugate hstart htT le_rfl X.p
  have hint : Integrable (fun y => (riemannianEDistOf (X.S.base.metric (X.T + t')) c y).toReal)
      (conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t')) := by
    let : PseudoMetricSpace X.M := (X.S.base.metric (X.T + t')).toPseudoMetricSpace
    have hcont : Continuous (fun y => dist c y) := continuous_const.dist continuous_id
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [wassersteinOnePrimal_dirac]
  have hiso := X.slabConjugate.restrictSupport_isometry t'
  have hme := X.slabConjugate.restrictSupport_measurableEmbedding t'
  have hfm : Measurable fun v : X.slabFlow.Slice t' =>
      edist (α := X.slabFlow.Slice t') w.val v :=
    (continuous_const.edist continuous_id).measurable
  calc ∫⁻ y, edist w y ∂(X.slabPair.conjugate.probability t :
        Measure (X.slabPair.flow.Slice t))
      = ∫⁻ y, edist (α := X.slabFlow.Slice t') w.val y.val
          ∂(X.slabPair.conjugate.probability t : Measure (X.slabPair.flow.Slice t)) := by
        refine lintegral_congr fun y => ?_
        exact (hiso.edist_eq w y).symm
    _ = ∫⁻ v, edist (α := X.slabFlow.Slice t') w.val v
          ∂(Measure.map (α := X.slabPair.flow.Slice t) (β := X.slabFlow.Slice t')
            (fun y => y.val)
            (X.slabPair.conjugate.probability t : Measure (X.slabPair.flow.Slice t))) :=
        (lintegral_map hfm hme.measurable).symm
    _ = ∫⁻ v : X.M, edist (α := X.slabFlow.Slice t') w.val v
          ∂(conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t')) := by
        rw [← X.slabConjugate_probability t',
          ← ofConjugateHeatFlowSupport_map_probability X.slabConjugate t']
        rfl
    _ ≤ ∫⁻ v : X.M, (edist (α := X.slabFlow.Slice t') w.val c +
          edist (α := X.slabFlow.Slice t') c v)
          ∂(conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t')) :=
        lintegral_mono fun v => edist_triangle _ _ _
    _ = edist (α := X.slabFlow.Slice t') w.val c +
          ∫⁻ v : X.M, ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + t')) c v).toReal
          ∂(conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t')) := by
        exact (lintegral_const_add_of_prob' _ _ _).trans
          (congrArg _ (lintegral_congr fun v => hed c v))
    _ = ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + t')) c
            (show X.M from w.val)).toReal +
          ENNReal.ofReal (∫ v, (riemannianEDistOf (X.S.base.metric (X.T + t')) c v).toReal
          ∂(conjugateKernelMeasure X.S.base.metric X.K X.T X.p (X.T + t'))) := by
        refine congrArg₂ (· + ·)
          ((edist_comm (α := X.slabFlow.Slice t') _ _).trans (hed c w.val)) ?_
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)).symm
    _ ≤ ENNReal.ofReal (riemannianEDistOf (X.S.base.metric (X.T + t')) c
            (show X.M from w.val)).toReal +
          ENNReal.ofReal (Real.sqrt (Hn (Module.finrank ℝ E) * (-(t : ℝ)))) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal hmean)
    _ = _ := (ENNReal.ofReal_add ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).symm

/-- **The Nash entropy of the pole at scale `s ∈ (0, 2a]`** is at least
`-Y - (n/2) log(1 + 4a)` when the slab starts at or below `-2s`: for `s ≤ 1` by monotonicity in
the scale from the entropy field at scale `1`; for `s > 1` by the two-scale comparison with the
scalar floor `R ≥ -n/(2s)` at `T - s`. -/
theorem pointedNash_ge_of_scale [NeZero (Module.finrank ℝ E)] (X : LimitRow.{u} E Y) {a s : ℝ}
    (hs : 0 < s) (hsa : s ≤ 2 * a) (hstart : X.shiftStart ≤ -2 * s) :
    -Y - (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + 4 * a) ≤
      pointedNashEntropy X.S.base.metric X.K (X.T - s) X.T X.p := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  have hss := X.shiftStart_eq
  have htol : 1 < X.tolerance⁻¹ := (one_lt_inv₀ X.tolerance_mem.1).2 X.tolerance_mem.2
  have hsplit : splittingStart X.T X.tolerance 1 = X.T - X.tolerance⁻¹ := by
    simp only [splittingStart]
    ring
  have hY := X.entropy
  have hlog0 : 0 ≤ Real.log (1 + 4 * a) := Real.log_nonneg (by linarith)
  have hnl : 0 ≤ (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + 4 * a) := by positivity
  rcases le_or_gt s 1 with hs1 | hs1
  · have hanti := pointedNashEntropy_antitoneOn_scale X.S X.isSolutionOn X.heatKernel
      X.locallySmooth le_rfl X.regularSlab X.window hn X.p
    have h := hanti ⟨hs, by rw [hsplit]; linarith⟩ ⟨one_pos, by rw [hsplit]; linarith⟩ hs1
    have h' : pointedNashEntropy X.S.base.metric X.K (X.T - 1) X.T X.p ≤
        pointedNashEntropy X.S.base.metric X.K (X.T - s) X.T X.p := h
    linarith
  · have : Nonempty X.M := ⟨X.p⟩
    have hgap : s ≤ X.T - s - splittingStart X.T X.tolerance 1 := by linarith
    have hR : ∀ y, -(Module.finrank ℝ E : ℝ) / (2 * s) ≤ X.S.scalar (X.T - s) y := by
      intro y
      have h := scalar_lower_bound_from_earlier_slice X.S X.isSolutionOn
        (show splittingStart X.T X.tolerance 1 < X.T - s by linarith)
        ((Icc_subset_Icc_right (by linarith)).trans X.window)
        ((Ioo_subset_Ioo_right (by linarith)).trans X.regularSlab) y
      refine le_trans ?_ h.le
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left hn'.le (by linarith) (by linarith)
    have h := pointedNashEntropy_two_scale X.S X.isSolutionOn X.heatKernel X.locallySmooth
      le_rfl X.regularSlab X.window hn one_pos hs1.le (by linarith) X.p hR
    have hfac : s / 1 * (1 - (2 * (-(Module.finrank ℝ E : ℝ) / (2 * s)) /
        (Module.finrank ℝ E : ℝ)) * (s - 1)) = 2 * s - 1 := by
      field_simp
      ring
    rw [hfac] at h
    have hl : Real.log (2 * s - 1) ≤ Real.log (1 + 4 * a) :=
      Real.log_le_log (by linarith) (by linarith)
    have hml : (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * s - 1) ≤
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + 4 * a) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have h2 : pointedNashEntropy X.S.base.metric X.K (X.T - 1) X.T X.p -
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (2 * s - 1) ≤
        pointedNashEntropy X.S.base.metric X.K (X.T - s) X.T X.p := h.2.1
    linarith

end LimitRow

/-- **`LimitRowRegularScaleTransportStatement'`, proved.** With `G` the Gaussian coefficient and
`B = max 0 (log G + (n/2) log 4π + ρ⁻¹ + Y + (n/2) log(1 + 4a))`, the distance from an
`H_n`-centre is at most `√(18 a B)`, so `D = √(18 a B) + √(H_n · 2a)`. -/
theorem limitRowRegularScaleTransport' : LimitRowRegularScaleTransportStatement'.{u} E := by
  intro _ Y a ρ ha hρ
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn' : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
  set G : ℝ := gaussianKernelBound (Module.finrank ℝ E) (-(Module.finrank ℝ E : ℝ) / 2) 1
    with hG_def
  have hGpos : 0 < G := gaussianKernelBound_pos hn _ _
  set B : ℝ := max 0 (Real.log G + (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi) + ρ⁻¹ + Y +
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + 4 * a)) with hB_def
  have hB0 : 0 ≤ B := le_max_left _ _
  refine ⟨Real.sqrt (18 * a * B) + Real.sqrt (Hn (Module.finrank ℝ E) * (2 * a)), ?_⟩
  intro Z s hs hstart h w hfl
  have hs0 : 0 < s := by linarith [hs.1]
  have hss := Z.shiftStart_eq
  have hstart' : splittingStart Z.T Z.tolerance 1 ≤ Z.T + -s := by linarith
  obtain ⟨c, hc⟩ := Z.heatKernel.exists_isHnCenter Z.locallySmooth Z.slab_superRicci'
    hstart' (by linarith : Z.T + -s ≤ Z.T + 0) (by linarith : Z.T + 0 ≤ Z.T) Z.p
  have hc1 : IsHnCenter Z.S.base.metric Z.K Z.p Z.T (Z.T + -s) c := by
    rw [add_zero] at hc
    exact hc
  have hW := Z.dirac_wassersteinOnePrimal_slabConjugate_le ⟨-s, h⟩ w c hc1
  have hG := Z.kernel_le_gaussian_at_center' (s := -s) (t := 0) (by linarith) (by linarith)
    le_rfl Z.p c w.val hc
  rw [add_zero, zero_sub, neg_neg] at hG
  set d : ℝ := (riemannianEDistOf (Z.S.base.metric (Z.T + -s)) c
    (show Z.M from w.val)).toReal with hd_def
  set N : ℝ := pointedNashEntropy Z.S.base.metric Z.K (Z.T + -s) Z.T Z.p with hN_def
  set K₀ : ℝ := Z.K Z.p Z.T w.val (Z.T + -s) with hK₀_def
  have hK₀ : 0 < K₀ := Z.heatKernel.positive _ _ hstart' (by linarith) le_rfl Z.p w.val
  have hNl : -Y - (Module.finrank ℝ E : ℝ) / 2 * Real.log (1 + 4 * a) ≤ N := by
    have := Z.pointedNash_ge_of_scale hs0 hs.2 hstart
    rw [sub_eq_add_neg Z.T s] at this
    exact this
  have hf : kernelPotential Z.S.base.metric Z.K (Z.T + -s) Z.T Z.p w.val ≤ ρ⁻¹ := by
    have := hfl.2
    rw [sub_eq_add_neg Z.T s] at this
    exact this
  unfold kernelPotential at hf
  rw [show Z.T - (Z.T + -s) = s by ring, Real.log_mul (by positivity) hs0.ne'] at hf
  have hP0 : 0 < G * s ^ (-((Module.finrank ℝ E : ℝ) / 2)) * Real.exp (-N) := by positivity
  have hlog := Real.log_le_log hK₀ hG
  rw [Real.log_mul hP0.ne' (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul hGpos.ne' (by positivity), Real.log_rpow hs0, Real.log_exp,
    Real.log_exp] at hlog
  have hq : d ^ 2 / (9 * s) ≤ B := by
    refine le_trans ?_ (le_max_right _ _)
    linarith
  have hd2 : d ^ 2 ≤ 18 * a * B := by
    have h9 : d ^ 2 ≤ 9 * s * B := by
      rw [div_le_iff₀ (by positivity)] at hq
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hs.2 hB0]
  have hd : d ≤ Real.sqrt (18 * a * B) := by
    have := Real.abs_le_sqrt hd2
    rwa [abs_of_nonneg ENNReal.toReal_nonneg] at this
  have hsq : Real.sqrt (Hn (Module.finrank ℝ E) * -(-s)) ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (2 * a)) := by
    rw [neg_neg]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hs.2 (Hn_pos _).le)
  exact hW.trans (ENNReal.ofReal_le_ofReal (add_le_add hd hsq))

end RicciFlow.Bamler.Structure
