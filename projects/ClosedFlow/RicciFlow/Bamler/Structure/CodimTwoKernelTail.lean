/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoGoodRegionChildren
import RicciFlow.Bamler.Volume.UpperVolume
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Bamler.Variance.Centers
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # The kernel tail of codimension-two bad rows

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_eps_reg_codim_2`
(lines 5887–5914): the good regions contain only points where the conjugate heat kernel
based at the pole is bounded below. The needed tail bound uses two estimates of
Bamler I (arXiv:2008.07093v3):

* `Prop_nu_ball_bound`: for an `H_n`-centre `z` at time `t`,
  `ν_t(B_t(z, √(A H_n (T - t)))) ≥ 1 - A⁻¹`;
* Theorem 8.1 (upper volume bound) with `R ≥ -n/(2(t - a))` and `𝒩 ≤ 0`.

For `t ∈ [T - 2θ, T - θ]` and a ball `B` of fixed radius around the centre,
`ν_t{K < δ} ≤ ν_t(Bᶜ) + δ · vol_t(B) ≤ A⁻¹ + δ V(A)`, with `V(A)` depending only on the
dimension and `A`. The bound holds for every row; no limit is needed.

* `kernelTailVolume n A`: the volume constant;
* `CodimTwoBadRowGen.kernelTail_le`: the bound on one row;
* `codimTwoKernelTailGen`: the child `CodimTwoKernelTailGen E n`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open RicciFlow.Bamler.Volume
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The radius multiple of the fixed ball of radius `kernelTailRadius n A / 2`. -/
def kernelTailRadius (n : ℕ) (A : ℝ) : ℝ := max 1 (2 * Real.sqrt (A * (Hn n * (1 / 2))))

/-- The volume bound of the fixed ball, depending only on `n` and `A`. -/
def kernelTailVolume (n : ℕ) (A : ℝ) : ℝ :=
  upperVolumeConstant n (-(2 * (n : ℝ)) * (1 / 2) ^ 2) *
    Real.exp (upperVolumeRadiusExponent n * kernelTailRadius n A ^ 2) * (1 / 2) ^ n

theorem kernelTailVolume_nonneg (n : ℕ) (A : ℝ) : 0 ≤ kernelTailVolume n A := by
  unfold kernelTailVolume upperVolumeConstant
  positivity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-- **One row.** At a time `t ∈ [T - 1/2, T)`, the conjugate mass of `{K < δ}` is at most
`A⁻¹ + δ · kernelTailVolume n A`. -/
theorem CodimTwoBadRowGen.kernelTail_le [NeZero (Module.finrank ℝ E)] {n : ℕ} {Y : ℝ}
    (Z : CodimTwoBadRowGen.{u} E n Y) {t A δ : ℝ} (ht1 : Z.T - 1 / 2 ≤ t) (ht2 : t < Z.T)
    (hA : 0 < A) (hδ : 0 ≤ δ) :
    (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t).real
        {x | Z.K Z.p Z.T x t < δ} ≤
      A⁻¹ + δ * kernelTailVolume (Module.finrank ℝ E) A := by
  let : Nonempty Z.M := ⟨Z.p⟩
  set N := Module.finrank ℝ E with hNdef
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne _)
  set g := Z.S.base.metric with hg_def
  set a := splittingStart Z.T Z.tolerance 1 with ha_def
  have ha : a ≤ Z.T - 1 := Z.start_le_sub_one
  have hat : a ≤ t := by linarith
  have hS := Z.isSolutionOn
  have hK := Z.heatKernel
  have hg := Z.locallySmooth
  have hflow := Z.regularSlab
  have hcarrier := Z.window
  set ν := conjugateKernelMeasure g Z.K Z.T Z.p t with hν
  have hνprob : IsProbabilityMeasure ν := hK.isProbabilityMeasure_conjugate hat ht2.le le_rfl Z.p
  have hSR : ∀ q ∈ Ioo a Z.T, ∀ (x : Z.M) (ξ : TangentSpace 𝓘(ℝ, E) x),
      -2 * ricciTensor (g q) x ξ ξ ≤ deriv (fun w => (g w).inner x ξ ξ) q := by
    intro q hq x ξ
    have hh := metricDerivAt Z.S hS ⟨q, hflow hq⟩ x ξ ξ
    change HasDerivAt _ (-2 * metricRicciAt (Z.S.base.metric q) x (vec2 ξ ξ)) q at hh
    simpa only [metricRicciAt_apply_eq_ricciTensor, SolutionOn.family_metric] using hh.deriv.ge
  obtain ⟨z, hz⟩ := hK.exists_isHnCenter hg hSR hat ht2.le le_rfl Z.p
  have hball := hz.one_sub_inv_le_ball hK hat ht2 le_rfl hA
  set B := kernelTailRadius N A with hB
  have hB1 : 1 ≤ B := le_max_left _ _
  set ρ := Real.sqrt (A * (Hn N * (Z.T - t))) with hρ
  have hρB : ρ ≤ B * (1 / 2) := by
    have h1 : ρ ≤ Real.sqrt (A * (Hn N * (1 / 2))) := by
      apply Real.sqrt_le_sqrt
      have := Hn_pos N
      gcongr
      linarith
    have h2 : 2 * Real.sqrt (A * (Hn N * (1 / 2))) ≤ B := le_max_right _ _
    linarith
  set U := riemannianBallOf (g t) z (B * (1 / 2)) with hU
  have hUo : IsOpen U := by
    let : PseudoMetricSpace Z.M := (g t).toPseudoMetricSpace
    have hUe : U = Metric.eball z (ENNReal.ofReal (B * (1 / 2))) := by
      ext y
      change edist z y < _ ↔ edist y z < _
      rw [edist_comm]
    rw [hUe]
    exact Metric.isOpen_eball
  have hUm : MeasurableSet U := hUo.measurableSet
  have hsub : riemannianBallOf (g t) z ρ ⊆ U := fun y hy =>
    lt_of_lt_of_le hy (ENNReal.ofReal_le_ofReal hρB)
  -- the mass outside the ball
  have hout : ν.real Uᶜ ≤ A⁻¹ := by
    rw [measureReal_compl hUm, probReal_univ]
    have := measureReal_mono (μ := ν) hsub
    linarith
  -- the kernel slice is continuous, so the tail set is measurable
  have hc : Continuous (fun y => Z.K Z.p Z.T y t) :=
    (hK.smooth.contMDiff_spatial hat ht2 le_rfl).continuous.comp
      (continuous_const.prodMk continuous_id)
  set Sδ := {x | Z.K Z.p Z.T x t < δ} with hSδ
  have hSm : MeasurableSet Sδ := (isOpen_lt hc continuous_const).measurableSet
  have : IsFiniteMeasure (sliceVolume g t) :=
    DifferentialGeometry.Integral.Measure.riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace
      (g t)
  -- the mass inside the ball
  have hin : ν.real (Sδ ∩ U) ≤ δ * (sliceVolume g t).real U := by
    have hle : ν (Sδ ∩ U) ≤ ENNReal.ofReal δ * sliceVolume g t U := by
      rw [hν, conjugateKernelMeasure_of_lt g Z.K ht2, withDensity_apply _ (hSm.inter hUm)]
      calc ∫⁻ y in Sδ ∩ U, ENNReal.ofReal (Z.K Z.p Z.T y t) ∂sliceVolume g t
          ≤ ∫⁻ _ in Sδ ∩ U, ENNReal.ofReal δ ∂sliceVolume g t := by
            refine setLIntegral_mono measurable_const fun y hy => ?_
            exact ENNReal.ofReal_le_ofReal hy.1.le
        _ = ENNReal.ofReal δ * sliceVolume g t (Sδ ∩ U) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal δ * sliceVolume g t U := by
            gcongr
            exact inter_subset_right
    have hfin : ENNReal.ofReal δ * sliceVolume g t U ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    have := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ] at this
    exact this
  -- the volume of the ball
  have hR : ∀ y, -(2 * (N : ℝ)) ≤ metricScalarAt (Z.S.family.metric (t - (1 / 2) ^ 2)) y := by
    intro y
    have hαt : a < t - (1 / 2) ^ 2 := by linarith
    have hh := scalar_lower_bound_from_finite_past Z.S hS hαt
      (fun _ hq => Z.slab ⟨hq.1, hq.2.trans (by linarith)⟩)
      (fun _ hq => hflow ⟨hq.1, hq.2.trans (by linarith)⟩) y
    have hd : 1 / 2 ≤ 2 * (t - (1 / 2) ^ 2 - a) := by linarith
    have hq : (N : ℝ) / (2 * (t - (1 / 2) ^ 2 - a)) ≤ 2 * N := by
      rw [div_le_iff₀ (by linarith)]
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    rw [neg_div] at hh
    exact le_trans (by linarith) hh
  have hvol := volume_ball_le_entropy_of_initial_scalar_lower Z.S hS hK hg hflow hcarrier
    (r := 1 / 2) (by norm_num) (by linarith) ht2.le hN z hB1 _ hR
  have hent : pointedNashEntropy Z.S.family.metric Z.K (t - (1 / 2) ^ 2) t z ≤ 0 :=
    pointedNashEntropy_nonpos Z.S hS hK hg ht2.le
      (fun _ hq => hflow ⟨hq.1, hq.2.trans ht2⟩)
      (fun _ hq => hcarrier ⟨hq.1, hq.2.trans ht2.le⟩) ⟨by norm_num, by linarith⟩ z
  have hvol' : (sliceVolume g t).real U ≤ kernelTailVolume N A := by
    refine hvol.trans ?_
    unfold kernelTailVolume
    have hC : 0 ≤ upperVolumeConstant N (-(2 * (N : ℝ)) * (1 / 2) ^ 2) := by
      unfold upperVolumeConstant
      positivity
    have he : Real.exp (pointedNashEntropy Z.S.family.metric Z.K (t - (1 / 2) ^ 2) t z) ≤ 1 :=
      Real.exp_le_one_iff.mpr hent
    have h3 := mul_le_mul_of_nonneg_left he hC
    rw [mul_one] at h3
    gcongr
  -- assembly
  have hsplit : Sδ ⊆ (Sδ ∩ U) ∪ Uᶜ := fun y hy => by
    by_cases h : y ∈ U
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr h
  calc ν.real Sδ ≤ ν.real ((Sδ ∩ U) ∪ Uᶜ) := measureReal_mono hsplit
    _ ≤ ν.real (Sδ ∩ U) + ν.real Uᶜ := measureReal_union_le _ _
    _ ≤ δ * kernelTailVolume N A + A⁻¹ := by
        have := mul_le_mul_of_nonneg_left hvol' hδ
        linarith
    _ = A⁻¹ + δ * kernelTailVolume N A := add_comm _ _

variable (E) in
/-- **The kernel tail child.** -/
theorem codimTwoKernelTailGen (n : ℕ) : CodimTwoKernelTailGen.{u} E n := by
  intro hdim Y X _hlim θ hθ η hη
  have : NeZero (Module.finrank ℝ E) :=
    ⟨fun h0 => (X 0).not_finrank_le_one hdim (by omega)⟩
  set V := kernelTailVolume (Module.finrank ℝ E) (2 / η) with hV
  have hV0 : 0 ≤ V := kernelTailVolume_nonneg _ _
  refine ⟨η / (2 * (V + 1)), by positivity, Eventually.of_forall fun i t ht => ?_⟩
  have h := (X i).kernelTail_le (t := t) (A := 2 / η) (δ := η / (2 * (V + 1)))
    (by linarith [ht.1, hθ.2]) (by linarith [ht.2, hθ.1]) (by positivity) (by positivity)
  rw [← hV] at h
  refine h.trans ?_
  have h1 : η / (2 * (V + 1)) * V ≤ η / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [inv_div]
  linarith

end RicciFlow.Bamler.Structure
