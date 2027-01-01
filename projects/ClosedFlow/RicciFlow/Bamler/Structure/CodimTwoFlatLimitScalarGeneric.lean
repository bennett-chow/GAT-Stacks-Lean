/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalar
import RicciFlow.Bamler.Structure.CodimTwoFrontierGeneric

/-! # The flat-limit scalar step of `Cl_eps_static`, generic model

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, lines 5910–5914, in the
proof of Claim `Cl_eps_static` (line 5900), in the model-generic frame of
`CanonicalSplittingRegularityGeneric.lean`. The proof is that of
`CodimTwoFlatLimitScalar.lean` with `finrank E = n` in place of
`finrank_euclideanSpace_fin`.

* `CodimTwoGoodRegionStatementGen E n`: the good-region child, generic form.
* `codimTwoGoodRegion_euclidean_iff`: at `ℝⁿ` it is `CodimTwoGoodRegionStatement n`.
* `CodimTwoBadRowGen.scalar_band_le_of_goodRegion`: one row.
* `codimTwoFlatLimitScalarGen_of_goodRegions`: the generic flat-limit scalar statement
  over the good-region child.
* `epsRegCodimTwoDomain_frontierGen'`: `Prop_eps_reg_codim_2` on closed unit sources
  with the good-region child in place of the flat-limit scalar child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

section Gen
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The child -/

variable (E) in
/-- **Child (good regions, lines 5910–5914)**, generic form of
`CodimTwoGoodRegionStatement`: for `finrank E = n`, along generic bad rows with
tolerances tending to zero, eventually there are measurable regions on which
`|R| ≤ ε` throughout the band `[T - 2θ, T - θ]`, with an integrable majorant of the
conjugate mass of their complements whose band integral is at most `ε`. -/
def CodimTwoGoodRegionStatementGen (n : ℕ) : Prop :=
  Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ θ ∈ Ioc (0 : ℝ) (1 / 4), ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∃ (U : ℝ → Set (X i).M) (b : ℝ → ℝ),
        (∀ t, MeasurableSet (U t)) ∧
        (∀ t ∈ Icc ((X i).T - 2 * θ) ((X i).T - θ), ∀ x ∈ U t,
          |metricScalarAt ((X i).S.base.metric t) x| ≤ ε) ∧
        (∀ t ∈ Icc ((X i).T - 2 * θ) ((X i).T - θ),
          (conjugateKernelMeasure (X i).S.base.metric (X i).K (X i).T (X i).p t).real
            (U t)ᶜ ≤ b t) ∧
        IntegrableOn b (Icc ((X i).T - 2 * θ) ((X i).T - θ)) ∧
        (∫ t in ((X i).T - 2 * θ)..((X i).T - θ), b t) ≤ ε

/-! ## One row -/

/-- Young's inequality in the form used below. -/
private theorem sqrt_mul_sqrt_le_young_gen {A m b lam : ℝ} (hA : 0 ≤ A) (hm : 0 ≤ m)
    (hmb : m ≤ b) (hlam : 0 < lam) :
    Real.sqrt A * Real.sqrt m ≤ (lam * A + b / lam) / 2 := by
  set x := Real.sqrt A
  set y := Real.sqrt m
  have hx : x ^ 2 = A := Real.sq_sqrt hA
  have hy : y ^ 2 = m := Real.sq_sqrt hm
  have hid : lam * x ^ 2 + y ^ 2 / lam - 2 * (x * y) = (lam * x - y) ^ 2 / lam := by
    field_simp
    ring
  have hnn : 0 ≤ (lam * x - y) ^ 2 / lam := div_nonneg (sq_nonneg _) hlam.le
  have hbl : m / lam ≤ b / lam := div_le_div_of_nonneg_right hmb hlam.le
  rw [hx, hy] at hid
  linarith

/-- **One row.** Good regions with `|R| ≤ ε` and complementary mass majorant `b`,
together with an integrable Ricci energy bounded by `C`, bound the band integral
of the scalar mean by `θ ε + λ n C / 2 + (∫ b) / (2 λ)` for each `λ > 0`. -/
theorem CodimTwoBadRowGen.scalar_band_le_of_goodRegion {n : ℕ} {Y : ℝ}
    (hdim : Module.finrank ℝ E = n) (Z : CodimTwoBadRowGen.{u} E n Y) {θ ε lam C : ℝ}
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 4)) (hε : 0 ≤ ε) (hlam : 0 < lam)
    (U : ℝ → Set Z.M) (b : ℝ → ℝ) (hU : ∀ t, MeasurableSet (U t))
    (hgood : ∀ t ∈ Icc (Z.T - 2 * θ) (Z.T - θ), ∀ x ∈ U t,
      |metricScalarAt (Z.S.base.metric t) x| ≤ ε)
    (hb : ∀ t ∈ Icc (Z.T - 2 * θ) (Z.T - θ),
      (conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t).real (U t)ᶜ ≤ b t)
    (hbi : IntegrableOn b (Icc (Z.T - 2 * θ) (Z.T - θ)))
    (hAi : IntegrableOn (fun t => ∫ x,
        normSq0S (Z.S.base.metric t) x 2 (metricRicciAt (Z.S.base.metric t) x)
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t)
        (Icc (Z.T - 2 * θ) (Z.T - θ)))
    (hAC : (∫ t in (Z.T - 2 * θ)..(Z.T - θ), ∫ x,
        normSq0S (Z.S.base.metric t) x 2 (metricRicciAt (Z.S.base.metric t) x)
          ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t) ≤ C) :
    (∫ t in (Z.T - 2 * θ)..(Z.T - θ), ∫ x, metricScalarAt (Z.S.base.metric t) x
        ∂conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t) ≤
      θ * ε + lam * n / 2 * C + 1 / (2 * lam) * (∫ t in (Z.T - 2 * θ)..(Z.T - θ), b t) := by
  set ν := fun t => conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p t with hνdef
  set A := fun t => ∫ x, normSq0S (Z.S.base.metric t) x 2
    (metricRicciAt (Z.S.base.metric t) x) ∂ν t with hAdef
  set F := fun t => ∫ x, metricScalarAt (Z.S.base.metric t) x ∂ν t with hFdef
  have hle : Z.T - 2 * θ ≤ Z.T - θ := by linarith [hθ.1]
  have hstart := Z.start_le_sub_one
  have hband (t : ℝ) (ht : t ∈ Icc (Z.T - 2 * θ) (Z.T - θ)) :
      splittingStart Z.T Z.tolerance 1 ≤ t ∧ t ≤ Z.T :=
    ⟨by linarith [ht.1, hθ.2], by linarith [ht.2, hθ.1]⟩
  have hpoint (t : ℝ) (ht : t ∈ Icc (Z.T - 2 * θ) (Z.T - θ)) :
      F t ≤ ε + lam * n / 2 * A t + 1 / (2 * lam) * b t := by
    let : IsProbabilityMeasure (ν t) :=
      Z.heatKernel.isProbabilityMeasure_conjugate (hband t ht).1 (hband t ht).2 le_rfl Z.p
    have htD : t ∈ Z.D.carrier := Z.window (hband t ht)
    have hRc : ContinuousOn (fun z : ℝ × Z.M => metricScalarAt (Z.S.base.metric z.1) z.2)
        (Z.D.carrier ×ˢ univ) := Z.isSolutionOn.scalarCont
    have hRs : Continuous (fun x => metricScalarAt (Z.S.base.metric t) x) :=
      hRc.comp_continuous (f := fun x : Z.M => (t, x)) (Continuous.prodMk_right t)
        (fun x => ⟨htD, mem_univ x⟩)
    have hAs : Continuous (fun x => normSq0S (Z.S.base.metric t) x 2
        (metricRicciAt (Z.S.base.metric t) x)) := by
      simpa only [metricRicci_apply] using
        (Tensor.RSTensor.normSq0S_smooth (Z.S.base.metric t)
          (metricRicci (Z.S.base.metric t))).continuous
    have hmem : MemLp (fun x => metricScalarAt (Z.S.base.metric t) x) 2 (ν t) :=
      hRs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiR := (hRs.pow 2).integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have hiA := hAs.integrable_of_hasCompactSupport (μ := ν t)
      (HasCompactSupport.of_compactSpace _)
    have henergy : (∫ x, (metricScalarAt (Z.S.base.metric t) x) ^ 2 ∂ν t) ≤ n * A t := by
      rw [hAdef, ← integral_const_mul]
      apply integral_mono hiR (hiA.const_mul _)
      intro x
      change (metricScalarAt (Z.S.base.metric t) x) ^ 2 ≤
        (n : ℝ) * normSq0S (Z.S.base.metric t) x 2 (metricRicciAt (Z.S.base.metric t) x)
      simpa only [hdim] using
        scalar_sq_le_dim_mul_normSq_ricci (Z.S.base.metric t) x
    have hkey := RicciFlow.VolumeDichotomy.integral_abs_le_of_good_set_and_L2 (ν t) hmem
      (hU t) hε (hgood t ht) henergy
    have hF : F t ≤ ∫ x, |metricScalarAt (Z.S.base.metric t) x| ∂ν t :=
      integral_mono (hmem.integrable (by norm_num)) (hmem.integrable (by norm_num)).abs
        (fun x => le_abs_self _)
    have hA0 : 0 ≤ A t := integral_nonneg (fun x => normSq0S_nonneg _ _ _ _)
    have hy := sqrt_mul_sqrt_le_young_gen (mul_nonneg (Nat.cast_nonneg n) hA0)
      measureReal_nonneg (hb t ht) hlam
    have hsplit : (lam * (n * A t) + b t / lam) / 2 =
        lam * n / 2 * A t + 1 / (2 * lam) * b t := by
      field_simp
    linarith
  have hAI : IntervalIntegrable A volume (Z.T - 2 * θ) (Z.T - θ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hAi
  have hbI : IntervalIntegrable b volume (Z.T - 2 * θ) (Z.T - θ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr hbi
  have hGI : IntervalIntegrable (fun t => ε + lam * n / 2 * A t + 1 / (2 * lam) * b t)
      volume (Z.T - 2 * θ) (Z.T - θ) :=
    (intervalIntegrable_const.add (hAI.const_mul _)).add (hbI.const_mul _)
  have hGint : (∫ t in (Z.T - 2 * θ)..(Z.T - θ),
      ε + lam * n / 2 * A t + 1 / (2 * lam) * b t) =
      θ * ε + lam * n / 2 * (∫ t in (Z.T - 2 * θ)..(Z.T - θ), A t) +
        1 / (2 * lam) * (∫ t in (Z.T - 2 * θ)..(Z.T - θ), b t) := by
    rw [intervalIntegral.integral_add (intervalIntegrable_const.add (hAI.const_mul _))
      (hbI.const_mul _), intervalIntegral.integral_add intervalIntegrable_const
      (hAI.const_mul _), intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    ring
  have hcoef : 0 ≤ lam * n / 2 := by positivity
  have hAC' : lam * n / 2 * (∫ t in (Z.T - 2 * θ)..(Z.T - θ), A t) ≤ lam * n / 2 * C :=
    mul_le_mul_of_nonneg_left hAC hcoef
  by_cases hFi : IntervalIntegrable F volume (Z.T - 2 * θ) (Z.T - θ)
  · have hmono := intervalIntegral.integral_mono_on hle hFi hGI hpoint
    change (∫ t in (Z.T - 2 * θ)..(Z.T - θ), F t) ≤ _
    linarith
  · change (∫ t in (Z.T - 2 * θ)..(Z.T - θ), F t) ≤ _
    rw [intervalIntegral.integral_undef hFi]
    have hb0 : 0 ≤ ∫ t in (Z.T - 2 * θ)..(Z.T - θ), b t :=
      intervalIntegral.integral_nonneg hle (fun t ht => measureReal_nonneg.trans (hb t ht))
    have hA0 : 0 ≤ ∫ t in (Z.T - 2 * θ)..(Z.T - θ), A t :=
      intervalIntegral.integral_nonneg hle
        (fun t _ => integral_nonneg (fun x => normSq0S_nonneg _ _ _ _))
    have h1 : 0 ≤ θ * ε := mul_nonneg hθ.1.le hε
    have h2 : 0 ≤ 1 / (2 * lam) * (∫ t in (Z.T - 2 * θ)..(Z.T - θ), b t) := by positivity
    have h3 : 0 ≤ lam * n / 2 * (∫ t in (Z.T - 2 * θ)..(Z.T - θ), A t) := by positivity
    linarith

/-! ## Assembly -/

/-- **The flat-limit scalar step over the good-region child**, generic model. -/
theorem codimTwoFlatLimitScalarGen_of_goodRegions {n : ℕ}
    (h : CodimTwoGoodRegionStatementGen.{u} E n) :
    CodimTwoFlatLimitScalarStatementGen.{u} E n := by
  intro hdim Y X hlim θ hθ C hC η hη
  have hle : (X 0).T - 2 * θ ≤ (X 0).T - θ := by linarith [hθ.1]
  have hC0 : 0 ≤ C :=
    (intervalIntegral.integral_nonneg hle
      (fun t _ => integral_nonneg (fun x => normSq0S_nonneg _ _ _ _))).trans (hC 0).2
  have hnC : 0 ≤ (n : ℝ) * C := mul_nonneg (Nat.cast_nonneg n) hC0
  set lam : ℝ := η / (3 * ((n : ℝ) * C + 1)) with hlamdef
  have hlam : 0 < lam := by positivity
  set ε : ℝ := min (η / 3) (2 * lam * η / 3) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  filter_upwards [h hdim Y X hlim θ hθ ε hε] with i hi
  obtain ⟨U, b, hU, hgood, hb, hbi, hbint⟩ := hi
  have hrow := (X i).scalar_band_le_of_goodRegion hdim hθ hε.le hlam U b hU hgood hb hbi
    (hC i).1 (hC i).2
  have h1 : θ * ε ≤ η / 12 := by
    have : ε ≤ η / 3 := min_le_left _ _
    nlinarith [hθ.1, hθ.2]
  have h2 : lam * n / 2 * C ≤ η / 6 := by
    have hden : 0 < 3 * ((n : ℝ) * C + 1) := by positivity
    have : lam * ((n : ℝ) * C) ≤ η / 3 := by
      rw [hlamdef, div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith
    nlinarith
  have h3 : 1 / (2 * lam) * (∫ t in ((X i).T - 2 * θ)..((X i).T - θ), b t) ≤ η / 3 := by
    have hε2 : ε ≤ 2 * lam * η / 3 := min_le_right _ _
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

end Gen

/-! ## Bridge at `ℝⁿ` -/

/-- At `E = ℝⁿ` the generic good-region child is `CodimTwoGoodRegionStatement n`. -/
theorem codimTwoGoodRegion_euclidean_iff (n : ℕ) :
    CodimTwoGoodRegionStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n ↔
      CodimTwoGoodRegionStatement.{u} n := by
  constructor
  · intro h Y X hlim
    exact h finrank_euclideanSpace_fin Y (fun i => (X i).toGen) hlim
  · intro h _ Y X hlim
    exact h Y (fun i => (X i).toCanonical) hlim

/-! ## Frontier -/

/-- **`Prop_eps_reg_codim_2` on closed unit sources, current frontier, generic model**,
with the good-region child in place of the flat-limit scalar child. -/
theorem epsRegCodimTwoDomain_frontierGen' {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (hGood : CodimTwoGoodRegionStatementGen.{u} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E 4) :
    EpsRegCodimTwoDomainStatement.{u} E :=
  epsRegCodimTwoDomain_frontierGen hdim (codimTwoFlatLimitScalarGen_of_goodRegions hGood)
    hConeLimG hDegG

end RicciFlow.Bamler.Structure
