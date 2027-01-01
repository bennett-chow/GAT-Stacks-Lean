/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FloorSelectionGenGramOscCoord
import RicciFlow.Bamler.Structure.SliceChartInteriorDerivative
import RicciFlow.Bamler.Structure.SliceChartAssembly
import RicciFlow.Bamler.MetricFlow.HeatHessianEvolutionAssembly

/-! # Interior derivative bounds on the large ball, general dimension

Bamler III, arXiv:2009.03243v2, `Lem_almost_eucl_slice_loc` (b). The general-dimension ports
of `sliceChart_hypB`, `sliceChart_funDerivNorm_le` and
`sliceChartInteriorDerivativeWindow_of_children`, on the ball `B_t(x, 37h/40)`.

Every point `z` with `d_t(x, z) < 37h/40` is the center of the backward cylinder
`P(z; h/40, -(h/40)²)`, on which `HypB` holds with `A = C₀ h`: the cylinder lies in
`B_t(x, 19h/20)`, where `|ŷ| ≤ C₀ h` (`gramOscCoordBoundGen`), and `|Rm| ≤ (39h/40)⁻²
≤ (h/40)⁻²` by the curvature radius. Lemma 9.15(b) at orders one, two and three
(`stdParabolicInteriorModelAt_one`, `stdParabolicInteriorModelAt_two`,
`stdParabolicInteriorModelAt_three`, all generic in the dimension) gives
`|∇ŷ| ≤ C`, `|∇²ŷ| ≤ C/h`, `|∇³ŷ| ≤ C/h²` at `(t', z)`, `t' ∈ [t - h²/6400, t]`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open Bamler.StdParabolic
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

/-- The transformed coordinates solve the heat equation on the original band. -/
theorem gramOsc_transformed_smooth_heat_gen {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : ClosedUnitRicciSource.{u} E) {δ : ℝ} {k : ℕ} {y : Fin k → ℝ → X.data.M → ℝ}
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (q : X.data.M) (t : ℝ) (B : Matrix (Fin k) (Fin k) ℝ) :
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (splittingLinearAction B (poleShiftedCoordinates y t q) i))
      (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) ×ˢ univ)) ∧
    (∀ i σ, σ ∈ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) → ∀ x,
      HasDerivWithinAt (fun σ' => splittingLinearAction B (poleShiftedCoordinates y t q) i σ' x)
        (sliceLaplacian X.data.S.base.metric σ
          (splittingLinearAction B (poleShiftedCoordinates y t q) i σ) x)
        (Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1)) σ) := by
  set g := X.data.S.base.metric with hg
  set a := splittingStart 0 δ 1 with ha
  set b := splittingEnd 0 δ 1 with hb
  have hshift_smooth : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (poleShiftedCoordinates y t q j)) (Icc a b ×ˢ univ) := by
    intro j
    change ContMDiffOn _ _ ∞ (fun p : ℝ × X.data.M => Function.uncurry (y j) p - y j t q) _
    exact (hy.smooth j).sub contMDiffOn_const
  have hshift_heat : ∀ j σ, σ ∈ Icc a b → ∀ x,
      HasDerivWithinAt (fun σ' => poleShiftedCoordinates y t q j σ' x)
        (sliceLaplacian g σ (poleShiftedCoordinates y t q j σ) x) (Icc a b) σ := by
    intro j σ hσ x
    have hsm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (y j σ) :=
      splitting_component_contMDiff (hy.smooth j) hσ
    have hl : sliceLaplacian g σ (poleShiftedCoordinates y t q j σ) x =
        sliceLaplacian g σ (y j σ) x :=
      DifferentialGeometry.Geometry.Operator.laplacian_sub_const (LeviCivita (g σ)) (g σ)
        (y j t q) (fun w => hsm.mdifferentiableAt (by simp)) x
    rw [hl]
    exact (hy.heat j σ hσ x).sub_const (y j t q)
  exact splittingLinearAction_smooth_heatWithin g (Icc a b) k
    (poleShiftedCoordinates y t q) B hshift_smooth hshift_heat

/-- The interior-estimate hypotheses for one transformed coordinate on the cylinder
`P(z; c s, -(c s)²)`, `c ≤ 1/40`, about any point of `B_t(x, 37s/40)`. -/
theorem gramOsc_hypB_gen {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (X : ClosedUnitRicciSource.{u} E) {δ : ℝ} {k : ℕ} {y : Fin k → ℝ → X.data.M → ℝ}
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {q : X.data.M} {t η s : ℝ} (B : Matrix (Fin k) (Fin k) ℝ)
    (ht : t ≤ 0) (hη : η ∈ Ioc (0 : ℝ) 1) (hs : 0 < s)
    (hkst : X.kernelStart ≤ splittingStart t η s)
    (hst0 : splittingStart 0 δ 1 ≤ splittingStart t η s)
    (hend : t + s ^ 2 ≤ splittingEnd 0 δ 1)
    (hrad : IsCurvatureRadius X.data.S q t (39 * s / 40))
    {C₀ c : ℝ}
    (hcoord : ∀ i (t' : ℝ) (x : X.data.M), t' ∈ Icc (t - s ^ 2 / 16) (t + s ^ 2 / 16) →
      riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (19 * s / 20) →
      |splittingLinearAction B (poleShiftedCoordinates y t q) i t' x| ≤ C₀ * s)
    (hc : 0 < c) (hc40 : c ≤ 1 / 40) (i : Fin k) {z : X.data.M}
    (hz : riemannianEDistOf (X.data.S.base.metric t) q z < ENNReal.ofReal (37 * s / 40)) :
    ∃ Du : RealTimeInterval,
      HypB X.data.S Du (splittingLinearAction B (poleShiftedCoordinates y t q) i) z t (c * s)
        ((c * s) ^ 2) (C₀ * s) 0 ∧
      Ioc (t - (c * s) ^ 2) t ⊆ X.domain.regular ∧ Ioc (t - (c * s) ^ 2) t ⊆ Du.regular := by
  set g := X.data.S.base.metric with hg
  set r := c * s with hr
  have hr0 : 0 < r := mul_pos hc hs
  have hs2 : 0 < s ^ 2 := by positivity
  have hcs : c * s ≤ s / 40 := by nlinarith only [mul_le_mul_of_nonneg_right hc40 hs.le]
  have hc2 : c ^ 2 ≤ 1 / 1600 := by nlinarith only [hc, hc40]
  have hrs : r ^ 2 ≤ s ^ 2 / 1600 := by
    rw [hr, mul_pow]
    nlinarith only [mul_le_mul_of_nonneg_right hc2 hs2.le]
  have hηinv : 1 ≤ η⁻¹ := (one_le_inv₀ hη.1).mpr hη.2
  have hηs : s ^ 2 ≤ η⁻¹ * s ^ 2 := le_mul_of_one_le_left hs2.le hηinv
  have hkst' : X.kernelStart ≤ t - η⁻¹ * s ^ 2 := hkst
  have hst0' : splittingStart 0 δ 1 ≤ t - η⁻¹ * s ^ 2 := hst0
  have hlow : X.kernelStart ≤ t - r ^ 2 := by linarith only [hkst', hηs, hrs, hs2]
  have hcarrier : Icc X.kernelStart 0 ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hr2 : 0 < r ^ 2 := by positivity
  have hdist : ∀ w, riemannianEDistOf (g t) z w < ENNReal.ofReal r →
      riemannianEDistOf (g t) q w < ENNReal.ofReal (19 * s / 20) := by
    intro w hw
    calc riemannianEDistOf (g t) q w
        ≤ riemannianEDistOf (g t) q z + riemannianEDistOf (g t) z w :=
          riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal (37 * s / 40) + ENNReal.ofReal r := ENNReal.add_lt_add hz hw
      _ = ENNReal.ofReal (37 * s / 40 + r) :=
          (ENNReal.ofReal_add (by positivity) hr0.le).symm
      _ ≤ ENNReal.ofReal (19 * s / 20) := ENNReal.ofReal_le_ofReal (by linarith only [hcs])
  have hwin : uIcc t (t + -r ^ 2) = Icc (t - r ^ 2) t := by
    rw [uIcc_of_ge (by linarith only [hr2])]
    ring_nf
  set a := splittingStart 0 δ 1 with ha
  set b := splittingEnd 0 δ 1 with hb
  obtain ⟨hus, huh⟩ := gramOsc_transformed_smooth_heat_gen X hy q t B
  have hab1 : a ≤ t - r ^ 2 := by linarith only [hst0', hηs, hrs, hs2]
  have hab2 : t + r ^ 2 < b := by linarith only [hend, hrs, hs2]
  have hsubIcc : Icc (t - r ^ 2) (t + r ^ 2) ⊆ Icc a b := Icc_subset_Icc hab1 hab2.le
  have hDu : t - r ^ 2 ≤ t + r ^ 2 := by linarith only [hr2]
  refine ⟨RealTimeInterval.closed (t - r ^ 2) (t + r ^ 2) hDu, ?_, ?_, ?_⟩
  · exact
      { r_pos := hr0
        tau_pos := hr2
        tau_le := le_rfl
        isCompact_closure := isClosed_closure.isCompact
        volume_ge := by simp
        carrier := fun σ hσ => hcarrier ⟨hlow.trans hσ.1, hσ.2.trans ht⟩
        regular := fun σ hσ => hJ ⟨hlow.trans hσ.1.le, hσ.2.le.trans ht⟩
        curvature := by
          rintro ⟨σ, w⟩ ⟨hσ, hw⟩
          rw [hwin] at hσ
          have hqw : riemannianEDistOf (g t) q w < ENNReal.ofReal (39 * s / 40) :=
            (hdist w hw).trans_le (ENNReal.ofReal_le_ofReal (by linarith only [hs]))
          have hσt : |σ - t| ≤ (39 * s / 40) ^ 2 := by
            rw [abs_le]
            constructor <;> nlinarith only [hσ.1, hσ.2, hrs, hs2]
          have hbd := hrad.2 σ (hcarrier ⟨hlow.trans hσ.1, hσ.2.trans ht⟩) hσt w hqw
          change Real.sqrt (normSq0S (g σ) w 4 (X.data.S.base.rm04 σ w)) ≤ (r ^ 2)⁻¹
          refine hbd.trans ?_
          rw [inv_pow]
          exact inv_anti₀ hr2 (by nlinarith only [hrs, hs2])
        heat := by
          refine ⟨?_, ?_, ?_, ?_⟩
          · exact (hus i).mono (prod_mono (Ioo_subset_Icc_self.trans hsubIcc) subset_rfl)
          · exact (hus i).continuousOn.mono (prod_mono hsubIcc subset_rfl)
          · intro σ hσ
            exact splitting_component_contMDiff (hus i) (hsubIcc hσ)
          · intro σ hσ x
            have hσ' : σ ∈ Ioo a b := ⟨hab1.trans_lt hσ.1, hσ.2.trans hab2⟩
            have hd := (huh i σ (Ioo_subset_Icc_self hσ') x).hasDerivAt
              (Icc_mem_nhds hσ'.1 hσ'.2)
            simp only [zero_mul, add_zero]
            exact hd
        heat_carrier := fun σ hσ => ⟨hσ.1, hσ.2.trans (by linarith only [hr2])⟩
        heat_regular := fun σ hσ => ⟨hσ.1, hσ.2.trans (by linarith only [hr2])⟩
        bound := by
          rintro ⟨σ, w⟩ ⟨hσ, hw⟩
          rw [hwin] at hσ
          exact hcoord i σ w ⟨by linarith only [hσ.1, hrs, hs2],
            by linarith only [hσ.2, hs2]⟩ (hdist w hw) }
  · exact fun σ hσ => hJ ⟨hlow.trans hσ.1.le, hσ.2.trans ht⟩
  · exact fun σ hσ => ⟨hσ.1, hσ.2.trans_lt (by linarith only [hr2])⟩

/-- **Order-`m` interior bound for one transformed coordinate**, on `B_t(x, 37s/40)`. -/
theorem gramOsc_funDerivNorm_le_gen {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : ClosedUnitRicciSource.{u} E) {δ : ℝ} {k : ℕ} {y : Fin k → ℝ → X.data.M → ℝ}
    (hJ : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {q : X.data.M} {t η s : ℝ} (B : Matrix (Fin k) (Fin k) ℝ)
    (ht : t ≤ 0) (hη : η ∈ Ioc (0 : ℝ) 1) (hs : 0 < s)
    (hkst : X.kernelStart ≤ splittingStart t η s)
    (hst0 : splittingStart 0 δ 1 ≤ splittingStart t η s)
    (hend : t + s ^ 2 ≤ splittingEnd 0 δ 1)
    (hrad : IsCurvatureRadius X.data.S q t (39 * s / 40))
    {C₀ c : ℝ}
    (hcoord : ∀ i (t' : ℝ) (x : X.data.M), t' ∈ Icc (t - s ^ 2 / 16) (t + s ^ 2 / 16) →
      riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (19 * s / 20) →
      |splittingLinearAction B (poleShiftedCoordinates y t q) i t' x| ≤ C₀ * s)
    (hc : 0 < c) (hc40 : c ≤ 1 / 40) {m : ℕ} {Cm : ℝ}
    (hm : ∀ (Du : RealTimeInterval) (v : ℝ → X.data.M → ℝ) (x : X.data.M) (τ r A α : ℝ),
      HypB X.data.S Du v x τ r (r ^ 2) A α → Ioc (τ - r ^ 2) τ ⊆ X.domain.regular →
        Ioc (τ - r ^ 2) τ ⊆ Du.regular → ConclB X.data.S v x τ r (r ^ 2) A Cm m 0)
    (i : Fin k) {t' : ℝ} {z : X.data.M} (ht' : t' ∈ Icc (t - (c * s) ^ 2 / 4) t)
    (hz : riemannianEDistOf (X.data.S.base.metric t) q z < ENNReal.ofReal (37 * s / 40)) :
    funDerivNorm (X.data.S.base.metric t') m
        (splittingLinearAction B (poleShiftedCoordinates y t q) i t') z ≤
      Cm * (C₀ * s) / (c * s) ^ m ∧
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (splittingLinearAction B (poleShiftedCoordinates y t q) i t') := by
  obtain ⟨Du, hB, hreg, hregu⟩ :=
    gramOsc_hypB_gen X hJ hy B ht hη hs hkst hst0 hend hrad hcoord hc hc40 i hz
  have hC := hm Du _ z t (c * s) (C₀ * s) 0 hB hreg hregu
  have hr : 0 < c * s := mul_pos hc hs
  have hr2 : 0 < (c * s) ^ 2 := by positivity
  refine ⟨?_, hB.heat.sliceSmooth t'
    (hB.heat_carrier ⟨by linarith only [ht'.1, hr2], ht'.2⟩)⟩
  have hmin : min ((c * s) ^ 2) ((c * s) ^ 2 / 4) = (c * s) ^ 2 / 4 :=
    min_eq_right (by linarith only [hr2])
  have hmem : (t', z) ∈ Bamler.StdParabolic.parabolicNbhd X.data.S.base.metric z t (c * s / 2)
      (-min ((c * s) ^ 2) ((c * s) ^ 2 / 4)) := by
    refine ⟨?_, ?_⟩
    · rw [hmin, uIcc_of_ge (by linarith only [hr2])]
      exact ⟨by linarith only [ht'.1], ht'.2⟩
    · change riemannianEDistOf (X.data.S.base.metric t) z z < ENNReal.ofReal (c * s / 2)
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.mpr (by positivity)
  have hp := hC.1 rfl (t', z) hmem
  simp only [mul_zero, add_zero, zpow_neg, zpow_natCast, mixedDerivNorm,
    iteratedDeriv_zero] at hp
  rw [div_eq_mul_inv]
  exact hp

/-- **Window bounds on `B_t(x, 37h/40)`, dimension `n`.** For an entropy floor `A` there is
`C > 0` such that, under the hypotheses of `gramOscCoordBoundGen` with `η ≤ 1`, at every
`t' ∈ [t - h²/6400, t]` and `z ∈ B_t(x, 37h/40)`:
`|∇ŷᵢ|² ≤ C²`, `|∇²ŷᵢ|² ≤ (C/h)²`, `|∇³ŷᵢ| ≤ C/h²`, in the metric of time `t'`. -/
theorem gramOscInteriorWindowGen {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hn : 0 < Module.finrank ℝ E) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (X : ClosedUnitRicciSource.{u} E) {δ : ℝ} {k : ℕ} {y : Fin k → ℝ → X.data.M → ℝ},
    X.time = 0 → Icc X.kernelStart 0 ⊆ X.domain.regular →
    IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y →
    ∀ {q : X.data.M} {t η s : ℝ} (B : Matrix (Fin k) (Fin k) ℝ),
    t ∈ Icc (-2 : ℝ) (-1) →
    η ∈ Ioc (0 : ℝ) (min (gramOscCoordEtaGen (Module.finrank ℝ E)) 1) →
    s ∈ Ioc (0 : ℝ) (1 / 10) →
    X.kernelStart ≤ splittingStart t η s →
    splittingStart 0 δ 1 ≤ splittingStart t η s →
    t + s ^ 2 ≤ splittingEnd 0 δ 1 →
    IsCurvatureRadius X.data.S q t (39 * s / 40) →
    -A ≤ pointedNashEntropy X.data.S.base.metric X.kernel (splittingStart t η s) t q →
    IsStrongSplittingMap X.data.S.base.metric X.kernel t η s q
      (splittingLinearAction B (poleShiftedCoordinates y t q)) →
    ∀ (i : Fin k) (t' : ℝ) (z : X.data.M), t' ∈ Icc (t - s ^ 2 / 6400) t →
      riemannianEDistOf (X.data.S.base.metric t) q z < ENNReal.ofReal (37 * s / 40) →
      (X.data.S.base.metric t').inner z
          (gradientFun (X.data.S.base.metric t')
            (splittingLinearAction B (poleShiftedCoordinates y t q) i t') z)
          (gradientFun (X.data.S.base.metric t')
            (splittingLinearAction B (poleShiftedCoordinates y t q) i t') z) ≤ C ^ 2 ∧
        normSq0S (X.data.S.base.metric t') z 2 (hessTensorAt (X.data.S.base.metric t')
          (splittingLinearAction B (poleShiftedCoordinates y t q) i t') z) ≤ (C / s) ^ 2 ∧
        funDerivNorm (X.data.S.base.metric t') 3
          (splittingLinearAction B (poleShiftedCoordinates y t q) i t') z ≤ C / s ^ 2 := by
  set n := Module.finrank ℝ E with hndef
  set C₀ := gramOscCoordConstGen n A with hC₀def
  have hC₀ : 0 < C₀ := gramOscCoordConstGen_pos n A
  obtain ⟨C₁, hC₁, h1'⟩ := stdParabolicInteriorModelAt_one.{u, uE} n
  obtain ⟨C₂, hC₂, h2'⟩ := stdParabolicInteriorModelAt_two.{u, uE} n
  obtain ⟨C₃, hC₃, h3'⟩ := stdParabolicInteriorModelAt_three.{u, uE} n
  set c : ℝ := 1 / 40 with hcdef
  have hc : 0 < c := by norm_num
  have hc40 : c ≤ 1 / 40 := le_rfl
  refine ⟨C₁ * C₀ / c + C₂ * C₀ / c ^ 2 + C₃ * C₀ / c ^ 3 + 1, by positivity, ?_⟩
  intro X δ k y htime hJ hy q t η s B ht hη hs hkst hst0 hend hrad hent hv i t' z ht' hz
  have hcoord : ∀ i (t' : ℝ) (x : X.data.M), t' ∈ Icc (t - s ^ 2 / 16) (t + s ^ 2 / 16) →
      riemannianEDistOf (X.data.S.base.metric t) q x < ENNReal.ofReal (19 * s / 20) →
      |splittingLinearAction B (poleShiftedCoordinates y t q) i t' x| ≤ C₀ * s :=
    fun i t' x ht' hx => gramOscCoordBoundGen hn A X htime hJ hy B ht
      ⟨hη.1, hη.2.trans (min_le_left _ _)⟩ hs hkst hst0 hend hrad hent hv i ht' hx
  have hη1 : η ∈ Ioc (0 : ℝ) 1 := ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  have ht0 : t ≤ 0 := by linarith only [ht.2]
  have hs0 := hs.1
  have ht'' : t' ∈ Icc (t - (c * s) ^ 2 / 4) t :=
    ⟨by have := ht'.1; rw [hcdef]; nlinarith only [this], ht'.2⟩
  obtain ⟨hg1, hsm⟩ := gramOsc_funDerivNorm_le_gen X hJ hy B ht0 hη1 hs0 hkst hst0 hend hrad
    hcoord hc hc40 (h1' E rfl X.data.M X.domain X.data.S X.data.isSolution) i ht'' hz
  obtain ⟨hh1, -⟩ := gramOsc_funDerivNorm_le_gen X hJ hy B ht0 hη1 hs0 hkst hst0 hend hrad
    hcoord hc hc40 (h2' E rfl X.data.M X.domain X.data.S X.data.isSolution) i ht'' hz
  obtain ⟨hk1, -⟩ := gramOsc_funDerivNorm_le_gen X hJ hy B ht0 hη1 hs0 hkst hst0 hend hrad
    hcoord hc hc40 (h3' E rfl X.data.M X.domain X.data.S X.data.isSolution) i ht'' hz
  rw [funDerivNorm_one_eq_sqrt_inner_gradient _ hsm] at hg1
  rw [funDerivNorm_two_eq_sqrt_normSq_hessTensorAt _ hsm] at hh1
  have hT1 : 0 ≤ C₁ * C₀ / c := by positivity
  have hT2 : 0 ≤ C₂ * C₀ / c ^ 2 := by positivity
  have hT3 : 0 ≤ C₃ * C₀ / c ^ 3 := by positivity
  have he1 : C₁ * (C₀ * s) / (c * s) ^ 1 = C₁ * C₀ / c := by
    field_simp
  have he2 : C₂ * (C₀ * s) / (c * s) ^ 2 = C₂ * C₀ / c ^ 2 / s := by
    field_simp
  have he3 : C₃ * (C₀ * s) / (c * s) ^ 3 = C₃ * C₀ / c ^ 3 / s ^ 2 := by
    field_simp
  rw [he1] at hg1
  rw [he2] at hh1
  rw [he3] at hk1
  refine ⟨le_sq_of_sqrt_le hg1 (by linarith only [hT2, hT3]), le_sq_of_sqrt_le hh1 ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith only [hT1, hT3]) hs0.le
  · exact hk1.trans (div_le_div_of_nonneg_right (by linarith only [hT1, hT2]) (by positivity))

end RicciFlow.Bamler.Structure
