/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.UniformOpenIntrinsicEnergy
import HarmonicMaps.Analysis.Sobolev.ParametricVectorEnergyBounds
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartRadius
import HarmonicMaps.Geometry.Riemannian.OpenNormalChartBounds
import HarmonicMaps.MeasureTheory.Average

/-! # Original energy budgets on retained normal charts

Centered and arbitrarily shifted averages use the original stationary map,
metric volume and budget. The exact real radius-ratio exponent is retained. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

private theorem scaled_average_ball_eq {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (a : EuclideanSpace ℝ (Fin d))
    {s : ℝ} (hs : 0 < s) :
    s ^ 2 * (⨍ z in Metric.ball a s, f z) =
      (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1))⁻¹ *
        s ^ (2 - (d : ℝ)) * ∫ z in Metric.ball a s, f z := by
  have hvol : volume.real (Metric.ball a s) =
      s ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simp only [measureReal_def, Measure.addHaar_ball_of_pos volume a hs,
      ENNReal.toReal_mul, finrank_euclideanSpace_fin,
      ENNReal.toReal_ofReal (pow_nonneg hs.le d)]
  rw [setAverage_eq, hvol, Real.rpow_sub hs, Real.rpow_two, Real.rpow_natCast]
  simp only [smul_eq_mul, mul_inv_rev]
  ring

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original energy budget controls centered and shifted averages on the
same retained chart and H1 witness. The shifted estimate uses B_R(a) contained
in B_(2R)(0), and consequently requires 4R at most the uniform radius. -/
theorem scaled_average_weakEnergyDensity_bounds_on_retained_uniform_normal_chart
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let unitBallVolume := volume.real (Metric.ball (0 : E) 1)
    let Γ := (161 / 160 : ℝ) ^ 2 / ((159 / 160 : ℝ) ^ d * unitBallVolume) *
      (4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2)
    ∀ x : U, (x : M) ∈ riemannianBallOf g p (3 / 2) →
    ∀ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψ.source = Metric.ball (0 : E) (2 * ρ) →
      Ψ.target = Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ) →
      (∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x.val z) →
    ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a))
      (hv : ∀ a, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) a) Ψ.source),
      IsIntrinsicDomainStationary hu → ∀ {Λ : ℝ},
      (∫ q in riemannianBallOf g p 2,
        ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
          ∂riemannianVolumeMeasure I M g) ≤ Λ →
      let M₀ := Real.exp (((d : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
        ρ ^ (2 - (d : ℝ)) * Λ
      (∀ s : ℝ, 0 < s → 2 * s ≤ ρ →
        s ^ 2 * (⨍ z in Metric.ball (0 : E) s, DeGiorgi.weakEnergyDensity hv z) ≤ Γ * M₀) ∧
      ∀ (a : E) (R : ℝ), 0 < R → 4 * R ≤ ρ → ‖a‖ ≤ R →
        R ^ 2 * (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity hv z) ≤
          (2 : ℝ) ^ ((d : ℝ) - 2) * Γ * M₀ := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro x hx Ψ hsrc htgt hval n u hu hv hs Λ henergy
  let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
  let unitBallVolume := volume.real (Metric.ball (0 : E) 1)
  let β := (161 / 160 : ℝ)
  let c := (159 / 160 : ℝ) ^ d
  let Γ := β ^ 2 / (c * unitBallVolume) * (4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2)
  let M₀ := Real.exp (((d : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
    ρ ^ (2 - (d : ℝ)) * Λ
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρK : ρ ≤ 1 / (16 * max 1 K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hH : 0 < max (1 : ℝ) K := lt_max_of_lt_left zero_lt_one
  have h2K : K * (2 * ρ) ≤ 1 / 8 := by
    have hm := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hH)).mp hρK
    have hk := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) K) hρ.le
    nlinarith
  have hsmall : K ^ 2 * (2 * ρ) ^ 2 ≤ 1 / 64 := by
    have hh := (sq_le_sq₀ (mul_nonneg hK (by positivity : 0 ≤ 2 * ρ))
      (by norm_num : (0 : ℝ) ≤ 1 / 8)).mpr h2K
    nlinarith
  have hgeo := squaredDistance_potential_on_uniform_ball g p hK hι hinj hsec
  change 0 < ρ ∧ ρ ≤ 1 / 16 ∧ _ at hgeo
  have hcontain : riemannianBallOf g x.val (4 * ρ) ⊆ riemannianBallOf g p 2 :=
    (hgeo.2.2 x.val hx).1
  have hsecx : ∀ q ∈ riemannianBallOf g x.val (2 * ρ), ∀ v w : TangentSpace I q,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g q v w| ≤ K ^ 2 := by
    intro q hq
    exact hsec q (hcontain (riemannianBallOf_mono g x.val (by linarith) hq))
  obtain ⟨hJ₀, hA⟩ :=
    orthonormalParamDensity_lower_and_mfderiv_upper_of_open_normal_chart
      g x.val U Ψ hsrc hval hsmall hsecx (EuclideanSpace.basisFun (Fin d) ℝ)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hβ : 0 ≤ β := by norm_num [β]
  have hJ : ∀ z ∈ Ψ.source, c ≤ orthonormalParamDensity (g.restrictOpen U) Ψ
      (EuclideanSpace.basisFun (Fin d) ℝ) z := by
    intro z hz
    simpa only [c, finrank_euclideanSpace_fin] using hJ₀ z hz
  have hcenter (s : ℝ) (hs0 : 0 < s) (hsρ : 2 * s ≤ ρ) :
      s ^ 2 * (⨍ z in Metric.ball (0 : E) s, DeGiorgi.weakEnergyDensity hv z) ≤
        Γ * M₀ := by
    have hBsrc : Metric.ball (0 : E) s ⊆ Ψ.source := by
      rw [hsrc]
      exact Metric.ball_subset_ball (by linarith)
    have hballU : riemannianBallOf g x.val s ⊆ U :=
      (riemannianBallOf_mono g x.val (by linarith : s ≤ 4 * ρ)).trans
        (hcontain.trans hBU)
    have himage : Ψ '' Metric.ball (0 : E) s ⊆
        riemannianBallOf (g.restrictOpen U) x s := by
      rintro q ⟨z, hz, rfl⟩
      have hzsrc := hBsrc hz
      have hzTarget := Ψ.map_source hzsrc
      have hfin : riemannianEDistOf g x.val (Ψ z : M) ≠ ⊤ :=
        ne_top_of_lt ((show riemannianEDistOf g x.val (Ψ z : M) <
          ENNReal.ofReal (2 * ρ) from
            (show Ψ z ∈ Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ) from
              htgt ▸ hzTarget)).trans_le le_top)
      have hn := norm_symm_eq_riemannianEDist_of_open_normal_chart
        g x.val U Ψ hsrc hval hzTarget
      have hinv : Ψ.symm.toPartialEquiv (Ψ.toPartialEquiv z) = z := Ψ.left_inv hzsrc
      rw [hinv] at hn
      rw [Geometry.Metric.riemannianBallOf_restrictOpen_eq_preimage_of_subset g U x hballU]
      change riemannianEDistOf g x.val (Ψ z : M) < ENNReal.ofReal s
      apply (ENNReal.lt_ofReal_iff_toReal_lt hfin).mpr
      rw [← hn]
      simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hcoord := integral_parametric_weakEnergyDensity_le_of_witness
      hu Ψ hv hc hβ hJ hA Metric.isOpen_ball.measurableSet hBsrc
    have hmono := setIntegral_mono_set
      (integrable_weakIntrinsicEnergyDensity hu).integrableOn
      (Filter.Eventually.of_forall fun q => weakIntrinsicEnergyDensity_nonneg hu q)
      (Filter.Eventually.of_forall fun q hq => himage hq)
    have hcoord' : (∫ z in Metric.ball (0 : E) s, DeGiorgi.weakEnergyDensity hv z) ≤
        β ^ 2 / c * (∫ q in riemannianBallOf (g.restrictOpen U) x s,
          weakIntrinsicEnergyDensity hu q ∂riemannianVolumeMeasure I U (g.restrictOpen U)) :=
      hcoord.trans (mul_le_mul_of_nonneg_left hmono (div_nonneg (sq_nonneg β) hc.le))
    have hraw := scaled_energy_ball_le_correctedIntrinsicDirichletEnergy_double hu x K hs0
    have hbudget := correctedIntrinsicDirichletEnergy_restrictOpen_le_uniform_budget
      g p U hBU hK hι hinj hsec hs henergy x hx (2 * s) (by positivity) hsρ
    simp only [finrank_euclideanSpace_fin] at hraw hbudget
    have hrawM : s ^ (2 - (d : ℝ)) *
        (∫ q in riemannianBallOf (g.restrictOpen U) x s,
          weakIntrinsicEnergyDensity hu q ∂riemannianVolumeMeasure I U (g.restrictOpen U)) ≤
          (4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2) * M₀ :=
      hraw.trans (mul_le_mul_of_nonneg_left hbudget (by positivity))
    have hscaled : s ^ (2 - (d : ℝ)) *
        (∫ z in Metric.ball (0 : E) s, DeGiorgi.weakEnergyDensity hv z) ≤
          (β ^ 2 / c) * ((4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2) * M₀) := by
      calc
        _ ≤ s ^ (2 - (d : ℝ)) * (β ^ 2 / c *
            ∫ q in riemannianBallOf (g.restrictOpen U) x s,
              weakIntrinsicEnergyDensity hu q
                ∂riemannianVolumeMeasure I U (g.restrictOpen U)) :=
          mul_le_mul_of_nonneg_left hcoord' (Real.rpow_nonneg hs0.le _)
        _ = (β ^ 2 / c) * (s ^ (2 - (d : ℝ)) *
            ∫ q in riemannianBallOf (g.restrictOpen U) x s,
              weakIntrinsicEnergyDensity hu q
                ∂riemannianVolumeMeasure I U (g.restrictOpen U)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hrawM (div_nonneg (sq_nonneg β) hc.le)
    calc
      _ = unitBallVolume⁻¹ * (s ^ (2 - (d : ℝ)) *
          ∫ z in Metric.ball (0 : E) s, DeGiorgi.weakEnergyDensity hv z) := by
        rw [scaled_average_ball_eq _ _ hs0]
        ring
      _ ≤ unitBallVolume⁻¹ * ((β ^ 2 / c) * ((4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2) * M₀)) :=
        mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = Γ * M₀ := by
        dsimp only [Γ]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  refine ⟨hcenter, ?_⟩
  intro a R hR hRρ ha
  have hball : Metric.ball a R ⊆ Metric.ball (0 : E) (2 * R) := by
    apply Metric.ball_subset_ball'
    simpa only [dist_zero_right] using (show R + ‖a‖ ≤ 2 * R by linarith)
  have hBsrc : Metric.ball (0 : E) (2 * R) ⊆ Ψ.source := by
    rw [hsrc]
    exact Metric.ball_subset_ball (by linarith)
  have hint := (DeGiorgi.integrable_weakEnergyDensity hv).mono_set hBsrc
  have havg := average_ball_le_mul_average_ball_of_subset volume a (0 : E) hR hball hint
    (Filter.Eventually.of_forall fun z => DeGiorgi.weakEnergyDensity_nonneg hv z)
  have hratio : (2 * R) / R = (2 : ℝ) := by field_simp [hR.ne']
  simp only [hratio, finrank_euclideanSpace_fin] at havg
  have hcenter2 := hcenter (2 * R) (by positivity) (by nlinarith)
  have hpow : (2 : ℝ) ^ ((d : ℝ) - 2) * 4 = (2 : ℝ) ^ d := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Real.rpow_two]
    ring
  have hcoef : R ^ 2 * (2 : ℝ) ^ d =
      (2 : ℝ) ^ ((d : ℝ) - 2) * (2 * R) ^ 2 := by
    rw [← hpow]
    ring
  calc
    _ ≤ R ^ 2 * ((2 : ℝ) ^ d *
        (⨍ z in Metric.ball (0 : E) (2 * R), DeGiorgi.weakEnergyDensity hv z)) :=
      mul_le_mul_of_nonneg_left havg (sq_nonneg R)
    _ = (2 : ℝ) ^ ((d : ℝ) - 2) * ((2 * R) ^ 2 *
        (⨍ z in Metric.ball (0 : E) (2 * R), DeGiorgi.weakEnergyDensity hv z)) := by
      rw [← mul_assoc, hcoef]
      ring
    _ ≤ (2 : ℝ) ^ ((d : ℝ) - 2) * (Γ * M₀) :=
      mul_le_mul_of_nonneg_left hcenter2 (by positivity)
    _ = _ := by ring

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The original energy budget controls both actual energy averages in a
two-sided normal-chart score comparison. The two charts and their coordinate
weak witnesses are supplied before all query radii and distortion parameters.
The same shifted-ball constant works in every source and target dimension. -/
theorem scaled_average_weakEnergyDensity_bounds_on_retained_normal_transition_balls
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2), ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let unitBallVolume := volume.real (Metric.ball (0 : E) 1)
    let Γ := (161 / 160 : ℝ) ^ 2 / ((159 / 160 : ℝ) ^ d * unitBallVolume) *
      (4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2)
    let D := (2 : ℝ) ^ ((d : ℝ) - 2) * Γ
    ∀ x : U, (x : M) ∈ riemannianBallOf g p (3 / 2) →
    ∀ y : U, (y : M) ∈ riemannianBallOf g p (3 / 2) →
    ∀ Ψx : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψx.source = Metric.ball (0 : E) (2 * ρ) →
      Ψx.target = Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ) →
      (∀ z ∈ Ψx.source, (Ψx z : M) = framedExpMap g x.val z) →
    ∀ Ψy : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψy.source = Metric.ball (0 : E) (2 * ρ) →
      Ψy.target = Subtype.val ⁻¹' riemannianBallOf g y.val (2 * ρ) →
      (∀ z ∈ Ψy.source, (Ψy z : M) = framedExpMap g y.val z) →
    ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j))
      (vx : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψx z) j) Ψx.source)
      (vy : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψy z) j) Ψy.source),
      IsIntrinsicDomainStationary hu → ∀ {Λ : ℝ},
      (∫ q in riemannianBallOf g p 2,
        ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
          ∂riemannianVolumeMeasure I M g) ≤ Λ →
      let M₀ := Real.exp (((d : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
        ρ ^ (2 - (d : ℝ)) * Λ
      ∀ (a : E) (R η : ℝ), 0 < R → R ≤ ρ / 8 → ‖a‖ ≤ R →
        0 ≤ η → η ≤ 1 →
        R ^ 2 * (⨍ z in Metric.ball a R, DeGiorgi.weakEnergyDensity vx z) ≤ D * M₀ ∧
        R ^ 2 * (⨍ z in Metric.ball (0 : E) ((1 + η) * R),
          DeGiorgi.weakEnergyDensity vy z) ≤ D * M₀ := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro x hx y hy Ψx hsrcx htgtx hvalx Ψy hsrcy htgty hvaly n u hu vx vy hs Λ henergy
  have hxavg := scaled_average_weakEnergyDensity_bounds_on_retained_uniform_normal_chart
    g p U hBU hK hι hinj hsec x hx Ψx hsrcx htgtx hvalx hu vx hs henergy
  have hyavg := scaled_average_weakEnergyDensity_bounds_on_retained_uniform_normal_chart
    g p U hBU hK hι hinj hsec y hy Ψy hsrcy htgty hvaly hu vy hs henergy
  intro a R η hR hRρ ha hη hηone
  have h4R : 4 * R ≤ min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K))) := by
    linarith
  have hRle : R ≤ (1 + η) * R := by nlinarith [mul_nonneg hη hR.le]
  have hRplus : 0 < (1 + η) * R := hR.trans_le hRle
  have hRplus_le : (1 + η) * R ≤ 2 * R := by
    nlinarith [mul_le_mul_of_nonneg_right hηone hR.le]
  have h4Rplus : 4 * ((1 + η) * R) ≤
      min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K))) := by
    linarith
  have hybound := hyavg.2 (0 : E) ((1 + η) * R) hRplus h4Rplus
    (by simpa only [norm_zero] using hRplus.le)
  have haverage : 0 ≤ (⨍ z in Metric.ball (0 : E) ((1 + η) * R),
      DeGiorgi.weakEnergyDensity vy z) :=
    average_nonneg (fun z => DeGiorgi.weakEnergyDensity_nonneg vy z)
  refine ⟨hxavg.2 a R hR h4R ha, ?_⟩
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRle 2) haverage).trans hybound

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp

variable {d : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin d)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
local notation "E" => EuclideanSpace ℝ (Fin d)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- An arbitrary shifted ball inherits the original energy budget from any
admissible enclosing centered ball, with the exact energy-scaling power.
The supplied chart precedes the map; the supplied weak witness precedes all
shift and radius queries. No stationarity of the coordinate map is assumed. -/
theorem scaled_average_weakEnergyDensity_le_on_shifted_retained_normal_ball
    (g : SmoothRiemannianMetric I M) (p : M)
    (U : TopologicalSpace.Opens M) (hBU : riemannianBallOf g p 2 ⊆ U)
    {K ι : ℝ} (hK : 0 ≤ K) (hι : 0 < ι)
    (hinj : ∀ z ∈ riemannianBallOf g p (3 / 2),
      ENNReal.ofReal ι ≤ framedInjRadius g z)
    (hsec : ∀ z ∈ riemannianBallOf g p 2, ∀ v w : TangentSpace I z,
      LinearIndependent ℝ ![v, w] → |sectionalCurvature g z v w| ≤ K ^ 2) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let ρ := min (1 / 16 : ℝ) (min (ι / 16) (1 / (16 * max 1 K)))
    let unitBallVolume := volume.real (Metric.ball (0 : E) 1)
    let Γ := (161 / 160 : ℝ) ^ 2 / ((159 / 160 : ℝ) ^ d * unitBallVolume) *
      (4 / 3 : ℝ) * (2 : ℝ) ^ ((d : ℝ) - 2)
    ∀ x : U, (x : M) ∈ riemannianBallOf g p (3 / 2) →
    ∀ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E U ∞,
      Ψ.source = Metric.ball (0 : E) (2 * ρ) →
      Ψ.target = Subtype.val ⁻¹' riemannianBallOf g x.val (2 * ρ) →
      (∀ z ∈ Ψ.source, (Ψ z : M) = framedExpMap g x.val z) →
    ∀ {n : ℕ} {u : U → EuclideanSpace ℝ (Fin n)}
      (hu : ∀ j, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q j))
      (hv : ∀ j, DeGiorgi.MemW1pWitness 2 (fun z => u (Ψ z) j) Ψ.source),
      IsIntrinsicDomainStationary hu → ∀ {Λ : ℝ},
      (∫ q in riemannianBallOf g p 2,
        ((Subtype.val : U → M).extend (weakIntrinsicEnergyDensity hu) 0) q
          ∂riemannianVolumeMeasure I M g) ≤ Λ →
      let M₀ := Real.exp (((d : ℝ) + 2) * K ^ 2 * ρ ^ 2 / 2) *
        ρ ^ (2 - (d : ℝ)) * Λ
      ∀ (a : E) (s S : ℝ), 0 < s → ‖a‖ + s ≤ S → 2 * S ≤ ρ →
        s ^ 2 * (⨍ z in Metric.ball a s, DeGiorgi.weakEnergyDensity hv z) ≤
          Γ * M₀ * (S / s) ^ ((d : ℝ) - 2) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  dsimp only
  intro x hx Ψ hsrc htgt hval n u hu hv hstationary Λ henergy
  have hcenter :=
    (scaled_average_weakEnergyDensity_bounds_on_retained_uniform_normal_chart
      g p U hBU hK hι hinj hsec x hx Ψ hsrc htgt hval hu hv hstationary henergy).1
  intro a s S hs hcontain hSρ
  have hS : 0 < S := by linarith [norm_nonneg a]
  have hball : Metric.ball a s ⊆ Metric.ball (0 : E) S := by
    apply Metric.ball_subset_ball'
    simpa only [dist_zero_right, add_comm] using hcontain
  have hBsrc : Metric.ball (0 : E) S ⊆ Ψ.source := by
    rw [hsrc]
    apply Metric.ball_subset_ball
    linarith
  have hint := (DeGiorgi.integrable_weakEnergyDensity hv).mono_set hBsrc
  have havg := average_ball_le_mul_average_ball_of_subset volume a (0 : E)
    hs hball hint
    (Filter.Eventually.of_forall fun z => DeGiorgi.weakEnergyDensity_nonneg hv z)
  simp only [finrank_euclideanSpace_fin] at havg
  have hcenterS := hcenter S hS hSρ
  have hratio : 0 < S / s := div_pos hS hs
  have hpower : (S / s) ^ ((d : ℝ) - 2) * (S / s) ^ 2 = (S / s) ^ d := by
    rw [Real.rpow_sub hratio, Real.rpow_natCast, Real.rpow_two]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hratio.ne')
  have hcoef : s ^ 2 * (S / s) ^ d =
      (S / s) ^ ((d : ℝ) - 2) * S ^ 2 := by
    calc
      _ = (S / s) ^ ((d : ℝ) - 2) * ((S / s) ^ 2 * s ^ 2) := by
        rw [← hpower]
        ring
      _ = _ := by rw [← mul_pow, div_mul_cancel₀ _ hs.ne']
  calc
    _ ≤ s ^ 2 * ((S / s) ^ d *
        (⨍ z in Metric.ball (0 : E) S, DeGiorgi.weakEnergyDensity hv z)) :=
      mul_le_mul_of_nonneg_left havg (sq_nonneg s)
    _ = (S / s) ^ ((d : ℝ) - 2) * (S ^ 2 *
        (⨍ z in Metric.ball (0 : E) S, DeGiorgi.weakEnergyDensity hv z)) := by
      rw [← mul_assoc, hcoef, mul_assoc]
    _ ≤ _ := by
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left hcenterS (Real.rpow_nonneg hratio.le _)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
