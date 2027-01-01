/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.NativeMetricWeakInteriorRegularity
import RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

/-! # Weighted chart regularity for a general smooth moving metric: contract -/
noncomputable section
open Bundle Manifold MeasureTheory Filter Function Set
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.Euclidean
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "Eucl" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Bounded interior derivatives of a genuine weighted chart solution for the given metric. -/
def nativeMetricWeightedInteriorRegularityContract
    (g : ℝ → SmoothRiemannianMetric I M) (a b c d : ℝ)
    (α : M) (O O₀ : Set Eucl) : Prop :=
  let μ := (volume.restrict (Icc a b)).prod ((volume : Measure Eucl).restrict O)
  let μ₀ := (volume.restrict (Icc c d)).prod ((volume : Measure Eucl).restrict O₀)
  let ρ := fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2
  let A := fun i j (p : ℝ × Eucl) => weightedInvGramOnEuclid (g p.1) α i j p.2
  ∃ N : ℝ, 0 ≤ N ∧ ∀ (U S : Lp ℝ 2 μ)
    (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
    (∀ i, HasProductWeakDerivative μ (Ioo a b ×ˢ O) (D i) U (some i)) →
    (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo a b ×ˢ O →
      (∫ p, ρ p * U p * fderiv ℝ φ p (1, 0) ∂μ) =
        (∑ i, ∑ j, ∫ p, A i j p * D i p *
          fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, S p * φ p ∂μ) →
    ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
    ∃ Dt : Lp ℝ 2 μ₀,
      (‖Dt‖ ^ 2 + ∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤
        N * (‖S‖ ^ 2 + ‖U‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) ∧
      (∀ i j, HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀)
        (Hess i j) (fun p => D i p) (some j)) ∧
      HasProductWeakDerivative μ₀ (Ioo c d ×ˢ O₀) Dt (fun p => U p) none ∧
      (Dt =ᵐ[μ₀] fun p => (ρ p)⁻¹ *
        (∑ i, ∑ j, (A i j p * Hess i j p +
          fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * D i p)) +
            (ρ p)⁻¹ * S p - ((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) * U p)

open private exists_native_supported_time_lift restriction_of_native_chart_lift
  scalarLpMultiplier scalarLpMultiplier_coeFn from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma supported_chart_lift (q : SmoothRiemannianMetric I M)
    (α : M) {O K : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ν : Measure ℝ) [SFinite ν]
      (W : Lp ℝ 2 (ν.prod (volume.restrict O)))
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 (ν.prod (volume.restrict O))),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => D i (t, y)) (fun y => W (t, y)) O) →
      (∀ᵐ p ∂ν.prod (volume.restrict O), p.2 ∉ K → W p = 0) →
      ∃ V : Lp (TensorH1Compl q 0 0) 2 ν,
        ‖V‖ ≤ C * (‖W‖ + ∑ i, ‖D i‖) ∧
        (Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (((chartRestrictionLp q α hO.measurableSet hOc hOs 2).comp
            (scalarH1ToL2 q)).compLpL 2 ν V) = W) ∧
        ∀ i, Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          ((scalarChartPartial q α hO hOc hOs i).compLpL 2 ν V) = D i := by
  choose C hC hlift using exists_native_supported_time_lift q α hO hOc hOs hK hKO
  refine ⟨C, hC, ?_⟩
  intro ν _ W D hD hs
  choose V P _hPraw hV hP hVn using hlift ν W D hD hs
  let R := (chartRestrictionLp q α hO.measurableSet hOc hOs 2).comp (scalarH1ToL2 q)
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  let : SecondCountableTopology (Lp ℝ 2 (volume.restrict O)) := Lp.SecondCountableTopology
  let Dc := fun i => Lp.curry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (D i)
  have hDc (i) := Lp.curry_coeFn (𝕜 := ℝ) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (D i)
  have hRV : ∀ᵐ t ∂ν, (R (V t) : Eucl → ℝ) =ᵐ[volume.restrict O]
      fun y => W (t, y) := by
    filter_upwards [hV, hP] with t ht hp
    exact (restriction_of_native_chart_lift q α hO hOc hOs (V t) ht).trans hp
  have hDV (i) : ∀ᵐ t ∂ν,
      (scalarChartPartial q α hO hOc hOs i (V t) : Eucl → ℝ) =ᵐ[volume.restrict O]
        fun y => D i (t, y) := by
    filter_upwards [hD i, hP, hV, hDc i] with t hd hp hv hc
    have hr := restriction_of_native_chart_lift q α hO hOc hOs (V t) hv
    have he := scalarChartPartial_eq_of_hasWeakPartialDeriv q α hO hOc hOs (V t) i
      (Dc i t) ((hd.congr_ae hp.symm hc.symm).congr_ae hr.symm EventuallyEq.rfl)
    rw [← he]
    exact hc
  have hprod (L : TensorH1Compl q 0 0 →L[ℝ] Lp ℝ 2 (volume.restrict O))
      (Y : Lp ℝ 2 (ν.prod (volume.restrict O)))
      (hY : ∀ᵐ t ∂ν, (L (V t) : Eucl → ℝ) =ᵐ[volume.restrict O]
        fun y => Y (t, y)) :
      Lp.uncurry ℝ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (L.compLpL 2 ν V) = Y := by
    apply Lp.ext
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (Lp.stronglyMeasurable _).measurable
        (Lp.stronglyMeasurable Y).measurable)).mpr
    filter_upwards [Lp.uncurry_compLpL_coeFn (𝕜 := ℝ)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) L V, hY] with t hu hy
    exact EventuallyEq.trans hu hy
  exact ⟨V, hVn, hprod R W hRV, fun i => hprod _ (D i) (hDV i)⟩

private lemma weighted_normalized_source {n : ℕ}
    (μ : Measure (ℝ × EuclideanSpace ℝ (Fin n))) [IsLocallyFiniteMeasure μ]
    {Ω : Set (ℝ × EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (ρ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (A : Fin n → Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (hρ : ContDiffOn ℝ ∞ ρ Ω) (hne : ∀ p ∈ Ω, ρ p ≠ 0)
    (hi : MemLp (fun p => (ρ p)⁻¹) ∞ μ)
    (hl : MemLp (fun p => (ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) ∞ μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (W S : Lp ℝ 2 μ) (D : Fin n → Lp ℝ 2 μ),
      (∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        (∫ p, ρ p * W p * fderiv ℝ φ p (1, 0) ∂μ) =
          (∑ i, ∑ j, ∫ p, A i j p * D i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, S p * φ p ∂μ) →
      ∃ F : Lp ℝ 2 μ, ‖F‖ ^ 2 ≤ C * (‖S‖ ^ 2 + ‖W‖ ^ 2) ∧
        ∀ φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ,
          ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ p, W p * fderiv ℝ φ p (1, 0) ∂μ) =
            (∑ i, ∑ j, ∫ p, A i j p * D i p *
              fderiv ℝ (fun z => φ z / ρ z) p (0, EuclideanSpace.single j 1) ∂μ) -
                ∫ p, F p * φ p ∂μ := by
  let Mi := scalarLpMultiplier hi
  let Ml := scalarLpMultiplier hl
  refine ⟨2 * (‖Mi‖ ^ 2 + ‖Ml‖ ^ 2), by positivity, ?_⟩
  intro W S D hw
  let F := Mi S - Ml W
  have hf : F =ᵐ[μ] fun p => (ρ p)⁻¹ * S p -
      ((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) * W p := by
    filter_upwards [Lp.coeFn_sub (Mi S) (Ml W), scalarLpMultiplier_coeFn hi S,
      scalarLpMultiplier_coeFn hl W] with p hp hi hl
    exact hp.trans (congrArg₂ (fun x y : ℝ => x - y) hi hl)
  refine ⟨F, ?_, ?_⟩
  · have hn : ‖F‖ ≤ ‖Mi‖ * ‖S‖ + ‖Ml‖ * ‖W‖ :=
      (norm_sub_le _ _).trans (add_le_add (Mi.le_opNorm S) (Ml.le_opNorm W))
    have hs := pow_le_pow_left₀ (norm_nonneg F) hn 2
    nlinarith only [hs, sq_nonneg (‖Mi‖ * ‖S‖ - ‖Ml‖ * ‖W‖),
      mul_nonneg (sq_nonneg ‖Mi‖) (sq_nonneg ‖W‖),
      mul_nonneg (sq_nonneg ‖Ml‖) (sq_nonneg ‖S‖)]
  · intro φ hφ hc hs
    have hh := integral_fderiv_eq_of_weighted_identity hΩ (1, 0)
      ((Lp.memLp W).locallyIntegrable (by norm_num))
      ((Lp.memLp S).locallyIntegrable (by norm_num)) hρ hne
      (fun ψ => ∑ i, ∑ j, ∫ p, A i j p * D i p *
        fderiv ℝ ψ p (0, EuclideanSpace.single j 1) ∂μ) hw hφ hc hs
    refine hh.trans ?_
    congr 1
    exact integral_congr_ae (hf.symm.mono fun p hp => congrArg (· * φ p) hp)

open private exists_localized_chart_packet square_sum_with_scalar_le from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

private lemma metric_localized_hessian
    (q : SmoothRiemannianMetric I M) {g : ℝ → SmoothRiemannianMetric I M}
    {T : RealTimeInterval} (hg : MetricFamilySmoothOn T g) {a b c d : ℝ}
    (hab : a < b) (hac : a < c) (hdb : d < b) (hKT : Icc a b ⊆ T.regular)
    (α : M) {O K O₀ : Set Eucl} (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hK : IsCompact K) (hKO : K ⊆ O) (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O)
    {χ : ℝ × Eucl → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχΩ : tsupport χ ⊆ Ioo a b ×ˢ O) (hχK : tsupport χ ⊆ univ ×ˢ K)
    (hχone : ∀ p ∈ Icc c d ×ˢ O₀, χ p = 1 ∧ fderiv ℝ χ p = 0)
    (hρ : ContDiffOn ℝ ∞ (fun p : ℝ × Eucl => densityOnEuclid (g p.1) α p.2)
      (Ioo a b ×ˢ O))
    (hA : ∀ i j, ContDiffOn ℝ ∞
      (fun p : ℝ × Eucl => weightedInvGramOnEuclid (g p.1) α i j p.2) (Ioo a b ×ˢ O))
    (hrinv : MemLp (fun p : ℝ × Eucl => (densityOnEuclid (g p.1) α p.2)⁻¹) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O)))
    (hlog : MemLp (fun p : ℝ × Eucl => (densityOnEuclid (g p.1) α p.2)⁻¹ *
      fderiv ℝ (fun z : ℝ × Eucl => densityOnEuclid (g z.1) α z.2) p (1, 0)) ∞
      ((volume.restrict (Icc a b)).prod (volume.restrict O))) :
    let ν := volume.restrict (Icc a b)
    let μ := ν.prod (volume.restrict O)
    let ν₀ := volume.restrict (Icc c d)
    let μ₀ := ν₀.prod (volume.restrict O₀)
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (W S : Lp ℝ 2 μ)
      (D : Fin (Module.finrank ℝ E) → Lp ℝ 2 μ),
      (∀ i, ∀ᵐ t ∂ν, DeGiorgi.HasWeakPartialDeriv i
        (fun y => D i (t, y)) (fun y => W (t, y)) O) →
      (∀ φ : ℝ × Eucl → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ Ioo a b ×ˢ O →
        (∫ p, densityOnEuclid (g p.1) α p.2 * W p * fderiv ℝ φ p (1, 0) ∂μ) =
          (∑ i, ∑ j, ∫ p, weightedInvGramOnEuclid (g p.1) α i j p.2 * D i p *
            fderiv ℝ φ p (0, EuclideanSpace.single j 1) ∂μ) - ∫ p, S p * φ p ∂μ) →
      ∃ Hess : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Lp ℝ 2 μ₀,
        (∑ i, ∑ j, ‖Hess i j‖ ^ 2) ≤
          N * (‖S‖ ^ 2 + ‖W‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) ∧
        ∀ i j, ∀ᵐ t ∂ν₀, DeGiorgi.HasWeakPartialDeriv j
          (fun y => Hess i j (t, y)) (fun y => D i (t, y)) O₀ := by
  classical
  intro ν μ ν₀ μ₀
  choose Cl hCl hlocal using exists_localized_chart_packet (ν := ν) hO isOpen_Ioo
    (fun i j p => weightedInvGramOnEuclid (g p.1) α i j p.2) hρ hA hχ hχc hχΩ hχK
  choose Cv hCv hlift using supported_chart_lift q α hO hOc hOs hK hKO
  have hne (p : ℝ × Eucl) (hp : p ∈ Ioo a b ×ˢ O) :
      densityOnEuclid (g p.1) α p.2 ≠ 0 :=
    (densityOnEuclid_pos (g p.1) α (hOs (subset_closure hp.2))).ne'
  choose Cf hCf hforce using weighted_normalized_source μ (isOpen_Ioo.prod hO)
    (fun p => densityOnEuclid (g p.1) α p.2)
    (fun i j p => weightedInvGramOnEuclid (g p.1) α i j p.2) hρ hne hrinv hlog
  choose Nh hNh hsecond using native_metric_weak_interior_regularity q g T hg a b hab
    hKT α O hO hOc hOs c d hac hdb O₀ hO₀ hO₀O
  let n : ℝ := Fintype.card (Fin (Module.finrank ℝ E)) + 1
  let N := Nh * (Cv ^ 2 + Cf) * Cl ^ 2 * (2 * n)
  have hn : 0 ≤ n := by positivity
  have hNh0 : 0 ≤ Nh := zero_le_one.trans hNh
  refine ⟨N, by positivity, ?_⟩
  intro W S D hD hw
  choose Wχ Sχ Dχ hWχ hDχ hDweak hWs _hSs _hDs hnorm heq using hlocal W S D hD hw
  choose V hVn hVeq hDveq using hlift ν Wχ Dχ hDweak hWs
  choose F hFn heqN using hforce Wχ Sχ Dχ heq
  dsimp only [ν] at hVeq hDveq
  obtain ⟨Hess, Dt, hbound, hHess, _⟩ := hsecond V F
    (by simpa only [hVeq, hDveq] using heqN)
  refine ⟨Hess, ?_, ?_⟩
  · let B := ‖S‖ + ‖W‖ + ∑ i, ‖D i‖
    let Bχ := ‖Wχ‖ + (∑ i, ‖Dχ i‖) + ‖Sχ‖
    have hB0 : 0 ≤ B := by positivity
    have hBχ0 : 0 ≤ Bχ := by positivity
    have hd0 : 0 ≤ ∑ i, ‖Dχ i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hv : ‖V‖ ≤ Cv * Bχ := hVn.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg Sχ)) hCv)
    have hv2 := pow_le_pow_left₀ (norm_nonneg V) hv 2
    have hsw : ‖Sχ‖ + ‖Wχ‖ ≤ Bχ := by dsimp only [Bχ]; linarith only [hd0]
    have hsw2 := pow_le_pow_left₀ (add_nonneg (norm_nonneg Sχ) (norm_nonneg Wχ)) hsw 2
    have hFsum : ‖Sχ‖ ^ 2 + ‖Wχ‖ ^ 2 ≤ Bχ ^ 2 := by
      nlinarith only [hsw2, mul_nonneg (norm_nonneg Sχ) (norm_nonneg Wχ)]
    have hf2 := hFn.trans (mul_le_mul_of_nonneg_left hFsum hCf)
    have hVF : ‖V‖ ^ 2 + ‖F‖ ^ 2 ≤ (Cv ^ 2 + Cf) * Bχ ^ 2 := by
      nlinarith only [hv2, hf2]
    have hχ2 := pow_le_pow_left₀ hBχ0 hnorm 2
    have hsq := square_sum_with_scalar_le (‖S‖ + ‖W‖) (fun i => ‖D i‖)
    have hB2 : B ^ 2 ≤ (2 * n) * (‖S‖ ^ 2 + ‖W‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) := by
      have hsquares : 0 ≤ ∑ i, ‖D i‖ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      have hscalar : (‖S‖ + ‖W‖) ^ 2 ≤ 2 * (‖S‖ ^ 2 + ‖W‖ ^ 2) := by
        nlinarith only [sq_nonneg (‖S‖ - ‖W‖)]
      have htmp := mul_le_mul_of_nonneg_left hscalar hn
      dsimp only [B, n] at *
      nlinarith only [hsq, htmp, mul_nonneg hn hsquares]
    have hVF' := hVF.trans (mul_le_mul_of_nonneg_left hχ2 (by positivity))
    have hscale := mul_le_mul_of_nonneg_left hB2
      (show 0 ≤ (Cv ^ 2 + Cf) * Cl ^ 2 by positivity)
    have hVF'' : ‖V‖ ^ 2 + ‖F‖ ^ 2 ≤
        (Cv ^ 2 + Cf) * Cl ^ 2 * (2 * n) *
          (‖S‖ ^ 2 + ‖W‖ ^ 2 + ∑ i, ‖D i‖ ^ 2) := by
      nlinarith only [hVF', hscale]
    have hh := mul_le_mul_of_nonneg_left hVF'' hNh0
    dsimp only [N]
    nlinarith only [hbound, hh, sq_nonneg ‖Dt‖]
  · intro i j
    have ht : ν₀ ≤ ν := Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl
    have hx : volume.restrict O₀ ≤ volume.restrict O :=
      Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl
    have hh : ∀ᵐ t ∂ν₀, DeGiorgi.HasWeakPartialDeriv j
        (fun y => Hess i j (t, y)) (fun y => Dχ i (t, y)) O₀ := by
      simpa only [hDveq] using hHess i j
    filter_upwards [hh, ae_mono ht (Measure.ae_ae_of_ae_prod (hDχ i)),
      ae_restrict_mem measurableSet_Icc] with t hh hd htc
    apply hh.congr_ae _ EventuallyEq.rfl
    filter_upwards [ae_mono hx hd, ae_restrict_mem hO₀.measurableSet] with y hyd hy
    rw [hyd, (hχone (t, y) ⟨htc, hy⟩).1, (hχone (t, y) ⟨htc, hy⟩).2]
    simp

open private native_chart_coefficients coefficient_jet_bounded_on_cylinder
  fderiv_spatial_eq_joint spacetime_interior_cutoff weighted_time_packet
  product_spatial_derivative_ae smallerLp smallerLp_coeFn smallerLp_norm
  weighted_chart_equation_restrict inner_product_measure
  product_weak_derivative_of_slice product_weak_derivative_congr from
  RicciFlow.Analysis.Sobolev.ScalarWeakBoundaryJetBootstrap

/-- Actual smooth metric coefficients give weighted interior regularity in either time direction. -/
theorem native_metric_weighted_interior_regularity
    (g : ℝ → SmoothRiemannianMetric I M) (T : RealTimeInterval)
    (hg : MetricFamilySmoothOn T g) (a b c d : ℝ)
    (hac : a < c) (hcd : c < d) (hdb : d < b) (hKT : Icc a b ⊆ T.regular)
    (α : M) (O O₀ : Set Eucl) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hOs : closure O ⊆ Chart.chartTargetEuclid (I := I) α)
    (hO₀ : IsOpen O₀) (hO₀O : closure O₀ ⊆ O) :
    nativeMetricWeightedInteriorRegularityContract g a b c d α O O₀ := by
  classical
  unfold nativeMetricWeightedInteriorRegularityContract
  intro μ μ₀ ρ A
  have hle : μ₀ ≤ μ := Measure.prod_mono
    (Measure.restrict_mono (Icc_subset_Icc hac.le hdb.le) le_rfl)
    (Measure.restrict_mono (subset_closure.trans hO₀O) le_rfl)
  have hab : a < b := hac.trans (hcd.trans hdb)
  have hO₀c : IsCompact (closure O₀) :=
    hOc.of_isClosed_subset isClosed_closure (hO₀O.trans subset_closure)
  let Γ := T.regular ×ˢ Chart.chartTargetEuclid (I := I) α
  obtain ⟨hΓ, hρ, hA, hne⟩ := native_chart_coefficients hg α
  have hclosed : Icc a b ×ˢ closure O ⊆ Γ := prod_mono hKT hOs
  have hopen : Ioo a b ×ˢ O ⊆ Γ :=
    (Set.prod_mono Ioo_subset_Icc_self subset_closure).trans hclosed
  have hrinv : MemLp (fun p => (ρ p)⁻¹) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed (hρ.inv hne) []
  have hrt : MemLp (fun p => fderiv ℝ ρ p (1, 0)) ∞ μ :=
    coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed hρ [none]
  have hAb (i j) : MemLp (A i j) ∞ μ := coefficient_jet_bounded_on_cylinder
    hO.measurableSet hOc hΓ hclosed (hA i j) []
  have hDA (i j) : MemLp
      (fun p => fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1)) ∞ μ := by
    have hh := coefficient_jet_bounded_on_cylinder hO.measurableSet hOc hΓ hclosed
      (hA i j) [some j]
    apply hh.ae_eq
    filter_upwards [(Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod hO.measurableSet)).mpr
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          filter_upwards [ae_restrict_mem hO.measurableSet] with y hy
          exact ⟨ht, hy⟩)] with p hp
    exact (fderiv_spatial_eq_joint hΓ (hA i j) (hclosed ⟨hp.1, subset_closure hp.2⟩) _).symm
  choose _r _har _hrb K hK hKO χ hχ hχc hχΩ hχK _hχzero hχone using
    spacetime_interior_cutoff hac hcd hdb hO hO₀c hO₀O
  choose Nh hNh hsecond using metric_localized_hessian (g a) hg hab hac hdb
    hKT α hO hOc hOs hK hKO hO₀ hO₀O hχ hχc hχΩ hχK hχone
    (hρ.mono hopen) (fun i j => (hA i j).mono hopen) hrinv (hrinv.mul hrt)
  have hinner : Ioo c d ×ˢ O₀ ⊆ Γ :=
    (prod_mono (Ioo_subset_Ioo hac.le hdb.le) (subset_closure.trans hO₀O)).trans hopen
  have hAs (i j) : ∀ᵐ t ∂volume.restrict (Icc c d), ContDiffOn ℝ ∞
      (fun y => A i j (t, y)) O₀ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    apply (hA i j).comp (contDiffOn_const.prodMk contDiffOn_id)
    intro y hy
    exact hclosed ⟨Icc_subset_Icc hac.le hdb.le ht,
      subset_closure ((subset_closure.trans hO₀O) hy)⟩
  choose Nt hNt htime using weighted_time_packet hO₀ A (hρ.mono hinner)
    (fun p hp => hne p (hinner hp)) (hrinv.mono_measure hle)
    ((hrinv.mul hrt).mono_measure hle) (fun i j => (hAb i j).mono_measure hle)
    (fun i j => (hDA i j).mono_measure hle) hAs
  refine ⟨Nt * (1 + Nh) + Nh, by positivity, ?_⟩
  intro U S D hD hweak
  have hslice (i) := product_spatial_derivative_ae U (D i) i (hD i)
  choose Hess hHn hH using hsecond U S D hslice hweak
  have hH₀ (i j) : ∀ᵐ t ∂volume.restrict (Icc c d), DeGiorgi.HasWeakPartialDeriv j
      (fun y => Hess i j (t, y)) (fun y => smallerLp hle (D i) (t, y)) O₀ := by
    filter_upwards [hH i j, Measure.ae_ae_of_ae_prod (smallerLp_coeFn hle (D i))]
      with t ht he
    exact ht.congr_ae (EventuallyEq.symm he) EventuallyEq.rfl
  have heq := weighted_chart_equation_restrict hle
    (inner_product_measure (Icc_subset_Icc hac.le hdb.le) (subset_closure.trans hO₀O))
    (prod_mono (Ioo_subset_Ioo hac.le hdb.le) (subset_closure.trans hO₀O))
    (prod_mono Ioo_subset_Icc_self Subset.rfl) ρ A U S D hweak
  choose Dt hTn hT hTf using htime (smallerLp hle U) (smallerLp hle S)
    (fun i => smallerLp hle (D i)) Hess hH₀ heq
  have hTraw := product_weak_derivative_congr hT (smallerLp_coeFn hle U) EventuallyEq.rfl
  have hformula : Dt =ᵐ[μ₀] fun p => (ρ p)⁻¹ *
      (∑ i, ∑ j, (A i j p * Hess i j p +
        fderiv ℝ (fun x => A i j (p.1, x)) p.2 (EuclideanSpace.single j 1) * D i p)) +
          (ρ p)⁻¹ * S p - ((ρ p)⁻¹ * fderiv ℝ ρ p (1, 0)) * U p := by
    filter_upwards [hTf, smallerLp_coeFn hle S, smallerLp_coeFn hle U,
      ae_all_iff.mpr (fun i => smallerLp_coeFn hle (D i))] with p hp hs hu hd
    simpa only [hu, hs, hd] using hp
  refine ⟨Hess, Dt, ?_, fun i j => product_weak_derivative_congr
    (product_weak_derivative_of_slice j (hH₀ i j))
    (smallerLp_coeFn hle (D i)) EventuallyEq.rfl, hTraw, hformula⟩
  let Z := ‖S‖ ^ 2 + ‖U‖ ^ 2 + ∑ i, ‖D i‖ ^ 2
  have hrest : ‖smallerLp hle U‖ ^ 2 + ‖smallerLp hle S‖ ^ 2 +
      (∑ i, ‖smallerLp hle (D i)‖ ^ 2) ≤ Z := by
    have hu := pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle U) 2
    have hs := pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle S) 2
    have hd := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (smallerLp_norm hle (D i)) 2)
    dsimp only [Z]
    linarith only [hu, hs, hd]
  have hTbound : ‖Dt‖ ^ 2 ≤ (Nt * (1 + Nh)) * Z := by
    calc
      _ ≤ Nt * (‖smallerLp hle U‖ ^ 2 + ‖smallerLp hle S‖ ^ 2 +
          (∑ i, ‖smallerLp hle (D i)‖ ^ 2) + ∑ i, ∑ j, ‖Hess i j‖ ^ 2) := hTn
      _ ≤ Nt * (Z + Nh * Z) :=
        mul_le_mul_of_nonneg_left (add_le_add hrest hHn) hNt
      _ = _ := by ring
  exact (add_le_add hTbound hHn).trans_eq (by ring)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
