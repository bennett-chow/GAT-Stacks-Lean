/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedUnitSourceScaling
import RicciFlow.Bamler.Structure.SplittingLinearActionHeat
import RicciFlow.Bamler.Structure.SplittingGramPositivity
import RicciFlow.Analysis.Heat.Evolving.GradientGram
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling
import RicciFlow.Analysis.Matrix.LowerTriangularGramNormalizer
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # Unit-scale data of the actual original row rescaled at a retained pole

For a retained pole `(q, t)` of an actual closed row and a physical radius
`r > 0`, take `c` with `c * r ^ 2 = 1` (that is, `c = r⁻²`), the metric
`rescaledMetricFamily g c hc t`, the literal rescaled kernel and the coordinates
`rescaledSplittingCoordinates c t y`. This file supplies the unit-scale
hypotheses used by the unit estimates
`one_coordinate_gram_error_le_actual_wedge_evolution` and
`transformation_uniform_mixed_gradient_smallness`:

* the rescaled solution `parabolicSolution`, its Ricci-flow law
  (`parabolicSolution_isSolutionOn`), the unit kernel and local smoothness on
  `[-(b⁻¹), 0]`, and the unit regular/carrier windows;
* smoothness and the heat equation of rescaled matrix-transformed coordinates on
  the unit band `[-(ε⁻¹), -ε]`;
* the exact identities between the physical transformed Gram error / averaged
  Gram and their unit band integrals, together with the unit normalization
  coming from a positive lower Gram normalizer;
* unit-scale transport of strong splitting maps (physical radius `r'` becomes
  `r' / r`), from `IsStrongSplittingMap.rescaled`.

Existing ingredients: `IsEvolvingHeatKernel.rescaled`,
`MetricFamilyLocallySmoothOn.rescaled`, `IsEvolvingHeatKernel.restrict`,
`rescaledSplittingCoordinates_smooth`, `splittingLinearAction_smooth_heatWithin`,
`conjugateKernelMeasure_rescaled`, `IsStrongSplittingMap.rescaled`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Parabolic RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Bamler.Structure

/-- With `c * r ^ 2 = 1` and `r > 0`, `c = r⁻²`. -/
theorem unitScale_eq_inv_sq {c r : ℝ} (hcr : c * r ^ 2 = 1) : c = r⁻¹ ^ 2 := by
  rw [inv_pow, ← inv_eq_of_mul_eq_one_right hcr, inv_inv]

/-- With `c * r ^ 2 = 1`, multiplying a radius by `sqrt c` divides it by `r`. -/
theorem sqrt_unitScale_mul {c r : ℝ} (hr : 0 < r) (hcr : c * r ^ 2 = 1) (r' : ℝ) :
    Real.sqrt c * r' = r' / r := by
  rw [unitScale_eq_inv_sq hcr, Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_mul_eq_div]

/-- The rescaled physical splitting band at the rescaling center is the unit band. -/
theorem unit_splitting_band_eq {c r : ℝ} (hr : 0 < r) (hcr : c * r ^ 2 = 1) (t ε : ℝ) :
    Icc (splittingStart (c * (t - t)) ε (Real.sqrt c * r))
      (splittingEnd (c * (t - t)) ε (Real.sqrt c * r)) = Icc (-(ε⁻¹)) (-ε) := by
  rw [sqrt_unitScale_mul hr hcr, div_self hr.ne']
  simp only [splittingStart, splittingEnd, sub_self, mul_zero, one_pow, mul_one, zero_sub]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The closed-band heat equation transports to the rescaled coordinates on the
rescaled band, including one-sided endpoint derivatives. -/
theorem rescaledSplittingCoordinates_heat
    (g : ℝ → SmoothRiemannianMetric I M) {T ε r c : ℝ} (hc : 0 < c) (t₀ : ℝ)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ))
    (hheat : ∀ i t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) → ∀ x,
      HasDerivWithinAt (fun s ↦ y i s x) (sliceLaplacian g t (y i t) x)
        (Icc (splittingStart T ε r) (splittingEnd T ε r)) t) :
    ∀ i t, t ∈ Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
        (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r)) → ∀ x,
      HasDerivWithinAt (fun s ↦ rescaledSplittingCoordinates c t₀ y i s x)
        (sliceLaplacian (rescaledMetricFamily g c hc t₀) t
          (rescaledSplittingCoordinates c t₀ y i t) x)
        (Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
          (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r))) t := by
  let A := Icc (splittingStart T ε r) (splittingEnd T ε r)
  let B := Icc (splittingStart (c * (T - t₀)) ε (Real.sqrt c * r))
    (splittingEnd (c * (T - t₀)) ε (Real.sqrt c * r))
  have hmaps : MapsTo (fun t : ℝ => t₀ + t / c) B A :=
    fun t ht => (Set.ext_iff.mp (preimage_splitting_band_rescaled hc t₀ T ε r) t).mpr ht
  have hA : UniqueDiffOn ℝ A := uniqueDiffOn_Icc (splitting_time_order hε.1 hε.2 hr).1
  have hB : UniqueDiffOn ℝ B := uniqueDiffOn_Icc
    (splitting_time_order (T := c * (T - t₀)) hε.1 hε.2
      (mul_pos (Real.sqrt_pos.mpr hc) hr)).1
  have hsmooth := rescaledSplittingCoordinates_smooth hc t₀ hy
  intro i t ht x
  have hat := hmaps ht
  have hold := hheat i (t₀ + t / c) hat x
  have hnew : DifferentiableWithinAt ℝ
      (fun s => rescaledSplittingCoordinates c t₀ y i s x) B t := by
    have hh : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ) ∞
        (fun s => rescaledSplittingCoordinates c t₀ y i s x) B :=
      (hsmooth i).comp (contMDiffOn_id.prodMk contMDiffOn_const)
        (fun _ hh => ⟨hh, mem_univ x⟩)
    exact hh.contDiffOn.differentiableOn (by simp) _ ht
  apply hnew.hasDerivWithinAt.congr_deriv
  have he := heat_residualWithin_rescaled (g (t₀ + t / c)) (y i) hc t₀
    (Real.sqrt c) t x (hB t ht) hmaps
    ((splitting_component_contMDiff (hy i) hat).of_le (by simp))
    hold.differentiableWithinAt
  have hzero : derivWithin (fun s => y i s x) A (t₀ + t / c) -
      sliceLaplacian g (t₀ + t / c) (y i (t₀ + t / c)) x = 0 := by
    rw [hold.derivWithin (hA _ hat), sub_self]
  have hh : derivWithin (fun s => rescaledSplittingCoordinates c t₀ y i s x) B t -
      sliceLaplacian (rescaledMetricFamily g c hc t₀) t
        (rescaledSplittingCoordinates c t₀ y i t) x = 0 := by
    exact he.trans ((congrArg (fun v : ℝ => (Real.sqrt c / c) * v) hzero).trans
      (mul_zero _))
  exact sub_eq_zero.mp hh

/-- Unit-band smoothness and heat equation of the rescaled matrix-transformed
coordinates, from the physical band `[t - r² / ε, t - ε r²]`. -/
theorem unitRescaled_linearAction_smooth_heat
    (g : ℝ → SmoothRiemannianMetric I M) {t ε r c : ℝ} (hc : 0 < c)
    (hcr : c * r ^ 2 = 1) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) {k : ℕ}
    (z : Fin k → ℝ → M → ℝ) (B : Matrix (Fin k) (Fin k) ℝ)
    (hz : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (z i))
      (Icc (splittingStart t ε r) (splittingEnd t ε r) ×ˢ univ))
    (hheat : ∀ i s, s ∈ Icc (splittingStart t ε r) (splittingEnd t ε r) → ∀ x,
      HasDerivWithinAt (fun s' ↦ z i s' x) (sliceLaplacian g s (z i s) x)
        (Icc (splittingStart t ε r) (splittingEnd t ε r)) s) :
    (∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (rescaledSplittingCoordinates c t (splittingLinearAction B z) i))
      (Icc (-(ε⁻¹)) (-ε) ×ˢ univ)) ∧
    (∀ i s, s ∈ Icc (-(ε⁻¹)) (-ε) → ∀ x,
      HasDerivWithinAt
        (fun s' ↦ rescaledSplittingCoordinates c t (splittingLinearAction B z) i s' x)
        (sliceLaplacian (rescaledMetricFamily g c hc t) s
          (rescaledSplittingCoordinates c t (splittingLinearAction B z) i s) x)
        (Icc (-(ε⁻¹)) (-ε)) s) := by
  obtain ⟨hAs, hAh⟩ := splittingLinearAction_smooth_heatWithin g
    (Icc (splittingStart t ε r) (splittingEnd t ε r)) k z B hz hheat
  have hband := unit_splitting_band_eq hr hcr t ε
  constructor
  · intro i
    have hh := rescaledSplittingCoordinates_smooth hc t hAs i
    rwa [hband] at hh
  · have hh := rescaledSplittingCoordinates_heat g hc t hε hr _ hAs hAh
    rwa [hband] at hh

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A fixed matrix action preserves joint smoothness on any time set. -/
theorem splittingLinearAction_contMDiffOn {J : Set ℝ} {k : ℕ}
    (z : Fin k → ℝ → M → ℝ) (B : Matrix (Fin k) (Fin k) ℝ)
    (hz : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (z i)) (J ×ˢ univ))
    (i : Fin k) :
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (splittingLinearAction B z i)) (J ×ˢ univ) := by
  classical
  change ContMDiffOn _ _ ∞ (fun q : ℝ × M => ∑ j, B i j * z j q.1 q.2) _
  exact _root_.contMDiffOn_finsetSum (fun j _ => (contMDiffOn_const (c := B i j)).mul (hz j))

/-- The actual gradient pairing of rescaled coordinates for the rescaled metric
equals the original pairing at the affine physical time. -/
theorem rescaled_gradient_pairing (g : ℝ → SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) {ι : Type*} (y : ι → ℝ → M → ℝ) (u : ℝ) (x : M)
    (i j : ι) (hi : MDifferentiableAt I 𝓘(ℝ) (y i (t₀ + u / c)) x)
    (hj : MDifferentiableAt I 𝓘(ℝ) (y j (t₀ + u / c)) x) :
    (rescaledMetricFamily g c hc t₀ u).inner x
        (gradientFun (rescaledMetricFamily g c hc t₀ u)
          (rescaledSplittingCoordinates c t₀ y i u) x)
        (gradientFun (rescaledMetricFamily g c hc t₀ u)
          (rescaledSplittingCoordinates c t₀ y j u) x) =
      (g (t₀ + u / c)).inner x (gradientFun (g (t₀ + u / c)) (y i (t₀ + u / c)) x)
        (gradientFun (g (t₀ + u / c)) (y j (t₀ + u / c)) x) := by
  have hgi : gradientFun (g (t₀ + u / c)) (rescaledSplittingCoordinates c t₀ y i u) x =
      Real.sqrt c • gradientFun (g (t₀ + u / c)) (y i (t₀ + u / c)) x :=
    gradientFun_const_smul _ _ hi
  have hgj : gradientFun (g (t₀ + u / c)) (rescaledSplittingCoordinates c t₀ y j u) x =
      Real.sqrt c • gradientFun (g (t₀ + u / c)) (y j (t₀ + u / c)) x :=
    gradientFun_const_smul _ _ hj
  dsimp only [rescaledMetricFamily]
  rw [gradient_pairing_scaleMetric, hgi, hgj]
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc (Real.sqrt c), ← pow_two, Real.sq_sqrt hc.le]
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Change of variables between the unit band `[-(η⁻¹), -η]` of the rescaled data
(pole time `0`) and the physical band `[t - r² / η, t - η r²]` of the original data
(pole time `t`), for any function of the actual gradient pairing. No kernel
equation is used; only slice differentiability on the physical band. -/
theorem unit_band_pairing_integral (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {t η r c : ℝ} (hc : 0 < c) (hcr : c * r ^ 2 = 1)
    (hη : η ∈ Ioo (0 : ℝ) 1) (q : M) {ι : Type*} (y : ι → ℝ → M → ℝ)
    (hy : ∀ l, ∀ u ∈ Icc (splittingStart t η r) (splittingEnd t η r),
      MDifferentiable I 𝓘(ℝ) (y l u)) (Φ : ℝ → ℝ) (i j : ι) :
    (∫ s in (-(η⁻¹))..(-η), ∫ x, Φ ((rescaledMetricFamily g c hc t s).inner x
        (gradientFun (rescaledMetricFamily g c hc t s)
          (rescaledSplittingCoordinates c t y i s) x)
        (gradientFun (rescaledMetricFamily g c hc t s)
          (rescaledSplittingCoordinates c t y j s) x))
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
        (rescaledKernel (Module.finrank ℝ E) K c t) 0 q s) =
      c * ∫ u in splittingStart t η r..splittingEnd t η r, ∫ x,
        Φ ((g u).inner x (gradientFun (g u) (y i u) x) (gradientFun (g u) (y j u) x))
        ∂conjugateKernelMeasure g K t q u := by
  have hinv : c⁻¹ = r ^ 2 := inv_eq_of_mul_eq_one_right hcr
  have hηi : η < η⁻¹ := hη.2.trans ((one_lt_inv₀ hη.1).mpr hη.2)
  let F : ℝ → ℝ := fun u => ∫ x,
    Φ ((g u).inner x (gradientFun (g u) (y i u) x) (gradientFun (g u) (y j u) x))
    ∂conjugateKernelMeasure g K t q u
  have hcongr : EqOn (fun s => ∫ x, Φ ((rescaledMetricFamily g c hc t s).inner x
        (gradientFun (rescaledMetricFamily g c hc t s)
          (rescaledSplittingCoordinates c t y i s) x)
        (gradientFun (rescaledMetricFamily g c hc t s)
          (rescaledSplittingCoordinates c t y j s) x))
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
        (rescaledKernel (Module.finrank ℝ E) K c t) 0 q s)
      (fun s => F (t + s / c)) (uIcc (-(η⁻¹)) (-η)) := by
    intro s hs
    rw [uIcc_of_le (neg_le_neg hηi.le)] at hs
    have hband : t + s / c ∈ Icc (splittingStart t η r) (splittingEnd t η r) := by
      rw [div_eq_mul_inv, hinv]
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      simp only [splittingStart, splittingEnd]
      constructor
      · nlinarith only [hs.1, hr2]
      · nlinarith only [hs.2, hr2]
    have hμ := conjugateKernelMeasure_rescaled g K hc t t (t + s / c) q
    have hback : c * (t + s / c - t) = s := by
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
    rw [hback, sub_self, mul_zero] at hμ
    dsimp only [F]
    rw [hμ]
    apply integral_congr_ae
    filter_upwards with x
    rw [rescaled_gradient_pairing g hc t y s x i j (hy i _ hband x) (hy j _ hband x)]
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_comp_add_div (f := F) hc.ne' t, smul_eq_mul]
  have e1 : t + -(η⁻¹) / c = splittingStart t η r := by
    rw [div_eq_mul_inv, hinv, splittingStart]; ring
  have e2 : t + -η / c = splittingEnd t η r := by
    rw [div_eq_mul_inv, hinv, splittingEnd]; ring
  rw [e1, e2]

/-- The physical transformed Gram error at the retained pole `(q, t)` and radius
`r` is the unit band integral of the rescaled transformed coordinates. -/
theorem transformedSplittingGramError_eq_unit (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {t η r c : ℝ} (hc : 0 < c) (hcr : c * r ^ 2 = 1)
    (hη : η ∈ Ioo (0 : ℝ) 1) (q : M) {k : ℕ} (z : Fin k → ℝ → M → ℝ)
    (B : Matrix (Fin k) (Fin k) ℝ)
    (hz : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (z i))
      (Icc (splittingStart t η r) (splittingEnd t η r) ×ˢ univ)) (i j : Fin k) :
    transformedSplittingGramError g K t η r q z B i j =
      ∫ s in (-(η⁻¹))..(-η), ∫ x, |(rescaledMetricFamily g c hc t s).inner x
        (gradientFun (rescaledMetricFamily g c hc t s)
          (rescaledSplittingCoordinates c t (splittingLinearAction B z) i s) x)
        (gradientFun (rescaledMetricFamily g c hc t s)
          (rescaledSplittingCoordinates c t (splittingLinearAction B z) j s) x) -
          (if i = j then 1 else 0)|
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
        (rescaledKernel (Module.finrank ℝ E) K c t) 0 q s := by
  have hd : ∀ l, ∀ u ∈ Icc (splittingStart t η r) (splittingEnd t η r),
      MDifferentiable I 𝓘(ℝ) (splittingLinearAction B z l u) := fun l u hu =>
    (splitting_component_contMDiff (splittingLinearAction_contMDiffOn z B hz l) hu).mdifferentiable
      (by simp)
  have h := unit_band_pairing_integral g K hc hcr hη q (splittingLinearAction B z) hd
    (fun v => |v - (if i = j then 1 else 0)|) i j
  rw [h, transformedSplittingGramError, unitScale_eq_inv_sq hcr]

/-- The physical averaged Gram at the retained pole `(q, t)` and radius `r` is
the normalized unit band integral of the rescaled coordinates. -/
theorem averagedSplittingGram_eq_unit (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {t η r c : ℝ} (hc : 0 < c) (hcr : c * r ^ 2 = 1)
    (hη : η ∈ Ioo (0 : ℝ) 1) (q : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart t η r) (splittingEnd t η r) ×ˢ univ)) (i j : Fin k) :
    averagedSplittingGram g K t η r q y i j =
      (η⁻¹ - η)⁻¹ * ∫ s in (-(η⁻¹))..(-η), ∫ x, (rescaledMetricFamily g c hc t s).inner x
        (gradientFun (rescaledMetricFamily g c hc t s)
          (rescaledSplittingCoordinates c t y i s) x)
        (gradientFun (rescaledMetricFamily g c hc t s)
          (rescaledSplittingCoordinates c t y j s) x)
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
        (rescaledKernel (Module.finrank ℝ E) K c t) 0 q s := by
  have hd : ∀ l, ∀ u ∈ Icc (splittingStart t η r) (splittingEnd t η r),
      MDifferentiable I 𝓘(ℝ) (y l u) := fun l u hu =>
    (splitting_component_contMDiff (hy l) hu).mdifferentiable (by simp)
  have h := unit_band_pairing_integral g K hc hcr hη q y hd (fun v => v) i j
  rw [h]
  change ((η⁻¹ - η) * r ^ 2)⁻¹ * _ = _
  rw [unitScale_eq_inv_sq hcr, mul_inv, inv_pow, mul_assoc]

variable [I.Boundaryless]

/-- The averaged Gram of a matrix action is the congruent matrix. -/
theorem averagedSplittingGram_linearAction
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T η r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hr : 0 < r) (has : a ≤ splittingStart T η r) (hTb : T ≤ b)
    (p : M) {k : ℕ} (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart T η r) (splittingEnd T η r) ×ˢ univ))
    (A : Matrix (Fin k) (Fin k) ℝ) :
    averagedSplittingGram g K T η r p (splittingLinearAction A y) =
      A * averagedSplittingGram g K T η r p y * A.transpose := by
  classical
  ext i j
  obtain ⟨horder, hterminal⟩ := splitting_time_order (T := T) hη.1 hη.2 hr
  have haction (i : Fin k) (t : ℝ) :
      (∑ j, A i j • y j t) = splittingLinearAction A y i t := by
    ext x
    simp [splittingLinearAction]
  have hc := integral_gradient_pairing_sum_smul hK hg has horder.le hterminal hTb p y hy
    (A i) (A j)
  simp_rw [haction] at hc
  let C : ℝ := ((η⁻¹ - η) * r ^ 2)⁻¹
  have hG (l m : Fin k) : averagedSplittingGram g K T η r p y l m =
      C * gradientGram g K T p (splittingStart T η r) (splittingEnd T η r) y l m := rfl
  change C * _ = _
  rw [hc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hG, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- A positive lower normalizer of the physical averaged Gram gives the exact
unit normalization of the rescaled transformed coordinates. -/
theorem unit_normalized_gram_of_normalizer
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b t η r c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hc : 0 < c) (hcr : c * r ^ 2 = 1) (hr : 0 < r) (hη : η ∈ Ioo (0 : ℝ) 1)
    (has : a ≤ splittingStart t η r) (htb : t ≤ b) (q : M) {k : ℕ}
    (z : Fin k → ℝ → M → ℝ)
    (hz : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry (z i))
      (Icc (splittingStart t η r) (splittingEnd t η r) ×ˢ univ))
    (B : Matrix (Fin k) (Fin k) ℝ)
    (hB : IsPositiveLowerGramNormalizer (averagedSplittingGram g K t η r q z) B)
    (i j : Fin k) :
    ((η⁻¹ - η)⁻¹ * ∫ s in (-(η⁻¹))..(-η), ∫ x, (rescaledMetricFamily g c hc t s).inner x
        (gradientFun (rescaledMetricFamily g c hc t s)
          (rescaledSplittingCoordinates c t (splittingLinearAction B z) i s) x)
        (gradientFun (rescaledMetricFamily g c hc t s)
          (rescaledSplittingCoordinates c t (splittingLinearAction B z) j s) x)
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t)
        (rescaledKernel (Module.finrank ℝ E) K c t) 0 q s) =
      if i = j then 1 else 0 := by
  rw [← averagedSplittingGram_eq_unit g K hc hcr hη q (splittingLinearAction B z)
      (splittingLinearAction_contMDiffOn z B hz) i j,
    averagedSplittingGram_linearAction hK hg hη hr has htb q z hz B, hB.2.2,
    Matrix.one_apply]

omit [I.Boundaryless] in
/-- Unit-scale transport of strong splitting: rescaling at the pole time `T` by
`c = r⁻²` sends physical radius `r'` to `r' / r` and the pole time to `0`.
This is `IsStrongSplittingMap.rescaled` with the clock and radius normalized. -/
theorem IsStrongSplittingMap.unitRescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {T ε r' : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap g K T ε r' p y)
    {c r : ℝ} (hc : 0 < c) (hr : 0 < r) (hcr : c * r ^ 2 = 1)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hr' : 0 < r') :
    IsStrongSplittingMap (rescaledMetricFamily g c hc T)
      (rescaledKernel (Module.finrank ℝ E) K c T) 0 ε (r' / r) p
      (rescaledSplittingCoordinates c T y) := by
  have h := hy.rescaled hc T hε hr'
  rwa [sub_self, mul_zero, sqrt_unitScale_mul hr hcr] at h

end RicciFlow.Bamler.Structure

namespace RicciFlow.Bamler.Structure

open DifferentialGeometry.CheegerGromovCompactness

universe u uE

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]

/-- The actual original closed row, parabolically rescaled at a retained pole time
`t` by `c = r⁻²`, satisfies every unit-scale hypothesis of the unit estimates
on `[-(b⁻¹), 0]`: the rescaled solution is a Ricci flow, the literal rescaled
original kernel is an evolving heat kernel with local metric smoothness, and the
unit window is regular and in the carrier. The physical window `[t - r² / b, t]`
is regular and lies above the supplied kernel start, and `t` is at most the
row's pole time; local metric smoothness of the supplied kernel slab is used
only to restrict the original kernel. -/
theorem ClosedUnitRicciSource.unitRescaling_contract (X : ClosedUnitRicciSource.{u} E)
    {b r t c : ℝ} (hb : 0 < b) (hr : 0 < r) (hc : 0 < c) (hcr : c * r ^ 2 = 1)
    (ht : t ∈ X.domain.carrier) (hstart : X.kernelStart ≤ t - r ^ 2 / b)
    (htime : t ≤ X.time) (hreg : Icc (t - r ^ 2 / b) t ⊆ X.domain.regular)
    (hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time) :
    IsSolutionOn (parabolicSolution X.data.S t c hc ht) ∧
      IsEvolvingHeatKernel (parabolicSolution X.data.S t c hc ht).base.metric (-(b⁻¹)) 0
        (rescaledKernel (Module.finrank ℝ E) X.kernel c t) ∧
      MetricFamilyLocallySmoothOn (parabolicSolution X.data.S t c hc ht).base.metric
        (-(b⁻¹)) 0 ∧
      Ioo (-(b⁻¹)) 0 ⊆ (parabolicInterval X.domain t c ht).regular ∧
      Icc (-(b⁻¹)) 0 ⊆ (parabolicInterval X.domain t c ht).carrier := by
  have hinv : c⁻¹ = r ^ 2 := inv_eq_of_mul_eq_one_right hcr
  have hlt : t - r ^ 2 / b < t := sub_lt_self t (div_pos (pow_pos hr 2) hb)
  have e1 : c * (t - r ^ 2 / b - t) = -(b⁻¹) := by
    rw [← hinv]
    field_simp
    ring
  have e2 : c * (t - t) = 0 := by rw [sub_self, mul_zero]
  have hsmall : MetricFamilyLocallySmoothOn X.data.S.base.metric (t - r ^ 2 / b) t :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hK : IsEvolvingHeatKernel X.data.S.base.metric (t - r ^ 2 / b) t X.kernel :=
    X.isKernel.restrict hg hstart hlt htime
  have hKr := hK.rescaled hlt hsmall hc t
  have hgr := hsmall.rescaled hc t
  rw [e1, e2] at hKr hgr
  have hunit : Icc (-(b⁻¹)) 0 ⊆ (parabolicInterval X.domain t c ht).regular := by
    intro s hs
    change t + s / c ∈ X.domain.regular
    apply hreg
    rw [div_eq_mul_inv s c, hinv]
    have hs1 : -(b⁻¹) * r ^ 2 ≤ s * r ^ 2 :=
      mul_le_mul_of_nonneg_right hs.1 (sq_nonneg r)
    have hs2 : s * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.2 (sq_nonneg r)
    have he : -(b⁻¹) * r ^ 2 = -(r ^ 2 / b) := by ring
    constructor <;> linarith only [hs1, hs2, he]
  refine ⟨parabolicSolution_isSolutionOn X.data.S X.data.isSolution t c hc ht, hKr, hgr,
    Ioo_subset_Icc_self.trans hunit, fun s hs =>
      (parabolicInterval X.domain t c ht).regular_subset (hunit hs)⟩

end RicciFlow.Bamler.Structure
