/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.AlmostEuclideanSplittingDimensionOnly
import RicciFlow.Bamler.Structure.SelfsimilarScaling
import RicciFlow.Bamler.Structure.WeakSplittingScaling
import RicciFlow.Analysis.Heat.Evolving.KernelScaling
import RicciFlow.Analysis.Heat.Evolving.KernelProbabilityScaling
import RicciFlow.Analysis.Heat.Evolving.KernelScalingInverse

/-! # Arbitrary-scale dimension-only splitting from original mixed-time pole data

The actual flow, kernel and coordinates are transported through unit scale,
using the dimension-only pole gap and separation distance.
The primary theorem includes the stronger k=n endpoint; the separate strict
corollary preserves the source's k<n range. Every positive target tolerance is
allowed, with actual inverse coordinate transport before monotonicity.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.Bamler.Structure

private theorem mixed_probability_wasserstein_rescaled
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hc : 0 < c) (t₀ w : ℝ)
    (hK' : IsEvolvingHeatKernel (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) (rescaledKernel (Module.finrank ℝ E) K c t₀))
    {s₁ s₂ T₁ T₂ : ℝ} (has₁ : a ≤ s₁) (hs₁ : s₁ ≤ T₁) (h₁b : T₁ ≤ b)
    (has₂ : a ≤ s₂) (hs₂ : s₂ ≤ T₂) (h₂b : T₂ ≤ b) (p₁ p₂ : M) :
    riemannianWassersteinOne (rescaledMetricFamily g c hc t₀ (c * (w - t₀)))
      (conjugateKernelProbability (rescaledMetricFamily g c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) hK'
        (mul_le_mul_of_nonneg_left (sub_le_sub_right has₁ t₀) hc.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hs₁ t₀) hc.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right h₁b t₀) hc.le) p₁)
      (conjugateKernelProbability (rescaledMetricFamily g c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) hK'
        (mul_le_mul_of_nonneg_left (sub_le_sub_right has₂ t₀) hc.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right hs₂ t₀) hc.le)
        (mul_le_mul_of_nonneg_left (sub_le_sub_right h₂b t₀) hc.le) p₂) =
      ENNReal.ofReal (Real.sqrt c) * riemannianWassersteinOne (g w)
        (conjugateKernelProbability g K hK has₁ hs₁ h₁b p₁)
        (conjugateKernelProbability g K hK has₂ hs₂ h₂b p₂) := by
  rw [conjugateKernelProbability_rescaled hK hc t₀ hK' has₁ hs₁ h₁b p₁,
    conjugateKernelProbability_rescaled hK hc t₀ hK' has₂ hs₂ h₂b p₂]
  have ht : t₀ + c * (w - t₀) / c = w := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  dsimp only [rescaledMetricFamily]
  rw [ht, riemannianWassersteinOne_scaleMetric]

/-- Dimension-only mixed-time pole data produce an actual weak splitting map at
any positive radius and tolerance. This primary engine includes the stronger
k=n endpoint; its strict corollary below has the printed source range. -/
theorem exists_weakSplittingMap_of_dimensionOnly_separated_selfsimilar_poles_at_scale
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ r Y D ε ℓ β D₀ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι) (k : ℕ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ r (p i))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart (U i₀) δ r) (hUb : ∀ i, U i ≤ b)
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hk : k ≤ Module.finrank ℝ E)
    (horder : ∀ i, U i₀ ≤ U i)
    (hβ : β ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E))
    (hgap : ∀ i, U i - U i₀ ≤ β * (ℓ * r) ^ 2)
    (hDsep : potentialSeparationDimensionOnlyDistance (Module.finrank ℝ E) ≤ D₀)
    (hcard : potentialSplittingCardinalityThreshold (Module.finrank ℝ E) Y D *
      (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ))
    (hsmall : δ ≤ potentialSplittingDimensionOnlySelfsimilarThreshold (Module.finrank ℝ E) Y D ε ℓ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - r ^ 2) (U i) (p i)) :
    let hav : a ≤ U i₀ - 10 * r ^ 2 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_right _ _)).trans
        (min_le_left _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
      norm_num at hinv
      have hm := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
      have hh : a ≤ U i₀ - δ⁻¹ * r ^ 2 := ha
      linarith only [hh, hm]
    let haw : a ≤ U i₀ - r ^ 2 := hav.trans (by nlinarith only [sq_nonneg r])
    let hwT : U i₀ - r ^ 2 ≤ U i₀ := sub_le_self _ (sq_nonneg r)
    let hvT : U i₀ - 10 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    (∀ i, (riemannianWassersteinOne (S.base.metric (U i₀ - r ^ 2))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans (horder i)) (hUb i) (p i))
      (conjugateKernelProbability S.base.metric K hK hav hvT (hUb i₀) (p i₀))).toReal ≤ D * r) →
    let havℓ : a ≤ U i₀ - 2 * ℓ ^ 2 * r ^ 2 := by
      have hh : ℓ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hℓ.1.le hℓ.2 2
      have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
      exact hav.trans (by nlinarith only [hm, sq_nonneg r])
    let hvℓT : U i₀ - 2 * ℓ ^ 2 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    Pairwise (fun i j => D₀ * ℓ * r ≤
      (riemannianWassersteinOne (S.base.metric (U i₀ - 2 * ℓ ^ 2 * r ^ 2))
        (conjugateKernelProbability S.base.metric K hK havℓ
          (hvℓT.trans (horder i)) (hUb i) (p i))
        (conjugateKernelProbability S.base.metric K hK havℓ
          (hvℓT.trans (horder j)) (hUb j) (p j))).toReal) →
    ∃ y : Fin (k + 1) → ℝ → M → ℝ,
      IsWeakSplittingMap S.base.metric K (U i₀) ε r (p i₀) y := by
  dsimp only
  intro hD hseparation
  let T := U i₀
  have hr := (h i₀).radius_pos
  have hδ := (h i₀).epsilon_pos
  have hs : splittingStart T δ r < T :=
    sub_lt_self _ (mul_pos (inv_pos.mpr hδ) (sq_pos_of_pos hr))
  have hab : a < b := (ha.trans_lt hs).trans_le (hUb i₀)
  have hT : T ∈ J.carrier := (h i₀).time_domain ⟨hs.le, le_rfl⟩
  have hai (i : ι) : a ≤ splittingStart (U i) δ r :=
    ha.trans (sub_le_sub_right (horder i) (δ⁻¹ * r ^ 2))
  let c : ℝ := r⁻¹ ^ 2
  have hc : 0 < c := pow_pos (inv_pos.mpr hr) 2
  have hscale : Real.sqrt c * r = 1 := by
    dsimp only [c]
    rw [Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  have hcR : c * r ^ 2 = 1 := by
    dsimp only [c]
    field_simp [hr.ne']
  let S' := parabolicSolution S T c hc hT
  let K' := rescaledKernel (Module.finrank ℝ E) K c T
  let U' := fun i => c * (U i - T)
  have hS' : IsSolutionOn S' := parabolicSolution_isSolutionOn S hS T c hc hT
  have hK' : IsEvolvingHeatKernel S'.base.metric (c * (a - T)) (c * (b - T)) K' :=
    hK.rescaled hab hg hc T
  have hg' : MetricFamilyLocallySmoothOn S'.base.metric (c * (a - T)) (c * (b - T)) :=
    hg.rescaled hc T
  have hflow' : Ioo (c * (a - T)) (c * (b - T)) ⊆
      (parabolicInterval J T c hT).regular := by
    intro t ht
    change T + t / c ∈ J.regular
    apply hflow
    have hl := div_lt_div_of_pos_right ht.1 hc
    have hu := div_lt_div_of_pos_right ht.2 hc
    rw [mul_div_cancel_left₀ _ hc.ne'] at hl hu
    constructor <;> linarith only [hl, hu]
  have hcarrier' : Icc (c * (a - T)) (c * (b - T)) ⊆
      (parabolicInterval J T c hT).carrier := by
    intro t ht
    change T + t / c ∈ J.carrier
    apply hcarrier
    have hl := div_le_div_of_nonneg_right ht.1 hc.le
    have hu := div_le_div_of_nonneg_right ht.2 hc.le
    rw [mul_div_cancel_left₀ _ hc.ne'] at hl hu
    constructor <;> linarith only [hl, hu]
  have h' (i : ι) : IsAlmostSelfsimilar S' K' (U' i) δ 1 (p i) := by
    simpa only [hscale] using (h i).rescaled hK (hai i) (hUb i) hc T hT
  have ha' : c * (a - T) ≤ splittingStart (U' i₀) δ 1 := by
    have hh := splittingStart_rescaled hc T T δ r
    rw [hscale] at hh
    change c * (a - T) ≤ splittingStart (c * (T - T)) δ 1
    rw [hh]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ha T) hc.le
  have hUb' (i : ι) : U' i ≤ c * (b - T) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (hUb i) T) hc.le
  have horder' (i : ι) : U' i₀ ≤ U' i :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (horder i) T) hc.le
  have hgap' (i : ι) : U' i - U' i₀ ≤
      almostStaticFluctuationPoleGap (Module.finrank ℝ E) * ℓ ^ 2 := by
    change c * (U i - T) - c * (T - T) ≤ _
    simp only [sub_self, mul_zero, sub_zero]
    calc
      c * (U i - T) ≤ c * (β * (ℓ * r) ^ 2) :=
        mul_le_mul_of_nonneg_left (hgap i) hc.le
      _ = β * ℓ ^ 2 := by
        calc
          _ = β * ℓ ^ 2 * (c * r ^ 2) := by ring
          _ = _ := by rw [hcR, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hβ (sq_nonneg ℓ)
  have hanchor' (i : ι) : -Y ≤ pointedNashEntropy S'.base.metric K'
      (U' i - 1) (U' i) (p i) := by
    have hi := (one_le_inv₀ hδ).mpr (h i₀).epsilon_lt_one.le
    have hm := mul_le_mul_of_nonneg_right hi (sq_nonneg r)
    have has := hai i
    dsimp only [splittingStart] at has
    have har : a ≤ U i - r ^ 2 := by linarith only [has, hm]
    have ht : U' i - 1 = c * (U i - r ^ 2 - T) := by
      change c * (U i - T) - 1 = _
      rw [← hcR]
      ring
    change -Y ≤ pointedNashEntropy (rescaledMetricFamily S.base.metric c hc T) K'
      (U' i - 1) (U' i) (p i)
    rw [ht, pointedNashEntropy_rescaled hK har
      (sub_lt_self _ (sq_pos_of_pos hr)) (hUb i) hc T]
    exact hanchor i
  have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_right _ _)).trans
    (min_le_left _ _)).trans (min_le_left _ _)
  have hinv := inv_anti₀ hδ hδ10
  norm_num at hinv
  have hav : a ≤ T - 10 * r ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
    change a ≤ T - δ⁻¹ * r ^ 2 at ha
    linarith only [ha, hm]
  have haw : a ≤ T - r ^ 2 := hav.trans (by nlinarith only [sq_nonneg r])
  have hwT : T - r ^ 2 ≤ T := sub_le_self _ (sq_nonneg r)
  have hvT : T - 10 * r ^ 2 ≤ T := sub_le_self _ (by positivity)
  have havℓ : a ≤ T - 2 * ℓ ^ 2 * r ^ 2 := by
    have hh : ℓ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hℓ.1.le hℓ.2 2
    have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
    exact hav.trans (by nlinarith only [hm, sq_nonneg r])
  have hvℓT : T - 2 * ℓ ^ 2 * r ^ 2 ≤ T := sub_le_self _ (by positivity)
  have ht1 : c * (T - r ^ 2 - T) = U' i₀ - 1 := by
    change _ = c * (T - T) - 1
    rw [← hcR]
    ring
  have ht10 : c * (T - 10 * r ^ 2 - T) = U' i₀ - 10 := by
    change _ = c * (T - T) - 10
    calc
      _ = c * (T - T) - 10 * (c * r ^ 2) := by ring
      _ = _ := by rw [hcR, mul_one]
  have htℓ : c * (T - 2 * ℓ ^ 2 * r ^ 2 - T) = U' i₀ - 2 * ℓ ^ 2 := by
    change _ = c * (T - T) - 2 * ℓ ^ 2
    calc
      _ = c * (T - T) - 2 * ℓ ^ 2 * (c * r ^ 2) := by ring
      _ = _ := by rw [hcR, mul_one]
  let θ := min ε (1 / 2)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hε (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  have hsmall' : δ ≤ potentialSplittingDimensionOnlySelfsimilarThreshold
      (Module.finrank ℝ E) Y D θ ℓ := by
    simpa only [potentialSplittingDimensionOnlySelfsimilarThreshold, θ, min_assoc, min_self]
      using hsmall
  have hunit : ∃ y : Fin (k + 1) → ℝ → M → ℝ,
      IsWeakSplittingMap S'.base.metric K' (U' i₀) θ 1 (p i₀) y := by
    apply exists_weakSplittingMap_of_dimensionOnly_separated_selfsimilar_poles U' p i₀ k h'
      hS' hK' hg' hflow' hcarrier' ha' hUb' hθ.1 hℓ hk horder' hgap'
      hDsep hcard hsmall' hanchor'
    · intro i
      let μ := conjugateKernelProbability S.base.metric K hK haw
        (hwT.trans (horder i)) (hUb i) (p i)
      let ν := conjugateKernelProbability S.base.metric K hK hav hvT (hUb i₀) (p i₀)
      have hfinite : riemannianWassersteinOne (S.base.metric (T - r ^ 2)) μ ν ≠ ⊤ :=
        riemannianWassersteinOne_ne_top _ _ _
      have hDext : riemannianWassersteinOne (S.base.metric (T - r ^ 2)) μ ν ≤
          ENNReal.ofReal (D * r) := by
        rw [← ENNReal.ofReal_toReal hfinite]
        exact ENNReal.ofReal_le_ofReal (hD i)
      have hDn : 0 ≤ D := (mul_nonneg_iff_of_pos_right hr).mp
        (ENNReal.toReal_nonneg.trans (hD i))
      have hW := mixed_probability_wasserstein_rescaled hK hc T (T - r ^ 2) hK'
        haw (hwT.trans (horder i)) (hUb i) hav hvT (hUb i₀) (p i) (p i₀)
      have hscaled := mul_le_mul' (le_refl (ENNReal.ofReal (Real.sqrt c))) hDext
      have hcost : ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (D * r) =
          ENNReal.ofReal D := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        calc
          Real.sqrt c * (D * r) = D * (Real.sqrt c * r) := by ring
          _ = D := by rw [hscale, mul_one]
      rw [hcost] at hscaled
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hscaled
      rw [ENNReal.toReal_ofReal hDn] at hh
      have hresult := (congrArg ENNReal.toReal hW).le.trans hh
      simp only [conjugateKernelProbability, ht1, ht10] at hresult
      dsimp only [S', K', U', parabolicSolution, parabolicFamily, parabolicTime,
        rescaledMetricFamily, conjugateKernelProbability] at hresult ⊢
      exact hresult
    · intro i j hij
      let μ := conjugateKernelProbability S.base.metric K hK havℓ
        (hvℓT.trans (horder i)) (hUb i) (p i)
      let ν := conjugateKernelProbability S.base.metric K hK havℓ
        (hvℓT.trans (horder j)) (hUb j) (p j)
      have hfinite : riemannianWassersteinOne
          (S.base.metric (T - 2 * ℓ ^ 2 * r ^ 2)) μ ν ≠ ⊤ :=
        riemannianWassersteinOne_ne_top _ _ _
      have hsext : ENNReal.ofReal (D₀ * ℓ * r) ≤
          riemannianWassersteinOne (S.base.metric (T - 2 * ℓ ^ 2 * r ^ 2)) μ ν := by
        rw [← ENNReal.ofReal_toReal hfinite]
        exact ENNReal.ofReal_le_ofReal (hseparation hij)
      have hscaled := mul_le_mul' (le_refl (ENNReal.ofReal (Real.sqrt c))) hsext
      have hcost : ENNReal.ofReal (Real.sqrt c) * ENNReal.ofReal (D₀ * ℓ * r) =
          ENNReal.ofReal (D₀ * ℓ) := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        calc
          Real.sqrt c * (D₀ * ℓ * r) = (D₀ * ℓ) * (Real.sqrt c * r) := by ring
          _ = _ := by rw [hscale, mul_one]
      rw [hcost] at hscaled
      have hD₀ : 0 ≤ D₀ := ((potentialSeparationDimensionOnlyDistance_pos
        (Module.finrank ℝ E)).trans_le hDsep).le
      have hh := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hscaled
      rw [ENNReal.toReal_ofReal (mul_nonneg hD₀ hℓ.1.le)] at hh
      have hW := conjugateKernel_wassersteinOne_rescaled hK hc T hK'
        havℓ (hvℓT.trans (horder i)) (hUb i) (hvℓT.trans (horder j)) (hUb j) (p i) (p j)
      have hresult := hh.trans (congrArg ENNReal.toReal hW).symm.le
      simp only [conjugateKernelProbability, htℓ] at hresult
      dsimp only [S', K', U', parabolicSolution, parabolicFamily, parabolicTime,
        rescaledMetricFamily, conjugateKernelProbability] at hresult ⊢
      exact hresult
  obtain ⟨y', hy'⟩ := hunit
  let y := rescaledSplittingCoordinates c⁻¹ (-c * T) y'
  have htime : c⁻¹ * (U' i₀ - -c * T) = T := by
    change c⁻¹ * (c * (T - T) - -c * T) = T
    field_simp [hc.ne']
    ring
  have hrback : Real.sqrt c⁻¹ * 1 = r := by
    rw [mul_one, Real.sqrt_inv]
    dsimp only [c]
    rw [Real.sqrt_sq (inv_nonneg.mpr hr.le), inv_inv]
  have hy : IsWeakSplittingMap S.base.metric K T θ r (p i₀) y := by
    have hh := hy'.rescaled (inv_pos.mpr hc) (-c * T) hθ (by norm_num)
    change IsWeakSplittingMap
      (rescaledMetricFamily (rescaledMetricFamily S.base.metric c hc T)
        c⁻¹ (inv_pos.mpr hc) (-c * T))
      (rescaledKernel (Module.finrank ℝ E) K' c⁻¹ (-c * T))
      (c⁻¹ * (U' i₀ - -c * T)) θ (Real.sqrt c⁻¹ * 1) (p i₀) y at hh
    simpa only [K', rescaledMetricFamily_inverse S.base.metric hc T,
      rescaledKernel_inverse (Module.finrank ℝ E) K hc T, htime, hrback] using hh
  exact ⟨y, hy.mono hθ.1 (min_le_left _ _)⟩

/-- The strict k<n source range, with positive dimension derived from k<n. -/
theorem exists_weakSplittingMap_of_dimensionOnly_separated_selfsimilar_poles_at_scale_of_lt_finrank
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ r Y D ε ℓ β D₀ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι) (k : ℕ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ r (p i))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart (U i₀) δ r) (hUb : ∀ i, U i ≤ b)
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hk : k < Module.finrank ℝ E)
    (horder : ∀ i, U i₀ ≤ U i)
    (hβ : β ≤ almostStaticFluctuationPoleGap (Module.finrank ℝ E))
    (hgap : ∀ i, U i - U i₀ ≤ β * (ℓ * r) ^ 2)
    (hDsep : potentialSeparationDimensionOnlyDistance (Module.finrank ℝ E) ≤ D₀)
    (hcard : potentialSplittingCardinalityThreshold (Module.finrank ℝ E) Y D *
      (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ))
    (hsmall : δ ≤ potentialSplittingDimensionOnlySelfsimilarThreshold (Module.finrank ℝ E) Y D ε ℓ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - r ^ 2) (U i) (p i)) :
    let hav : a ≤ U i₀ - 10 * r ^ 2 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_right _ _)).trans
        (min_le_left _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
      norm_num at hinv
      have hm := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
      have hh : a ≤ U i₀ - δ⁻¹ * r ^ 2 := ha
      linarith only [hh, hm]
    let haw : a ≤ U i₀ - r ^ 2 := hav.trans (by nlinarith only [sq_nonneg r])
    let hwT : U i₀ - r ^ 2 ≤ U i₀ := sub_le_self _ (sq_nonneg r)
    let hvT : U i₀ - 10 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    (∀ i, (riemannianWassersteinOne (S.base.metric (U i₀ - r ^ 2))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans (horder i)) (hUb i) (p i))
      (conjugateKernelProbability S.base.metric K hK hav hvT (hUb i₀) (p i₀))).toReal ≤ D * r) →
    let havℓ : a ≤ U i₀ - 2 * ℓ ^ 2 * r ^ 2 := by
      have hh : ℓ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hℓ.1.le hℓ.2 2
      have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
      exact hav.trans (by nlinarith only [hm, sq_nonneg r])
    let hvℓT : U i₀ - 2 * ℓ ^ 2 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    Pairwise (fun i j => D₀ * ℓ * r ≤
      (riemannianWassersteinOne (S.base.metric (U i₀ - 2 * ℓ ^ 2 * r ^ 2))
        (conjugateKernelProbability S.base.metric K hK havℓ
          (hvℓT.trans (horder i)) (hUb i) (p i))
        (conjugateKernelProbability S.base.metric K hK havℓ
          (hvℓT.trans (horder j)) (hUb j) (p j))).toReal) →
    ∃ y : Fin (k + 1) → ℝ → M → ℝ,
      IsWeakSplittingMap S.base.metric K (U i₀) ε r (p i₀) y := by
  let : NeZero (Module.finrank ℝ E) :=
    ⟨Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le k) hk)⟩
  exact exists_weakSplittingMap_of_dimensionOnly_separated_selfsimilar_poles_at_scale U p i₀ k h
    hS hK hg hflow hcarrier ha hUb hε hℓ hk.le horder hβ hgap hDsep hcard hsmall hanchor

end RicciFlow.Bamler.Structure
