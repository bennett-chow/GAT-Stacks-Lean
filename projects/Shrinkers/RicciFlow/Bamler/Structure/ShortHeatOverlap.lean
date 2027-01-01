/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.InitialHeatOverlapUniform
import RicciFlow.Bamler.Structure.HeatOverlapParameters
import RicciFlow.Bamler.Structure.SelfsimilarSecondKernel

/-! # Retained overlap from transport and almost-selfsimilarity -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Bamler.Structure

/-- Uniform initial-overlap coefficient after choosing a valid power
exponent from the normalized terminal-gap budget. -/
def shortHeatOverlapLower (n : ℕ) (Y η A : ℝ) (D L : ℝ≥0) : ℝ :=
  let l := kernelPowerSmallExponent n (-η) L
  uniformHeatOverlapLower n Y A (kernelPowerComparisonConstant n l (-η) (Y + 1) D L L) l

theorem shortHeatOverlapLower_pos (n : ℕ) (Y η A : ℝ) (D L : ℝ≥0) :
    0 < shortHeatOverlapLower n Y η A D L := uniformHeatOverlapLower_pos _ _ _ _ _

/-- First-kernel coefficient from the original entropy anchor. -/
def shortHeatFirstKernelCoefficient (n : ℕ) (Y η : ℝ) (L : ℝ≥0) : ℝ :=
  kernelBound n (η * (1 + (L : ℝ))) * Real.exp (Y + 1)

/-- Second-kernel coefficient obtained from the transported entropy
bound. The density scale `(ηr²)^(n/2)` is kept outside this coefficient. -/
def shortHeatSecondKernelCoefficient (n : ℕ) (Y η : ℝ) (D L : ℝ≥0) : ℝ :=
  kernelBound n (η * (1 + (L : ℝ))) *
    Real.exp (nashTransportLowerBudget n (-η) (Y + 1) D L)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual initial transport gives positive heat-test overlap and uniform bounds
for both original kernels, before any time propagation or loss estimate. -/
theorem IsAlmostSelfsimilar.initial_heat_overlap_and_kernel_bounds
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ r Y η A s u w v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ η / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (haw : a ≤ w) (hw₀ : w ≤ T) (hw₁ : w ≤ T₁) (huv : u ≤ v)
    (hsub : Icc u v ⊆ Icc (splittingStart T η r) (splittingEnd T η r))
    (hσ : u - s = η * r ^ 2) (hΔ : w - u = η * r ^ 2)
    (hshort : v - s ≤ T - v) (hA : (T - u) / (u - s) ≤ A)
    (hgap₁ : η * r ^ 2 ≤ T₁ - v)
    (D L : ℝ≥0) (hL₀ : T - w ≤ L * (w - u)) (hL₁ : T₁ - w ≤ L * (w - u))
    (q : M)
    (hD : (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw₀ hTb p)
      (conjugateKernelProbability S.base.metric K hK haw hw₁ h₁b q)).toReal ≤
        D * Real.sqrt (w - u)) :
    (shortHeatOverlapLower (Module.finrank ℝ E) Y η A D L /
      ((η * r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2)) ≤
      ∫ x, selfsimilarHeatTest S.base.metric K T s p
        (pointedNashEntropy S.base.metric K (T - r ^ 2) T p) u x
          ∂conjugateKernelMeasure S.base.metric K T₁ q u) ∧
    (∀ t ∈ Icc u v, ∀ x, K p T x t ≤
      shortHeatFirstKernelCoefficient (Module.finrank ℝ E) Y η L /
        (η * r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2)) ∧
    (∀ t ∈ Icc u v, ∀ x, K q T₁ x t ≤
      shortHeatSecondKernelCoefficient (Module.finrank ℝ E) Y η D L /
        (η * r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  let n := Module.finrank ℝ E
  let d := (η * r ^ 2) ^ ((n : ℝ) / 2)
  let W := pointedNashEntropy S.base.metric K (T - r ^ 2) T p
  let V := shortHeatSecondKernelCoefficient n Y η D L
  let c := shortHeatOverlapLower n Y η A D L
  let P := fun t => ∫ x, selfsimilarHeatTest S.base.metric K T s p W t x
    ∂conjugateKernelMeasure S.base.metric K T₁ q t
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hm : 0 < η * r ^ 2 := mul_pos hη.1 hr2
  have huw : u < w := sub_pos.mp (hΔ ▸ hm)
  have hsu : s < u := sub_pos.mp (hσ ▸ hm)
  have hv₁ : v < T₁ := by linarith only [hm, hgap₁]
  have hδη : δ < η := by linarith only [hsmall, hη.1]
  have hstart : splittingStart T δ r ≤ splittingStart T η r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right (inv_anti₀ h.epsilon_pos hδη.le) hr2.le) T
  have hend : splittingEnd T η r ≤ splittingEnd T δ r :=
    sub_le_sub_left (mul_le_mul_of_nonneg_right hδη.le hr2.le) T
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have huδ := (Icc_subset_Icc hstart hend) (hsub hu)
  have hau : a ≤ u := ha.trans huδ.1
  have hflow₀ : Ioo a T ⊆ J.regular := fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩
  have hcarrier₀ : Icc a T ⊆ J.carrier := fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩
  have hN₀ : -(Y + 1) ≤ pointedNashEntropy S.base.metric K u T p := by
    have hh := h.pointedNashEntropy_ge hS hK hg ha hTb hflow₀ hcarrier₀ hanchor huδ
    simp only [SolutionOn.family_metric] at hh
    linarith only [hh, h.epsilon_lt_one]
  have hR (x : M) : -η / (w - u) ≤ metricScalarAt (S.base.metric u) x := by
    have heq : -η / (w - u) = -r⁻¹ ^ 2 := by
      rw [hΔ]
      field_simp [hη.1.ne', h.radius_pos.ne']
    rw [heq]
    have hh := mul_le_mul_of_nonneg_right (neg_le_neg h.epsilon_lt_one.le) (sq_nonneg r⁻¹)
    have hc : -r⁻¹ ^ 2 ≤ -δ * r⁻¹ ^ 2 := by simpa only [neg_one_mul] using hh
    exact hc.trans (h.scalar_lower u huδ x)
  have hN₁ := pointedNashEntropy_ge_of_wassersteinOne_le (-η) (Y + 1) D L
    S hS hK hg hflow hcarrier hau huw hw₀ hw₁ hTb h₁b
    (Nat.pos_of_ne_zero (NeZero.ne _)) p q hR hL₁ hD hN₀
  have hfull : T₁ - u ≤ (η * (1 + (L : ℝ))) * r ^ 2 := by
    rw [hΔ] at hL₁
    nlinarith only [hL₁, hΔ]
  have hkernel := h.second_kernel_le_on_interval hS hK hg hflow hcarrier ha h₁b hδη.le
    huv hsub hη.1 hgap₁ hfull q hN₁
  have hV (t : ℝ) (ht : t ∈ Icc u v) (x : M) : K q T₁ x t ≤ V / d := by
    convert hkernel t ht x using 1
    dsimp only [V, d, shortHeatSecondKernelCoefficient, n]
    ring
  have hgap₀ : η * r ^ 2 ≤ T - v := by linarith only [hσ, huv, hshort]
  have hfull₀ : T - u ≤ (η * (1 + (L : ℝ))) * r ^ 2 := by
    rw [hΔ] at hL₀
    nlinarith only [hL₀, hΔ]
  have hkernel₀ := h.second_kernel_le_on_interval hS hK hg hflow hcarrier ha hTb hδη.le
    huv hsub hη.1 hgap₀ hfull₀ p hN₀
  have hU (t : ℝ) (ht : t ∈ Icc u v) (x : M) :
      K p T x t ≤ shortHeatFirstKernelCoefficient n Y η L / d := by
    convert hkernel₀ t ht x using 1
    dsimp only [d, shortHeatFirstKernelCoefficient, n]
    ring
  have hα : 1 ≤ (T - u) / (u - s) := (one_le_div (sub_pos.mpr hsu)).mpr
    (by linarith only [hshort, huv])
  have hl := kernelPowerSmallExponent_mem n (-η) L
  have hP₀ := integral_selfsimilarHeatTest_ge_uniform_of_wassersteinOne_le
    hl.1 hl.2 (-η) (Y + 1) Y W A D L L (kernelPowerSmallExponent_small n (-η) L)
    S hS hK hg hflow hcarrier hau huw hw₀ hw₁ hTb h₁b hsu hα p q hR hL₀ hL₁ hD hN₀
    hanchor hA (hσ.trans hΔ.symm)
  change c / (w - u) ^ ((n : ℝ) / 2) ≤ P u at hP₀
  rw [hΔ] at hP₀
  exact ⟨hP₀, hU, hV⟩

/-- Actual initial transport and selfsimilarity preserve half the uniform
initial overlap and provide uniform bounds for both kernels. The only
smallness condition beyond band containment is
an explicit numerical inequality in dimensionless parameters; all entropy,
curvature, kernel bounds, and error integrals are derived internally. -/
theorem IsAlmostSelfsimilar.heat_overlap_and_kernel_bounds
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ r Y η A Lerr s u w v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hη : η ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ η / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (haw : a ≤ w) (hw₀ : w ≤ T) (hw₁ : w ≤ T₁) (huv : u ≤ v)
    (hsub : Icc u v ⊆ Icc (splittingStart T η r) (splittingEnd T η r))
    (hσ : u - s = η * r ^ 2) (hΔ : w - u = η * r ^ 2)
    (hshort : v - s ≤ T - v) (hA : (T - u) / (u - s) ≤ A)
    (hgap₁ : η * r ^ 2 ≤ T₁ - v) (hLerr : v - u ≤ Lerr * r ^ 2)
    (D L : ℝ≥0) (hL₀ : T - w ≤ L * (w - u)) (hL₁ : T₁ - w ≤ L * (w - u))
    (q : M)
    (hD : (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw₀ hTb p)
      (conjugateKernelProbability S.base.metric K hK haw hw₁ h₁b q)).toReal ≤
        D * Real.sqrt (w - u))
    (hloss : selfsimilarHeatTestConstant (Module.finrank ℝ E) A
      (weightedPotentialLowerConstant (Module.finrank ℝ E) (Y + 1)) *
        shortHeatSecondKernelCoefficient (Module.finrank ℝ E) Y η D L *
          selfsimilarHeatOverlapError (Module.finrank ℝ E) Y η η A Lerr δ ≤
            shortHeatOverlapLower (Module.finrank ℝ E) Y η A D L / 2) :
    (shortHeatOverlapLower (Module.finrank ℝ E) Y η A D L /
      (2 * (η * r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2)) ≤
      ∫ x, selfsimilarHeatTest S.base.metric K T s p
        (pointedNashEntropy S.base.metric K (T - r ^ 2) T p) v x
          ∂conjugateKernelMeasure S.base.metric K T₁ q v) ∧
    (∀ t ∈ Icc u v, ∀ x, K p T x t ≤
      shortHeatFirstKernelCoefficient (Module.finrank ℝ E) Y η L /
        (η * r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2)) ∧
    (∀ t ∈ Icc u v, ∀ x, K q T₁ x t ≤
      shortHeatSecondKernelCoefficient (Module.finrank ℝ E) Y η D L /
        (η * r ^ 2) ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
  let n := Module.finrank ℝ E
  let d := (η * r ^ 2) ^ ((n : ℝ) / 2)
  let W := pointedNashEntropy S.base.metric K (T - r ^ 2) T p
  let C := selfsimilarHeatTestConstant n A (weightedPotentialLowerConstant n (Y + 1))
  let V := shortHeatSecondKernelCoefficient n Y η D L
  let c := shortHeatOverlapLower n Y η A D L
  let Φ := selfsimilarHeatOverlapError n Y η η A Lerr δ
  let P := fun t => ∫ x, selfsimilarHeatTest S.base.metric K T s p W t x
    ∂conjugateKernelMeasure S.base.metric K T₁ q t
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hm : 0 < η * r ^ 2 := mul_pos hη.1 hr2
  have hd : 0 < d := Real.rpow_pos_of_pos hm _
  have hv₁ : v < T₁ := by linarith only [hm, hgap₁]
  have hflow₀ : Ioo a T ⊆ J.regular := fun t ht => hflow ⟨ht.1, ht.2.trans_le hTb⟩
  have hcarrier₀ : Icc a T ⊆ J.carrier := fun t ht => hcarrier ⟨ht.1, ht.2.trans hTb⟩
  obtain ⟨hP₀, hU, hV⟩ := h.initial_heat_overlap_and_kernel_bounds hS hK hg
    hflow hcarrier ha hTb h₁b hη hsmall hanchor haw hw₀ hw₁ huv hsub hσ hΔ
    hshort hA hgap₁ D L hL₀ hL₁ q hD
  have hprop : P u - C * (V / d) * Φ ≤ P v :=
    h.integral_heatTest_ge_sub_modulus hS hK hg ha hTb h₁b hflow₀ hcarrier₀
      hη hsmall hanchor hη.1 hσ.ge huv hshort hA hLerr hv₁ hsub q hV
  have hsmall_loss : C * (V / d) * Φ ≤ (c / 2) / d := by
    calc
      _ = (C * V * Φ) / d := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hloss hd.le
  refine ⟨?_, hU, hV⟩
  change c / (2 * d) ≤ P v
  calc
    _ = c / d - (c / 2) / d := by ring
    _ ≤ P u - C * (V / d) * Φ := sub_le_sub hP₀ hsmall_loss
    _ ≤ P v := hprop

end RicciFlow.Bamler.Structure
