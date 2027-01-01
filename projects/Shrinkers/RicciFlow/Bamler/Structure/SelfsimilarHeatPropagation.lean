/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.DistanceExpansionPropagation
import RicciFlow.Bamler.Structure.SelfsimilarHeatError
import RicciFlow.Bamler.Structure.SelfsimilarInnerSlab

/-! # Vanishing heat-overlap loss from the original selfsimilarity data -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Structure

/-- Dimensionless source loss when the forward scale is at least `η r²`
and the time interval has length at most `L r²`. -/
def selfsimilarHeatOverlapError (n : ℕ) (Y ε η A L δ : ℝ) : ℝ :=
  (ε⁻¹ / η) * weightedScalarSolitonError n Y δ +
    (A / η) * weightedScalarTraceSolitonError n Y ε δ + δ * A ^ 2 * L

/-- All remaining parameters are fixed before the selfsimilarity error
is sent to zero. In particular, no radius or flow enters this modulus. -/
theorem tendsto_selfsimilarHeatOverlapError_zero (n : ℕ) (Y ε η A L : ℝ) :
    Tendsto (selfsimilarHeatOverlapError n Y ε η A L) (𝓝 0) (𝓝 0) := by
  have hh := (((tendsto_weightedScalarSolitonError_zero n Y).const_mul (ε⁻¹ / η)).add
    ((tendsto_weightedScalarTraceSolitonError_zero n Y ε).const_mul (A / η))).add
      ((tendsto_id.mul_const (A ^ 2)).mul_const L)
  change Tendsto (fun δ => (ε⁻¹ / η) * weightedScalarSolitonError n Y δ +
    (A / η) * weightedScalarTraceSolitonError n Y ε δ + δ * A ^ 2 * L) (𝓝 0) (𝓝 0)
  simpa only [id_eq, zero_mul, mul_zero, add_zero] using hh

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar lower bound `-δ r⁻²` and the two actual soliton errors
produce a dimensionless source bound on every shorter target interval. -/
theorem IsAlmostSelfsimilar.integral_heat_error_le_modulus
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r Y η A L u v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hη : 0 < η) (hA : 0 ≤ A) (huv : u ≤ v) (hL : v - u ≤ L * r ^ 2)
    (hsub : Icc u v ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) :
    (∫ t in u..v, selfsimilarHeatErrorIntegral S.base.metric K T p
      (pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
      (η * r ^ 2) A (δ * r⁻¹ ^ 2) t) ≤
        selfsimilarHeatOverlapError (Module.finrank ℝ E) Y ε η A L δ := by
  have hb := h.integral_heat_error_le hS hK hg ha hTb hflow hcarrier hε hsmall hanchor
    (mul_pos hη (sq_pos_of_pos h.radius_pos)) hA huv hsub (κ := δ * r⁻¹ ^ 2)
  have hcoef₀ : r ^ 2 / (η * r ^ 2) = η⁻¹ := by field_simp [h.radius_pos.ne']
  have hcoef₄ : A * r ^ 2 / (η * r ^ 2) = A / η := by field_simp [h.radius_pos.ne']
  have hrr : r⁻¹ ^ 2 * r ^ 2 = 1 := by field_simp [h.radius_pos.ne']
  have hlast := mul_le_mul_of_nonneg_left hL
    (mul_nonneg (mul_nonneg h.epsilon_pos.le (sq_nonneg r⁻¹)) (sq_nonneg A))
  have heq : δ * r⁻¹ ^ 2 * A ^ 2 * (L * r ^ 2) = δ * A ^ 2 * L := by
    calc
      _ = δ * A ^ 2 * L * (r⁻¹ ^ 2 * r ^ 2) := by ring
      _ = _ := by rw [hrr, mul_one]
  rw [heq] at hlast
  rw [hcoef₀, hcoef₄] at hb
  unfold selfsimilarHeatOverlapError
  calc
    _ ≤ _ := hb
    _ ≤ η⁻¹ * (ε⁻¹ * weightedScalarSolitonError (Module.finrank ℝ E) Y δ) +
        (A / η) * weightedScalarTraceSolitonError (Module.finrank ℝ E) Y ε δ +
          δ * A ^ 2 * L := add_le_add le_rfl hlast
    _ = _ := by ring

/-- The actual two-pole heat overlap loses at most a vanishing modulus
times the second-kernel bound. Potential and scalar lower bounds and
anchor nonpositivity are derived from the original geometric data. -/
theorem IsAlmostSelfsimilar.integral_heatTest_ge_sub_modulus
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ ε r Y η A L V s u v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hη : 0 < η) (hσ : η * r ^ 2 ≤ u - s) (huv : u ≤ v)
    (hshort : v - s ≤ T - v) (hA : (T - u) / (u - s) ≤ A)
    (hL : v - u ≤ L * r ^ 2) (hv₁ : v < T₁)
    (hsub : Icc u v ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r)) (q : M)
    (hV : ∀ t ∈ Icc u v, ∀ x, K q T₁ x t ≤ V) :
    let W := pointedNashEntropy S.base.metric K (T - r ^ 2) T p
    (∫ x, selfsimilarHeatTest S.base.metric K T s p W u x
      ∂conjugateKernelMeasure S.base.metric K T₁ q u) -
      selfsimilarHeatTestConstant (Module.finrank ℝ E) A
        (weightedPotentialLowerConstant (Module.finrank ℝ E) (Y + 1)) * V *
          selfsimilarHeatOverlapError (Module.finrank ℝ E) Y ε η A L δ ≤
      ∫ x, selfsimilarHeatTest S.base.metric K T s p W v x
        ∂conjugateKernelMeasure S.base.metric K T₁ q v := by
  let W := pointedNashEntropy S.base.metric K (T - r ^ 2) T p
  let B := weightedPotentialLowerConstant (Module.finrank ℝ E) (Y + 1)
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hm : 0 < η * r ^ 2 := mul_pos hη hr2
  have hsu : s < u := by linarith only [hm, hσ]
  have hδε : δ < ε := by linarith only [hsmall, hε.1]
  have hstart : a < splittingStart T ε r := ha.trans_lt
    (sub_lt_sub_left (mul_lt_mul_of_pos_right
      ((inv_lt_inv₀ hε.1 h.epsilon_pos).mpr hδε) hr2) T)
  have hend : splittingEnd T ε r < T :=
    (splitting_time_order (T := T) hε.1 hε.2 h.radius_pos).2
  have htime (t : ℝ) (ht : t ∈ Icc u v) : t ∈ Ioo a T :=
    ⟨hstart.trans_le (hsub ht).1, (hsub ht).2.trans_lt hend⟩
  have hu : u ∈ Icc u v := ⟨le_rfl, huv⟩
  have hv : v ∈ Icc u v := ⟨huv, le_rfl⟩
  have hA0 : 0 < A := (div_pos (sub_pos.mpr (htime u hu).2) (sub_pos.mpr hsu)).trans_le hA
  have hri : r ^ 2 ≤ T - a := by
    have hi : 1 ≤ δ⁻¹ := (one_le_inv₀ h.epsilon_pos).mpr h.epsilon_lt_one.le
    have hh := mul_le_mul_of_nonneg_right hi hr2.le
    dsimp only [splittingStart] at ha
    nlinarith only [hh, ha]
  have hW0 : W ≤ 0 := pointedNashEntropy_nonpos S hS hK hg hTb hflow hcarrier ⟨hr2, hri⟩ p
  have hR (t : ℝ) (ht : t ∈ Icc u v) (x : M) :
      -(δ * r⁻¹ ^ 2) ≤ metricScalarAt (S.base.metric t) x := by
    have hstartδ : splittingStart T δ r ≤ splittingStart T ε r :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right
        (inv_anti₀ h.epsilon_pos hδε.le) hr2.le) T
    have hendδ : splittingEnd T ε r ≤ splittingEnd T δ r :=
      sub_le_sub_left (mul_le_mul_of_nonneg_right hδε.le hr2.le) T
    have htδ := (Icc_subset_Icc hstartδ hendδ) (hsub ht)
    simpa only [SolutionOn.family_metric, neg_mul] using h.scalar_lower t htδ x
  have hf (t : ℝ) (ht : t ∈ Icc u v) (x : M) :
      -B ≤ kernelPotential S.base.metric K t T p x :=
    h.kernelPotential_ge hS hK hg ha hTb hflow hcarrier hε hsmall hanchor (hsub ht) x
  have hprop := integral_selfsimilarHeatTest_ge_sub_error S hS hflow hg hK
    (htime u hu).1 hsu huv (htime v hv).2 hTb hv₁ h₁b hm hσ hshort hA
    (show 0 ≤ B from le_max_left _ _) hW0
    (mul_nonneg h.epsilon_pos.le (sq_nonneg r⁻¹)) p q hf hR hV
  have hbudget := h.integral_heat_error_le_modulus hS hK hg ha hTb hflow hcarrier
    hε hsmall hanchor hη hA0.le huv hL hsub
  have hV0 : 0 ≤ V := (hK.positive u T₁ (htime u hu).1.le (huv.trans_lt hv₁) h₁b q p).le.trans
    (hV u hu p)
  have hloss := mul_le_mul_of_nonneg_left hbudget
    (mul_nonneg (selfsimilarHeatTestConstant_pos (Module.finrank ℝ E) (B := B) hA0).le hV0)
  exact (sub_le_sub_left hloss _).trans hprop

end RicciFlow.Bamler.Structure
