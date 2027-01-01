/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.WeightedTensorEnergy
import RicciFlow.Bamler.Structure.SelfsimilarBounds

/-! # Uniform doubled-weight tensor energy on the selfsimilarity target band -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- A uniform tensor energy bound determined before the flow and radius. -/
def selfsimilarWeightedTensorBound (n : ℕ) (Y ε : ℝ) : ℝ :=
  weightedSolitonTimeConstant n (Y + 1) * |Real.log (ε ^ 2 / 2)|

theorem selfsimilarWeightedTensorBound_nonneg (n : ℕ) (Y ε : ℝ) :
    0 ≤ selfsimilarWeightedTensorBound n Y ε :=
  mul_nonneg (weightedSolitonTimeConstant_nonneg n (Y + 1)) (abs_nonneg _)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The doubled-weight tensor energy is integrable and uniformly bounded
on the exact target band. The outer entropy bound is derived from the
original selfsimilarity and Nash anchor. -/
theorem IsAlmostSelfsimilar.doubled_weight_tensor_energy_integrable_and_le
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let F := fun t => ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (2 * α * kernelPotential S.family.metric K t T p x)
        ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
        selfsimilarWeightedTensorBound (Module.finrank ℝ E) Y ε := by
  let ρ := Real.sqrt (ε⁻¹ * r ^ 2)
  let θ := ε ^ 2 / 2
  let F := fun t => ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
    Real.exp (2 * α * kernelPotential S.family.metric K t T p x)
      ∂conjugateKernelMeasure S.family.metric K T p t
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr hε.1) hr2)
  have hρ2 : ρ ^ 2 = ε⁻¹ * r ^ 2 :=
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hε.1.le) hr2.le)
  have hθ : θ ∈ Ioc (0 : ℝ) (1 / 2) := by
    dsimp only [θ]
    refine ⟨div_pos (sq_pos_of_pos hε.1) (by norm_num), ?_⟩
    nlinarith only [hε.1, hε.2]
  have htwoinv : 2 * ε⁻¹ ≤ δ⁻¹ := by
    calc
      _ = (ε / 2)⁻¹ := by ring
      _ ≤ _ := inv_anti₀ h.epsilon_pos hsmall
  have houterhi : 2 * ρ ^ 2 ≤ δ⁻¹ * r ^ 2 := by
    rw [hρ2]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right htwoinv hr2.le
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).mpr hε.2.le
  have houterlo : δ * r ^ 2 ≤ 2 * ρ ^ 2 := by
    have hh := mul_le_mul_of_nonneg_right hinv hr2.le
    have hδr := mul_le_mul_of_nonneg_right h.epsilon_lt_one.le hr2.le
    rw [hρ2]
    nlinarith only [hh, hδr, hr2]
  have houter : T - 2 * ρ ^ 2 ∈ Icc (splittingStart T δ r) (splittingEnd T δ r) := by
    dsimp only [splittingStart, splittingEnd]
    constructor <;> linarith only [houterhi, houterlo]
  have hN0 := h.pointedNashEntropy_ge hS hK hg ha hTb hflow hcarrier hanchor houter
  have hN : -(Y + 1) ≤ pointedNashEntropy S.base.metric K (T - 2 * ρ ^ 2) T p := by
    have hh : -(Y + 1) ≤ pointedNashEntropy S.family.metric K (T - 2 * ρ ^ 2) T p :=
      (by linarith only [h.epsilon_lt_one] : -(Y + 1) ≤ -(Y + δ)).trans hN0
    simpa only [SolutionOn.family_metric] using hh
  obtain ⟨hi, hb⟩ := weighted_soliton_energy_integrable_and_le_log S hS hflow hcarrier hg hK
    (ha.trans houter.1) hρ hTb hθ p hα hN
  have hiF : IntervalIntegrable F volume (T - (11 / 10) * ρ ^ 2) (T - θ * ρ ^ 2) := by
    simpa only [F, SolutionOn.family_metric] using hi
  have hbF : (∫ t in (T - (11 / 10) * ρ ^ 2)..(T - θ * ρ ^ 2), F t) ≤
      selfsimilarWeightedTensorBound (Module.finrank ℝ E) Y ε := by
    simpa only [F, SolutionOn.family_metric, selfsimilarWeightedTensorBound, θ] using hb
  have hs : T - (11 / 10) * ρ ^ 2 ≤ splittingStart T ε r := by
    dsimp only [splittingStart]
    rw [hρ2]
    nlinarith only [mul_pos (inv_pos.mpr hε.1) hr2]
  have hθρ : θ * ρ ^ 2 = ε * r ^ 2 / 2 := by
    rw [hρ2]
    dsimp only [θ]
    field_simp [hε.1.ne']
  have hd : splittingEnd T ε r ≤ T - θ * ρ ^ 2 := by
    rw [hθρ]
    dsimp only [splittingEnd]
    nlinarith only [mul_pos hε.1 hr2]
  obtain ⟨hband, _⟩ := splitting_time_order (T := T) hε.1 hε.2 h.radius_pos
  have hsd := hs.trans (hband.le.trans hd)
  have hdT : T - θ * ρ ^ 2 < T := by nlinarith only [mul_pos hθ.1 (sq_pos_of_pos hρ)]
  have hFi : IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hsd).mp hiF).mono_set (Icc_subset_Icc hs hd)
  have hp : 0 ≤ᵐ[volume.restrict (Ioc (T - (11 / 10) * ρ ^ 2) (T - θ * ρ ^ 2))] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact integral_nonneg (fun x => mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (ht.2.trans hdT.le))
        (kernelSolitonDefectSq_nonneg _ _ _ _ _ _)) (Real.exp_pos _).le)
  have hm := intervalIntegral.integral_mono_interval (μ := volume) hs hband.le hd hp hiF
  refine ⟨hFi, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hband.le]
  exact hm.trans hbF

end RicciFlow.Bamler.Structure
