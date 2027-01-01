/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.ImprovedL2Integral
import RicciFlow.Bamler.Structure.SelfsimilarBounds

/-! # Potential and full energy control on a selfsimilarity target band -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- Uniform full improved-energy bound on the target band. -/
def selfsimilarWeightedEnergyBound (n : ℕ) (Y ε : ℝ) : ℝ :=
  improvedL2TimeConstant n (Y + 1) * |Real.log (ε ^ 2 / 2)|

theorem selfsimilarWeightedEnergyBound_nonneg (n : ℕ) (Y ε : ℝ) :
    0 ≤ selfsimilarWeightedEnergyBound n Y ε := by
  unfold selfsimilarWeightedEnergyBound improvedL2TimeConstant weightedCurvatureTimeConstant
    weightedEnergySourceConstant weightedEnergyBoundaryConstant
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [ConnectedSpace M] in
private theorem rescaled_outer_entropy
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let ρ := Real.sqrt (ε⁻¹ * r ^ 2)
    0 < ρ ∧ ρ ^ 2 = ε⁻¹ * r ^ 2 ∧ a ≤ T - 2 * ρ ^ 2 ∧
      -(Y + 1) ≤ pointedNashEntropy S.base.metric K (T - 2 * ρ ^ 2) T p := by
  let ρ := Real.sqrt (ε⁻¹ * r ^ 2)
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr hε.1) hr2)
  have hρ2 : ρ ^ 2 = ε⁻¹ * r ^ 2 :=
    Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hε.1.le) hr2.le)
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
  refine ⟨hρ, hρ2, ha.trans houter.1, ?_⟩
  have hh : -(Y + 1) ≤ pointedNashEntropy S.family.metric K (T - 2 * ρ ^ 2) T p :=
    (by linarith only [h.epsilon_lt_one] : -(Y + 1) ≤ -(Y + δ)).trans hN0
  simpa only [SolutionOn.family_metric] using hh

/-- The original Nash anchor gives a uniform lower potential bound on
every smaller target band; no separate pointwise bound is assumed. -/
theorem IsAlmostSelfsimilar.kernelPotential_ge
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r t Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hsmall : δ ≤ ε / 2)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (x : M) :
    -weightedPotentialLowerConstant (Module.finrank ℝ E) (Y + 1) ≤
      kernelPotential S.family.metric K t T p x := by
  obtain ⟨hρ, hρ2, haρ, hN⟩ :=
    rescaled_outer_entropy h hS hK hg ha hTb hflow hcarrier hε hsmall hanchor
  let ρ := Real.sqrt (ε⁻¹ * r ^ 2)
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hinner : t ∈ Ico (T - (19 / 10) * ρ ^ 2) T := by
    constructor
    · rw [hρ2]
      dsimp only [splittingStart] at ht
      nlinarith only [ht.1, mul_pos (inv_pos.mpr hε.1) hr2]
    · dsimp only [splittingEnd] at ht
      linarith only [ht.2, mul_pos hε.1 hr2]
  exact kernelPotential_ge_on_inner_slab S hS hflow hcarrier hg hK haρ hρ hTb hinner p hN x

/-- The complete improved weighted energy is integrable and uniformly
bounded on the exact target band, from the original Nash anchor. -/
theorem IsAlmostSelfsimilar.weighted_energy_integrable_and_le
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
    let F := fun t =>
      let f := kernelPotential S.family.metric K t T p
      let q := normGradSqFun (S.family.metric t) f
      ∫ x, ((T - t) * normSq0S (S.family.metric t) x 2 (metricRicciAt (S.family.metric t) x) +
        (T - t) * normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) f x) +
        q x + (T - t) * (q x) ^ 2 + (1 / (T - t)) * Real.exp (α * f x) + 1 / (T - t)) *
        Real.exp (2 * α * f x) ∂conjugateKernelMeasure S.family.metric K T p t
    IntegrableOn F (Icc (splittingStart T ε r) (splittingEnd T ε r)) ∧
      (∫ t in Icc (splittingStart T ε r) (splittingEnd T ε r), F t) ≤
        selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε := by
  let ρ := Real.sqrt (ε⁻¹ * r ^ 2)
  let θ := ε ^ 2 / 2
  let F := fun t =>
    let f := kernelPotential S.family.metric K t T p
    let q := normGradSqFun (S.family.metric t) f
    ∫ x, ((T - t) * normSq0S (S.family.metric t) x 2 (metricRicciAt (S.family.metric t) x) +
      (T - t) * normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) f x) +
      q x + (T - t) * (q x) ^ 2 + (1 / (T - t)) * Real.exp (α * f x) + 1 / (T - t)) *
      Real.exp (2 * α * f x) ∂conjugateKernelMeasure S.family.metric K T p t
  obtain ⟨hρ, hρ2, haρ, hN⟩ :=
    rescaled_outer_entropy h hS hK hg ha hTb hflow hcarrier hε hsmall hanchor
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos h.radius_pos
  have hθ : θ ∈ Ioc (0 : ℝ) (1 / 2) := by
    dsimp only [θ]
    refine ⟨div_pos (sq_pos_of_pos hε.1) (by norm_num), ?_⟩
    nlinarith only [hε.1, hε.2]
  obtain ⟨hi, hb⟩ := improved_weighted_energy_integrable_and_le_log S hS hflow hcarrier hg hK
    haρ hρ hTb hθ p hα hN
  have hiF : IntervalIntegrable F volume (T - (11 / 10) * ρ ^ 2) (T - θ * ρ ^ 2) := by
    simpa only [F, SolutionOn.family_metric] using hi
  have hbF : (∫ t in (T - (11 / 10) * ρ ^ 2)..(T - θ * ρ ^ 2), F t) ≤
      selfsimilarWeightedEnergyBound (Module.finrank ℝ E) Y ε := by
    simpa only [F, SolutionOn.family_metric, selfsimilarWeightedEnergyBound, θ] using hb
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
    apply integral_nonneg
    intro x
    have hτ : 0 < T - t := sub_pos.mpr (ht.2.trans_lt hdT)
    have hq : 0 ≤ normGradSqFun (S.family.metric t) (kernelPotential S.family.metric K t T p) x :=
      metric_inner_self_nonneg _ _ _
    have hRic := normSq0S_nonneg (S.family.metric t) x 2 (metricRicciAt (S.family.metric t) x)
    have hHess := normSq0S_nonneg (S.family.metric t) x 2
      (hessTensorAt (S.family.metric t) (kernelPotential S.family.metric K t T p) x)
    dsimp only
    positivity
  have hm := intervalIntegral.integral_mono_interval (μ := volume) hs hband.le hd hp hiF
  refine ⟨hFi, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hband.le]
  exact hm.trans hbF

end RicciFlow.Bamler.Structure
