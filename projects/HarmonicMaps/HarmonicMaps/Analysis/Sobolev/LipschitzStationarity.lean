/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.DomainStationarity
import HarmonicMaps.Analysis.Calculus.LipschitzWeight
import HarmonicMaps.MeasureTheory.IntegralCauchySchwarz
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.LipschitzApproximation
import DifferentialGeometry.Analysis.Sobolev.Tools.Mollification.Support

/-!
# Lipschitz tests for distributional domain stationarity

Actual mollification preserves the Lipschitz bound and eventually preserves
compact support inside the open domain. Dominated convergence therefore extends
the stationary stress-energy pairing from smooth tests to Lipschitz tests.

Source: the approximation needed in Chow--Jiang--Naber, `Chapter4.tex`,
`t:monotonicity_weighted_density 2`, snapshot `received-2026-10-23`.
-/
open MeasureTheory Filter Set
open scoped ContDiff ENNReal NNReal Topology
noncomputable section
namespace DeGiorgi
open DifferentialGeometry.Analysis.Sobolev
variable {d n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
local notation "E" => EuclideanSpace ℝ (Fin d)
variable {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}

private theorem integrable_mul_fderiv_of_lipschitz {e : E → ℝ}
    (he : IntegrableOn e Ω) {η : E → ℝ} {C : ℝ≥0} (hη : LipschitzWith C η) (v : E) :
    IntegrableOn (fun x => e x * fderiv ℝ η x v) Ω := by
  refine he.mul_bdd (c := (C : ℝ) * ‖v‖)
    (measurable_fderiv_apply_const ℝ η v).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => ((fderiv ℝ η x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hη) (norm_nonneg v))

private theorem tendsto_integral_mul_fderiv_mollify
    {e : E → ℝ} (he : IntegrableOn e Ω)
    {η : E → ℝ} {C : ℝ≥0} (hη : LipschitzWith C η)
    {ε : ℕ → ℝ} (hε : ∀ k, 0 < ε k) (hεlim : Tendsto ε atTop (𝓝 0)) (v : E) :
    Tendsto (fun k => ∫ x in Ω, e x * fderiv ℝ (mollifyEps (hε k) η) x v) atTop
      (𝓝 (∫ x in Ω, e x * fderiv ℝ η x v)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖e x‖ * ((C : ℝ) * ‖v‖))
  · intro k
    exact he.aestronglyMeasurable.mul
      (measurable_fderiv_apply_const ℝ (mollifyEps (hε k) η) v).aestronglyMeasurable
  · exact he.norm.mul_const _
  · intro k
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact ((fderiv ℝ (mollifyEps (hε k) η) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right
          (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_mollifyEps (hε k) hη)) (norm_nonneg v))
  · filter_upwards [ae_mono Measure.restrict_le_self
      (ae_tendsto_fderiv_mollifyEps_of_lipschitzWith hε hεlim hη)] with x hx
    exact tendsto_const_nhds.mul
      (((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hx)

/-- A scalar smooth test gives the weak divergence identity for each stress-energy column. -/
theorem IsDomainStationary.integral_stressEnergy_column
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    {η : E → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ω) (j : Fin d) :
    (∫ x in Ω, ∑ i : Fin d,
      weakStressEnergy hu x i j * fderiv ℝ η x (EuclideanSpace.single i 1)) = 0 := by
  have hh := h (fun x => η x • EuclideanSpace.single j 1)
    (hη.smul contDiff_const) hηc.smul_right
    ((tsupport_smul_subset_left η (fun _ => EuclideanSpace.single j 1)).trans hηs)
  rw [← hh]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    have hD := ((hη.differentiable (by simp) x).hasFDerivAt).smul_const
      (EuclideanSpace.single j (1 : ℝ))
    dsimp only
    rw [hD.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

/-- Compactly supported Lipschitz scalar tests are admissible in the weak stress divergence. -/
theorem IsDomainStationary.integral_stressEnergy_column_of_lipschitz
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) {η : E → ℝ} {C : ℝ≥0} (hη : LipschitzWith C η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) (j : Fin d) :
    (∫ x in Ω, ∑ i : Fin d,
      weakStressEnergy hu x i j * fderiv ℝ η x (EuclideanSpace.single i 1)) = 0 := by
  obtain ⟨δ, hδ, K, hK, hKΩ, _, hsupp⟩ :=
    exists_isCompact_tsupport_mollifyEps_subset hηc hΩ hηs
  let ε : ℕ → ℝ := fun k => δ / (k + 1)
  have hε : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hεδ : ∀ k, ε k ≤ δ := fun k => by
    dsimp only [ε]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
  have hsumlim : Tendsto
      (fun k => ∑ i : Fin d, ∫ x in Ω, weakStressEnergy hu x i j *
        fderiv ℝ (mollifyEps (hε k) η) x (EuclideanSpace.single i 1)) atTop
      (𝓝 (∑ i : Fin d, ∫ x in Ω, weakStressEnergy hu x i j *
        fderiv ℝ η x (EuclideanSpace.single i 1))) := by
    apply tendsto_finsetSum
    intro i _
    exact tendsto_integral_mul_fderiv_mollify (integrable_weakStressEnergy hu i j)
      hη hε hεlim (EuclideanSpace.single i 1)
  have hzero (k : ℕ) : (∑ i : Fin d, ∫ x in Ω, weakStressEnergy hu x i j *
        fderiv ℝ (mollifyEps (hε k) η) x (EuclideanSpace.single i 1)) = 0 := by
    rw [← integral_finsetSum]
    · exact h.integral_stressEnergy_column (mollifyEps_contDiff (hε k)
        hη.continuous.locallyIntegrable) (mollifyEps_hasCompactSupport (hε k) hηc)
        ((hsupp (ε k) (hε k) (hεδ k)).trans hKΩ) j
    · intro i _
      exact integrable_mul_fderiv_of_lipschitz (integrable_weakStressEnergy hu i j)
        (lipschitzWith_mollifyEps (hε k) hη) (EuclideanSpace.single i 1)
  have hz : (∑ i : Fin d, ∫ x in Ω, weakStressEnergy hu x i j *
        fderiv ℝ η x (EuclideanSpace.single i 1)) = 0 :=
    tendsto_nhds_unique hsumlim (by simpa only [hzero] using tendsto_const_nhds)
  rw [integral_finsetSum]
  · exact hz
  · intro i _
    exact integrable_mul_fderiv_of_lipschitz (integrable_weakStressEnergy hu i j)
      hη (EuclideanSpace.single i 1)

/-- Every compactly supported Lipschitz domain vector field is a valid stationary test.
Its derivative is the actual a.e. Fréchet derivative; no extra stationarity is assumed. -/
theorem IsDomainStationary.integral_eq_zero_of_lipschitz
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) {X : E → E} {C : ℝ≥0} (hX : LipschitzWith C X)
    (hXc : HasCompactSupport X) (hXs : tsupport X ⊆ Ω) :
    (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
      weakStressEnergy hu x i j * (fderiv ℝ X x (EuclideanSpace.single i 1)) j) = 0 := by
  let η : Fin d → E → ℝ := fun j x => X x j
  have hη (j : Fin d) : LipschitzWith (‖(EuclideanSpace.proj j : E →L[ℝ] ℝ)‖₊ * C) (η j) :=
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).lipschitzWith.comp hX
  have hηc (j : Fin d) : HasCompactSupport (η j) :=
    hXc.comp_left (g := EuclideanSpace.proj j) (map_zero _)
  have hηs (j : Fin d) : tsupport (η j) ⊆ Ω :=
    (tsupport_comp_subset (g := EuclideanSpace.proj j) (map_zero _) X).trans hXs
  have hint (j i : Fin d) : IntegrableOn (fun x => weakStressEnergy hu x i j *
      fderiv ℝ (η j) x (EuclideanSpace.single i 1)) Ω :=
    integrable_mul_fderiv_of_lipschitz (integrable_weakStressEnergy hu i j)
      (hη j) (EuclideanSpace.single i 1)
  have heq : (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
      weakStressEnergy hu x i j * (fderiv ℝ X x (EuclideanSpace.single i 1)) j) =
      ∫ x in Ω, ∑ j : Fin d, ∑ i : Fin d,
        weakStressEnergy hu x i j * fderiv ℝ (η j) x (EuclideanSpace.single i 1) := by
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self hX.ae_differentiableAt] with x hx
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    have hd := (EuclideanSpace.proj j : E →L[ℝ] ℝ).hasFDerivAt.comp x hx.hasFDerivAt
    change HasFDerivAt (η j) _ x at hd
    rw [hd.fderiv]
    rfl
  rw [heq, integral_finsetSum]
  · simp_rw [h.integral_stressEnergy_column_of_lipschitz hΩ (hη _) (hηc _) (hηs _)]
    simp only [Finset.sum_const_zero]
  · intro j _
    exact integrable_finsetSum _ (fun i _ => hint j i)


/-- The weak virial identity is valid for compactly supported Lipschitz scalar weights. -/
theorem IsDomainStationary.integral_virial_of_lipschitz
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) {η : E → ℝ} {C : ℝ≥0} (hη : LipschitzWith C η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) (a : E) :
    (∫ x in Ω, weakEnergyDensity hu x *
      (((d : ℝ) - 2) * η x + fderiv ℝ η x (x - a)) -
      2 * inner ℝ (weakDifferential hu x (gradient η x))
        (weakDifferential hu x (x - a))) = 0 := by
  obtain ⟨D, hD⟩ := hηc.exists_lipschitzWith_smul_sub hη a
  have hh := h.integral_eq_zero_of_lipschitz hΩ hD hηc.smul_right
    ((tsupport_smul_subset_left η (fun x => x - a)).trans hηs)
  rw [← hh]
  apply integral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self hη.ae_differentiableAt] with x hx
  exact (weakStressEnergy_virial_integrand hu hx a).symm

/-- Testing with a Lipschitz scalar weight times a constant direction gives the weak
spatial-energy identity, without differentiating the L¹ energy density. -/
theorem IsDomainStationary.integral_directional_energy_of_lipschitz
    {hu : ∀ a, MemW1pWitness 2 (fun x => u x a) Ω} (h : IsDomainStationary hu)
    (hΩ : IsOpen Ω) {η : E → ℝ} {C : ℝ≥0} (hη : LipschitzWith C η)
    (hηc : HasCompactSupport η) (hηs : tsupport η ⊆ Ω) (v : E) :
    (∫ x in Ω, weakEnergyDensity hu x * fderiv ℝ η x v) =
      2 * ∫ x in Ω, inner ℝ (weakDifferential hu x (gradient η x))
        (weakDifferential hu x v) := by
  have hv : LipschitzWith ‖v‖₊ (fun t : ℝ => t • v) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul]
    exact le_of_eq (mul_comm _ _)
  have hh := h.integral_eq_zero_of_lipschitz hΩ (hv.comp hη) hηc.smul_right
    ((tsupport_smul_subset_left η (fun _ => v)).trans hηs)
  have hid : (∫ x in Ω, weakEnergyDensity hu x * fderiv ℝ η x v -
      2 * inner ℝ (weakDifferential hu x (gradient η x)) (weakDifferential hu x v)) = 0 := by
    rw [← hh]
    apply integral_congr_ae
    filter_upwards [ae_mono Measure.restrict_le_self hη.ae_differentiableAt] with x hx
    have hgrad (i : Fin d) : (gradient η x) i =
        fderiv ℝ η x (EuclideanSpace.single i 1) := by
      simpa only [EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
        using inner_gradient_left (f := η) (x := x) (y := EuclideanSpace.single i 1)
    have hD := hx.hasFDerivAt.smul_const v
    change HasFDerivAt (fun y => η y • v) _ x at hD
    dsimp only [Function.comp_def]
    rw [hD.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul, ← hgrad]
    have hsum := sum_weakStressEnergy_mul_coord hu x (gradient η x) v
    simp_rw [mul_assoc] at hsum
    rw [hsum, inner_gradient_left]
  have hgradm : Measurable (gradient η) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ η)
  have hgradlp : MemLp (gradient η) ∞ (volume.restrict Ω) := by
    apply memLp_top_of_bound hgradm.aestronglyMeasurable C
    exact Eventually.of_forall fun x => by
      unfold gradient
      rw [(InnerProductSpace.toDual ℝ E).symm.norm_map]
      exact norm_fderiv_le_of_lipschitz ℝ hη
  have hK := (memLp_weakDifferential_apply_of_memLp_top hu hgradlp).integrable_inner
    (memLp_weakDifferential_apply hu v)
  rw [integral_sub (integrable_mul_fderiv_of_lipschitz (integrable_weakEnergyDensity hu) hη v)
    (hK.const_mul 2), integral_const_mul] at hid
  exact sub_eq_zero.mp hid

end DeGiorgi
