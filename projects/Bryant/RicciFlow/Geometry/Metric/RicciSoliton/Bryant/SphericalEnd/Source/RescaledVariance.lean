/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RescaledEnergyRows
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.GaussianVariance

/-! # Sharp centered second moment for the actual rescaled pointed transition kernel -/
noncomputable section
open Set Filter MeasureTheory Bamler Topology
open scoped NNReal ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u v
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates X F) (hI : Iio (0 : ℝ) ⊆ I)
    (b : I) (p : F.Slice b) (l : ℝ≥0) [NeZero l]
local notation "R" => F.rescaledPointedPair b p l

/-- Centered height increment on the actual backward row with its true
time drift. Both points belong to the indicated rescaled slices. -/
def pointedCenteredPotential (f : X → ℝ) (E : ℝ) {s t : (R).times}
    (q : (R).flow.Slice t) (y : (R).flow.Slice s) : ℝ :=
  (l : ℝ) * f (steadyPoint e b p l s y) -
    ((l : ℝ) * f (steadyPoint e b p l t q) + E * ((t : ℝ) - s) / (l : ℝ))

/-- The centered height has finite variance. Its deficit below the flat
value is at most linear in the length scale, uniformly in the pole.
Only the physical centered square and physical Fourier bounds enter. -/
theorem rescaled_centered_secondMoment_of_physical
    (f : X → ℝ) (hm : Measurable f) (Rc : X → ℝ) {E : ℝ} (hR : ∀ x, 0 ≤ Rc x ∧ Rc x ≤ E)
    (hvariance : ∀ (w : Iio (0 : ℝ)) (v : Iio (w : ℝ)) (q : X),
      let τ := (w : ℝ) - v
      let μ := (backwardProbabilityIn (negativeCoordinates F e hI) w q v : Measure X)
      let Z := fun y => f y - (f q + E * τ)
      Integrable (fun y => (Z y) ^ 2) μ ∧ (∫ y, (Z y) ^ 2 ∂μ) ≤ 2 * E * τ)
    (hfourier : ∀ (w : Iio (0 : ℝ)) (v : Iio (w : ℝ)) (q : X) (a : ℝ),
      let τ := (w : ℝ) - v
      let μ := (backwardProbabilityIn (negativeCoordinates F e hI) w q v : Measure X)
      ‖(∫ y, Complex.exp ((a * (f y - f q - E * τ) : ℝ) * Complex.I) ∂μ) -
        (Real.exp (-(a ^ 2) * E * τ) : ℂ)‖ ≤ 2 * a ^ 2 * Real.log (1 + τ / 2 * Rc q))
    (hb : (b : ℝ) ≤ 0) {s t : (R).times} (hst : s < t) (q : (R).flow.Slice t) :
    let Δ := (t : ℝ) - s
    let Y := pointedCenteredPotential F e b p l f E (s := s) q
    let ν := (R).flow.kernel s t hst.le q
    Integrable (fun y => (Y y) ^ 2) ν ∧
      (2 * E * Δ - (∫ y, (Y y) ^ 2 ∂ν)) ∈ Icc 0 (8 * Real.sqrt (Δ * E / 2) * (l : ℝ)) := by
  let v := F.pointedPhysicalTime b p l s
  let w := F.pointedPhysicalTime b p l t
  let w' : Iio (0 : ℝ) :=
    ⟨w,(show (w : ℝ) < b from F.pointedPhysicalTime_lt_pole b p l t).trans_le hb⟩
  let v' : Iio (w' : ℝ) := ⟨v,MetricFlow.parabolicPreTime_lt_iff.mpr hst⟩
  let x := steadyPoint e b p l t q
  let τ := (w : ℝ) - v
  let Δ := (t : ℝ) - s
  let μ := (backwardProbabilityIn (negativeCoordinates F e hI) w' x v' : Measure X)
  let ν := (R).flow.kernel s t hst.le q
  let Z := fun y => f y - (f x + E * τ)
  let B := ∫ y, (Z y) ^ 2 ∂μ
  let Y := pointedCenteredPotential F e b p l f E (s := s) q
  let A := ∫ y, (Y y) ^ 2 ∂ν
  have hl : (l : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
  have hτ : 0 ≤ τ := sub_nonneg.mpr v'.2.le
  have htime : τ = Δ / (l : ℝ)^2 := by
    change (↑t - -((l:ℝ)^2 * b))/(l:ℝ)^2 - (↑s - -((l:ℝ)^2 * b))/(l:ℝ)^2 = _
    dsimp only [Δ]
    ring
  have hscale : (l : ℝ)^2 * τ = Δ := by rw [htime]; field_simp
  have hZ : Measurable Z := hm.sub_const _
  have hmap : ν.map (steadyPoint e b p l s) = μ := map_steadyPoint_kernel F e hI b p l hst hb q
  have hY : Measurable (steadyPoint e b p l s) :=
    (e v).symm.continuous.measurable.comp (F.measurable_pointedPhysicalPoint b p l s)
  have heq (y) : (Y y)^2 = (l : ℝ)^2 * (Z (steadyPoint e b p l s y))^2 := by
    change ((l:ℝ)*f _ - ((l:ℝ)*f x + E*Δ/(l:ℝ)))^2 = (l:ℝ)^2*(f _ - (f x+E*τ))^2
    rw [htime]
    field_simp [hl]
  obtain ⟨hi,hbnd⟩ := hvariance w' v' x
  change Integrable (fun y => (Z y)^2) μ at hi
  change B ≤ 2*E*τ at hbnd
  have h4 := hi.const_mul ((l:ℝ)^2)
  rw [← hmap] at h4
  have hme := (hZ.pow_const 2).const_mul ((l:ℝ)^2)
  have htransfer := (integrable_map_measure hme.aestronglyMeasurable hY.aemeasurable).mp h4
  have hA : A = (l:ℝ)^2*B := by
    dsimp only [A]
    simp only [heq]
    rw [← integral_map hY.aemeasurable hme.aestronglyMeasurable,hmap,integral_const_mul]
  have hlow := secondMoment_lower_of_gaussian_phase μ Z hZ hi
    (mul_nonneg ((hR x).1.trans (hR x).2) hτ) (C := 2 * Real.log (1+τ/2*Rc x)) (fun a => by
      have heq' (y) : Z y = f y - f x - E*τ := by dsimp only [Z]; ring
      simp only [heq']
      rw [show -(a^2*(E*τ)) = -(a^2)*E*τ by ring]
      rw [show (2*Real.log (1+τ/2*Rc x))*a^2 = 2*a^2*Real.log (1+τ/2*Rc x) by ring]
      exact hfourier w' v' x a)
  change 2 * (E*τ) - 2 * (2 * Real.log (1+τ/2*Rc x)) ≤ B at hlow
  have hg := gaussian_error_le_linear l.coe_nonneg hτ (hR x).1 (hR x).2 hscale.le 1
  norm_num only [one_mul, one_pow, mul_one] at hg
  change Integrable (fun y => (Y y)^2) ν ∧ 2*E*Δ-A ∈ Icc 0 (8 * Real.sqrt (Δ*E/2) * (l:ℝ))
  refine ⟨?_,?_,?_⟩
  · simp only [heq]
    exact htransfer
  · rw [hA,← hscale]
    nlinarith only [mul_le_mul_of_nonneg_left hbnd (sq_nonneg (l:ℝ))]
  · rw [hA]
    rw [← hscale] at hg ⊢
    nlinarith only [mul_le_mul_of_nonneg_left hlow (sq_nonneg (l:ℝ)),hg]


/-- The uniform second-moment deficit vanishes for arbitrary moving poles
when the positive length scales tend to zero at fixed elapsed time. -/
theorem tendsto_secondMoment_of_scale_error {ι : Type*} {L : Filter ι}
    {a : ι → ℝ≥0} (hl : Tendsto (fun i => (a i : ℝ)) L (𝓝 0))
    {V : ι → ℝ} {E Δ : ℝ} (hh : ∀ᶠ i in L,
      2 * E * Δ - V i ∈ Icc 0 (8 * Real.sqrt (Δ * E / 2) * (a i : ℝ))) :
    Tendsto V L (𝓝 (2 * E * Δ)) := by
  have hlim : Tendsto (fun i => 8 * Real.sqrt (Δ * E / 2) * (a i : ℝ)) L (𝓝 0) := by
    simpa using hl.const_mul (8 * Real.sqrt (Δ * E / 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds
    (hh.mono fun i hi => show 2 * E * Δ - 8 * Real.sqrt (Δ * E / 2) * (a i : ℝ) ≤ V i by
      linarith only [hi.2]) (hh.mono fun _ hi => by linarith only [hi.1])
  simpa using (tendsto_const_nhds (x := 2 * E * Δ)).sub hlim

end BryantBlueprint.SphericalEnd
