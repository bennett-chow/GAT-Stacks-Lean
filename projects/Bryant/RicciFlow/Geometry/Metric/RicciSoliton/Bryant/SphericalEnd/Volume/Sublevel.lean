/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Volume.Density
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Volume.RadialIntegral

/-! # Cubic growth of the canonical Riemannian volume of potential sublevels -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint Metric
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace BryantBlueprint.NormalEndChart
local notation "V" => Euc 4
local notation "I₄" => 𝓘(ℝ, V)
local notation "∞₄" => comap (norm : V → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

private theorem image_norm_band (A : Set ℝ) (hA : A ⊆ Ioi C.start) :
    C.chart '' ((norm : V → ℝ) ⁻¹' A) = f ⁻¹' A := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := (C.source_iff x).mpr (hA hx)
    simpa only [mem_preimage, C.potential_eq x hx'] using hx
  · intro hp
    have hy : p ∈ C.chart.target := C.target_eq ▸ hA hp
    have hx := C.chart.map_target hy
    refine ⟨C.chart.symm p, ?_, C.chart.right_inv hy⟩
    have hlevel : f p = ‖(C.chart.symm p : V)‖ :=
      (congrArg f (C.chart.right_inv hy)).symm.trans (C.potential_eq (C.chart.symm p) hx)
    exact (congrArg (fun t : ℝ => t ∈ A) hlevel).mp hp

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable [T2Space M] [SigmaCompactSpace M]

/-- One finite sublevel extending into the chart suffices: every bounded annulus
farther out is the continuous image of a compact Euclidean shell. -/
theorem finite_sublevels_of_finite_sublevel {a : ℝ} (ha : C.start < a)
    (hfin : riemannianVolumeMeasure I₄ M g {p | f p ≤ a} ≠ ⊤) (s : ℝ) :
    riemannianVolumeMeasure I₄ M g {p | f p ≤ s} ≠ ⊤ := by
  let μ := riemannianVolumeMeasure I₄ M g
  let B := (norm : V → ℝ) ⁻¹' Icc a s
  have hB : IsCompact B := by
    apply (isCompact_closedBall (0 : V) s).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
    exact fun x hx => by simpa using hx.2
  have hsub : B ⊆ C.chart.source := fun x hx => (C.source_iff x).mpr (ha.trans_le hx.1)
  have hc := hB.image_of_continuousOn (C.chart.contMDiffOn_toFun.continuousOn.mono hsub)
  have he := C.image_norm_band (Icc a s) (fun _ hx => ha.trans_le hx.1)
  change IsCompact (C.chart '' B) at hc
  change C.chart '' B = _ at he
  rw [he] at hc
  have : IsLocallyFiniteMeasure μ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hsplit : {p : M | f p ≤ s} ⊆ {p | f p ≤ a} ∪ f ⁻¹' Icc a s := by
    intro p hp
    exact (le_total (f p) a).elim Or.inl (fun hp' => Or.inr ⟨hp', hp⟩)
  exact ((measure_mono hsplit).trans_lt
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hfin.lt_top, hc.measure_lt_top⟩))).ne

/-- Uniform roundness of one fixed normal chart and scalar decay yield the cubic
sublevel estimate for the actual Riemannian volume, including on a regular
exterior whose inner end has finite volume. -/
theorem UniformRoundLimit.sublevel_volume (hr : C.UniformRoundLimit)
    (hR : Tendsto (fun x => metricScalarAt g (C.chart x)) ∞₄ (𝓝 0))
    {a : ℝ} (ha : C.start < a)
    (hfin : riemannianVolumeMeasure I₄ M g {p | f p ≤ a} ≠ ⊤) :
    ∃ K ≥ 0, ∀ᶠ n : ℕ in atTop, (riemannianVolumeMeasure I₄ M g).real
      {p | f p ≤ n + 1} ≤ K * (n + 1 : ℝ) ^ 3 := by
  let μ := riemannianVolumeMeasure I₄ M g
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_comap.mp (hr.volumeDensity_le C hR))
  let S := max C.start T + 1
  have hs : C.start < S := (le_max_left ..).trans_lt (lt_add_one _)
  have ht : T < S := (le_max_right ..).trans_lt (lt_add_one _)
  let U := {p : M | f p ≤ S}
  have hU : μ U ≠ ⊤ := C.finite_sublevels_of_finite_sublevel ha hfin S
  let L := 4 * (volume : Measure V).real (ball 0 1) * 128 / 3
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨μ.real U + L, add_nonneg ENNReal.toReal_nonneg hL, .of_forall ?_⟩
  intro n
  let t : ℝ := n + 1
  have ht₁ : 1 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let B := (norm : V → ℝ) ⁻¹' Ioc S t
  have hB : MeasurableSet B := measurableSet_Ioc.preimage continuous_norm.measurable
  have hsource : B ⊆ C.chart.source := fun x hx => (C.source_iff x).mpr (hs.trans hx.1)
  let A := f ⁻¹' Ioc S t
  have he : C.chart '' B = A := C.image_norm_band _ (fun r h => hs.trans h.1)
  have hav : μ A = ∫⁻ x in B, ENNReal.ofReal (C.volumeDensity x) ∂volume := by
    have h := riemVol_param_lint g (massChartC1 C.chart) (fun _ => 1) hB hsource
    have hd := C.lint_volumeDensity B (fun _ => 1)
    simp only [mul_one, lintegral_const, Measure.restrict_apply_univ, one_mul] at hd h
    change μ (C.chart '' B) = ∫⁻ x in B, ENNReal.ofReal (paramDensity g C.chart x) ∂modelHaar at h
    rw [← he, h, hd]
  let F := (Ioc 0 t).indicator (fun r : ℝ => 128 / r)
  have hM : μ A ≤ ENNReal.ofReal (L * t ^ 3) := by
    rw [hav]
    calc
      _ ≤ ∫⁻ x in B, ENNReal.ofReal (F ‖x‖) ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) hB] with x hx
        have hh : ‖x‖ ∈ Ioc 0 t := ⟨C.start_pos.trans (hs.trans hx.1), hx.2⟩
        rw [show F ‖x‖ = 128 / ‖x‖ from indicator_of_mem hh _]
        exact ENNReal.ofReal_le_ofReal (hT _ (ht.trans hx.1).le x rfl)
      _ ≤ _ := (setLIntegral_le_lintegral B _).trans_eq
        (lintegral_inverse_radius (volume : Measure V) (zero_le_one.trans ht₁) (by norm_num))
  have hA : μ A ≠ ⊤ := (hM.trans_lt ENNReal.ofReal_lt_top).ne
  have hsplit : {p : M | f p ≤ t} ⊆ U ∪ A := by
    intro p hp
    exact (le_or_gt (f p) S).elim Or.inl (fun hp' => Or.inr ⟨hp', hp⟩)
  have ht₃ : 1 ≤ t ^ 3 := one_le_pow₀ ht₁
  change μ.real {p | f p ≤ t} ≤ (μ.real U + L) * t ^ 3
  calc
    _ ≤ μ.real U + μ.real A := by
      apply (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hU, hA⟩)
        ((measure_mono hsplit).trans (measure_union_le _ _))).trans_eq
      exact ENNReal.toReal_add hU hA
    _ ≤ μ.real U + L * t ^ 3 := by
      gcongr
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hM).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hL (pow_nonneg (zero_le_one.trans ht₁) _)))
    _ ≤ _ := by rw [add_mul]; gcongr; exact le_mul_of_one_le_right ENNReal.toReal_nonneg ht₃

end BryantBlueprint.NormalEndChart
