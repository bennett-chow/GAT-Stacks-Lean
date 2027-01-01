/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted adaptation of Peng Lu and Bennett Chow's cutoff variance proof.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

open DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction Manifold ContDiff Topology
open private cutoff_product energy_under_cap from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCutoffVariance
open private unit_smoothing from RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz

namespace MMPCheck

noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "Sc" => C^∞⟮II, M; ℝ⟯

/-- The index is chosen before the probability row. Only a one-sided
energy estimate is needed. The cutoff cost is paid in the source volume. -/
theorem core_test (g : SmoothRiemannianMetric II M) (f : M →ᵇ ℝ)
    (hcore : nativeSlopeCore g f (fun _ => 1)) (K η : ℝ) (hη : 0 < η) :
    let μ := riemannianVolumeMeasure II M g
    IsFiniteMeasure μ →
    ∃ u : Sc, HasCompactSupport u ∧ ∀ ν : Measure M, IsProbabilityMeasure ν →
      ν ≤ ENNReal.ofReal K • μ →
      |(∫ x, f x ∂ν) - ∫ x, u x ∂ν| ≤ η / 4 ∧
      ∀ δ : ℝ, δ ≤ η / 2 → (∫ x, normGradSqFun g u x + δ ∂ν) ≤ 1 + η := by
  intro μ hμ
  obtain ⟨_, _, χ, hχ, hlim, heng, hv⟩ := hcore
  have hstart : Tendsto (fun a : ℝ => (1 + a) ^ 3) (𝓝[>] 0) (𝓝 1) := by
    have hz : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero, one_pow] using (hz.const_add 1).pow 3
  have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, a ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨a, ha, hsmall⟩ := (hpos.and
    (hstart.eventually (gt_mem_nhds (show (1 : ℝ) < 1 + η / 2 by linarith)))).exists
  obtain ⟨B, v, hB, hconv, hv'⟩ := hv a ha
  let u := fun j => χ j * v j
  let L := (1 + a) ^ 3
  let C := (1 + a⁻¹) * B ^ 2
  let R := (ENNReal.ofReal K).toReal
  have hC : 0 ≤ C := by
    have ha0 : 0 < a := ha.1
    unfold C
    positivity
  have hs (j : ℕ) : HasCompactSupport (u j) := (hχ j).1.mul_right
  have hprod (j : ℕ) : ∀ᵐ x ∂μ, |u j x| ≤ B ∧
      normGradSqFun g (u j) x ≤ L + C * normGradSqFun g (χ j) x := by
    filter_upwards [hv' j] with x hx
    simpa only [mul_one] using!
      cutoff_product g (χ j) (v j) x ha.1 hB zero_le_one ((hχ j).2 x) hx
  have herr : Tendsto (fun j => ∫ x, |f x - u j x| ∂μ) atTop (𝓝 0) := by
    have hh : Tendsto (fun j => ∫ x, |f x - u j x| ∂μ) atTop (𝓝 (∫ _ : M, (0 : ℝ) ∂μ)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖ + B)
        (fun j => (f.continuous.sub (u j).contMDiff.continuous).abs.aestronglyMeasurable)
        (integrable_const _)
      · intro j
        filter_upwards [hprod j] with x hx
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add (f.norm_coe_le_norm x) hx.1)
      filter_upwards [hlim, hconv] with x hx hy
      have ht : Tendsto (fun j => u j x) atTop (𝓝 (f x)) := by
        simpa only [one_mul] using! hx.mul hy
      simpa only [sub_self, abs_zero] using! (ht.const_sub (f x)).abs
    simpa only [integral_zero] using hh
  have hvlim : Tendsto (fun j => R * ∫ x, |f x - u j x| ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using herr.const_mul R
  have helim : Tendsto (fun j => L + C * (R * ∫ x, normGradSqFun g (χ j) x ∂μ))
      atTop (𝓝 L) := by
    simpa only [mul_zero, add_zero] using ((heng.const_mul R).const_mul C).const_add L
  change (1 + a) ^ 3 < 1 + η / 2 at hsmall
  obtain ⟨j, hval, hen⟩ := ((hvlim.eventually (gt_mem_nhds (show 0 < η / 4 by linarith))).and
    (helim.eventually (gt_mem_nhds hsmall))).exists
  change R * (∫ x, |f x - u j x| ∂μ) < η / 4 at hval
  change L + C * (R * ∫ x, normGradSqFun g (χ j) x ∂μ) < 1 + η / 2 at hen
  refine ⟨u j, hs j, ?_⟩
  intro ν hν hcap
  have hab : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hcap
  have hi : Integrable (u j) μ := (integrable_const B).mono'
    (u j).contMDiff.continuous.aestronglyMeasurable ((hprod j).mono fun _ hx => hx.1)
  have hi' : Integrable (u j) ν := (hi.smul_measure ENNReal.ofReal_ne_top).mono_measure hcap
  constructor
  · rw [← integral_sub (f.integrable ν) hi']
    have h := ((f.integrable μ).sub hi).abs.smul_measure (ENNReal.ofReal_ne_top (r := K))
    calc
      _ ≤ ∫ x, |f x - u j x| ∂ν := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := ν) (fun x => f x - u j x)
      _ ≤ ∫ x, |f x - u j x| ∂(ENNReal.ofReal K • μ) :=
        integral_mono_measure hcap (ae_of_all _ fun _ => abs_nonneg _) h
      _ ≤ η / 4 := by
        rw [integral_smul_measure, smul_eq_mul]
        exact hval.le
  intro δ hδ
  have hu := (energy_under_cap g ν hcap (u j) (hs j)).1
  obtain ⟨hχi, hχe⟩ := energy_under_cap g ν hcap (χ j) (hχ j).1
  have hgrad := integral_mono_ae hu ((integrable_const L).add (hχi.const_mul C))
    (Eventually.filter_mono hab.ae_le ((hprod j).mono fun _ hx => hx.2))
  simp only [Pi.add_apply, integral_add (integrable_const L) (hχi.const_mul C),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hgrad
  rw [integral_add hu (integrable_const δ), integral_const, probReal_univ, one_smul]
  have hbound := hgrad.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hχe hC))
  have henergy : (∫ x, normGradSqFun g (u j) x ∂ν) ≤ 1 + η / 2 := hbound.trans hen.le
  linarith only [henergy, hδ]

/-- Get the core from the open logarithm already used in the incoming flow. -/
theorem core_of_open_log {D : RealTimeInterval} (S : SolutionOn (I := II) (M := M) D)
    (W : TopologicalSpace.Opens M) (s b : ℝ) (hs : s < b)
    (hl : nativeOpenLogSlab S W b (b - s)) :
    let g := S.family.metric s
    let μ := riemannianVolumeMeasure II M g
    IsFiniteMeasure μ → (∀ᵐ x ∂μ, x ∈ (W : Set M)) →
    ∀ f : M →ᵇ ℝ, (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf g x y) →
      nativeSlopeCore g f (fun _ => 1) := by
  intro g μ hμ hW f hf
  exact native_open_slope S W s b hs hl hW f (fun _ => 1)
    ‖f‖ (norm_nonneg _) (fun x _ => f.norm_coe_le_norm x) (integrable_const _)
    (ae_of_all _ fun _ => zero_le_one) (unit_smoothing g W f hf)

end
end MMPCheck
