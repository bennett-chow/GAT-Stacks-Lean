/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeEntropyRate

/-! # Compact entropy evolution on the moving metric -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.DivergenceTheorem

local notation "Sc" => C^∞⟮I, M; ℝ⟯

attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The exact time integral between any two proper physical clocks. -/
def nativeCompactEntropyContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : Prop :=
  IsSolutionOn S → ∀ (a T B K d : ℝ) (ρ : ℝ → Sc), Ioo a T ⊆ D.regular →
    nativeFisherFamily S a T B K d ρ →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure I M (g t)
    ∀ s b : ℝ, a < s → s < b → b < T → ∀ χ : Sc, HasCompactSupport χ →
      let R := fun t => ∫ x, nativeEntropyRate (g t) (ρ t) χ x ∂μ t
      let H := fun t => ∫ x, χ x ^ 2 * (ρ t x * Real.log (ρ t x) - ρ t x) ∂μ t
      IntegrableOn R (Ioc s b) ∧ (∫ t in Ioc s b, R t) = H b - H s

open private energy_ftc from RicciFlow.Geometry.Flow.RicciFlow.NativeScalarAction
open private cutRate from RicciFlow.Geometry.Flow.RicciFlow.NativeSlabComparison

private lemma unshift_rate {s b : ℝ} (h : s < b) (R : ℝ → ℝ)
    (hi : Integrable (fun r => R (s + r)) (timeMeasure (b - s))) :
    IntegrableOn R (Ioc s b) ∧
    (∫ t in Ioc s b, R t) = ∫ r, R (s + r) ∂timeMeasure (b - s) := by
  have hd := sub_nonneg.mpr h.le
  have hj : IntervalIntegrable (fun r => R (s + r)) volume 0 (b - s) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hd).mpr hi
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le h.le).mp
    apply (IntervalIntegrable.comp_add_left_iff (c := s) (by finiteness)).mp
    rwa [sub_self]
  · rw [timeMeasure, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hd,
      intervalIntegral.integral_comp_add_left, add_zero, add_sub_cancel,
      intervalIntegral.integral_of_le h.le]

omit [T2Space M] [SigmaCompactSpace M] in
private lemma rate_identity (g : SmoothRiemannianMetric I M) (ρ V : ℝ → Sc) (χ : Sc)
    {a T t : ℝ} (ht : t ∈ Ioo a T) (x : M) (hp : 0 < ρ t x)
    (hk : HasDerivAt (fun r => ρ r x)
      (-ΔG g (ρ t) x + metricScalarAt g x * ρ t x) t)
    (hv : ∀ r ∈ Ioo a T, V r x = ρ r x * Real.log (ρ r x) - ρ r x) :
    cutRate g V (χ * χ) 0 t x = nativeEntropyRate g (ρ t) χ x := by
  have he : (fun r => V r x) =ᶠ[𝓝 t] (fun r => ρ r x * Real.log (ρ r x) - ρ r x) :=
    by filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr using hv r hr
  have hd := ((hk.mul (hk.log hp.ne')).sub hk).congr_of_eventuallyEq he
  rw [cutRate, hd.deriv, hv t ht, nativeEntropyRate]
  change χ x * χ x * _ = _
  field_simp
  ring

/-- Integrate the rate on a compact support before any singular limit. -/
theorem native_compact_entropy {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) : nativeCompactEntropyContract S := by
  classical
  intro hS a T B K d ρ hu hρ g μ s b ha hs hb χ hc R H₀
  have hp (t : ℝ) (ht : t ∈ Ioo a T) (x : M) : 0 < ρ t x :=
    ((hρ.2.1 t ht).2 x).1.1
  let l (t : ℝ) (ht : t ∈ Ioo a T) : Sc := ⟨fun x => Real.log (ρ t x), fun x =>
    (Real.contDiffAt_log.mpr (hp t ht x).ne').contMDiffAt.comp x ((ρ t).contMDiff x)⟩
  let V := fun t => if ht : t ∈ Ioo a T then ρ t * l t ht - ρ t else (0 : Sc)
  have he (t : ℝ) (ht : t ∈ Ioo a T) (x : M) :
      V t x = ρ t x * Real.log (ρ t x) - ρ t x := by
    unfold V
    rw [dite_eq_left ht]
    rfl
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M => V p.1 p.2) (Ioo a T ×ˢ univ) := by
    have hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
        (fun p : ℝ × M => Real.log (ρ p.1 p.2)) (Ioo a T ×ˢ univ) := by
      intro p h
      exact (Real.contDiffAt_log.mpr (hp p.1 h.1 p.2).ne').contMDiffAt.comp_contMDiffWithinAt
        p (hρ.1 p h)
    exact ((hρ.1.mul hh).sub hρ.1).congr fun p h => he p.1 h.1 p.2
  have ht (r) (hr : r ∈ Icc 0 (b - s)) : s + r ∈ Ioo a T :=
    ⟨ha.trans_le (le_add_of_nonneg_right hr.1), by linarith only [hr.2, hb]⟩
  have hχ : HasCompactSupport (χ * χ : Sc) := hc.mul_right (f' := (χ : M → ℝ))
  obtain ⟨hi, hi'⟩ := energy_ftc S hS isOpen_Ioo hu V hv 0 (sub_pos.mpr hs) ht (χ * χ) hχ
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, add_zero, add_sub_cancel] at hi hi'
  let W := fun t => ∫ x, cutRate (g t) V (χ * χ) 0 t x ∂μ t
  have hw : (fun r => W (s + r)) =ᵐ[timeMeasure (b - s)] fun r => R (s + r) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    apply integral_congr_ae
    filter_upwards [] with x
    exact rate_identity _ ρ V χ (ht r hr) x (hp _ (ht r hr) _)
      (((hρ.2.1 _ (ht r hr)).2 x).2) (fun t h => he t h x)
  have hend (t) (h : t ∈ Ioo a T) :
      (∫ x, (χ * χ : Sc) x * V t x ∂μ t) = H₀ t := by
    apply integral_congr_ae
    filter_upwards [] with x
    change (χ x * χ x) * V t x = χ x ^ 2 * _
    rw [he t h x, sq]
  obtain ⟨hj, heq⟩ := unshift_rate hs R (Integrable.congr hi hw)
  refine ⟨hj, heq.trans ((integral_congr_ae hw.symm).trans (hi'.trans ?_))⟩
  rw [hend b ⟨ha.trans hs, hb⟩, hend s ⟨ha, hs.trans hb⟩]

end DifferentialGeometry.PDE.RicciFlow
end
