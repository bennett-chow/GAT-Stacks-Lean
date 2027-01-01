/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSpatialCutoffDistribution

/-! # Operator-independent removal of a stationary singular set from weak tests -/

noncomputable section
open Set Filter Metric MeasureTheory
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing

/-- Cutoff removal only uses locality and additivity of the actual adjoint,
plus vanishing of its literal cutoff pairing. This separates the zeroth-order
potential from the distributional argument without changing the Weyl contract. -/
theorem weak_adjoint_test_extension_of_stationary_cutoffs
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ν : Measure E} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {Ω : Set (ℝ × E)} {S : Set E}
    (L : (ℝ × E → ℝ) → ℝ × E → ℝ) {u : ℝ × E → ℝ}
    (meas : AEStronglyMeasurable u ((volume : Measure ℝ).prod ν))
    (bounded : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ z ∈ K, ‖u z‖ ≤ B)
    (cont : ∀ ψ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ω → Continuous (L ψ))
    (locality : ∀ ψ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Ω → tsupport (L ψ) ⊆ tsupport ψ)
    (sub : ∀ φ η, ContDiff ℝ ∞ φ → ContDiff ℝ ∞ η → tsupport φ ⊆ Ω →
      L (fun z => φ z * (1 - η z)) = fun z => L φ z - L (fun y => φ y * η y) z)
    {h : ℕ → E → ℝ} {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (sh : ∀ n, ContDiff ℝ ∞ (h n))
    (one : ∀ n x, x ∈ thickening (r n) S → h n x = 1)
    (small : ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      Tendsto (fun n => ∫ z, u z * L (fun y => φ y * h n y.2) z
        ∂(volume : Measure ℝ).prod ν) atTop (𝓝 0))
    (weak : ∀ ψ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω \ (Prod.snd ⁻¹' closure S) →
      (∫ z, u z * L ψ z ∂(volume : Measure ℝ).prod ν) = 0) :
    ∀ φ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z, u z * L φ z ∂(volume : Measure ℝ).prod ν) = 0 := by
  let μ := (volume : Measure ℝ).prod ν
  have integrable (ψ : ℝ × E → ℝ) (sψ : ContDiff ℝ ∞ ψ)
      (compact : HasCompactSupport ψ) (inside : tsupport ψ ⊆ Ω) :
      Integrable (fun z => u z * L ψ z) μ := by
    have cl := cont ψ sψ inside
    have sl := locality ψ sψ inside
    have kl := compact.isCompact.of_isClosed_subset (isClosed_tsupport _) sl
    obtain ⟨B,bd⟩ := bounded _ kl (sl.trans inside)
    have iu : IntegrableOn u (tsupport (L ψ)) μ :=
      (integrableOn_const (μ := μ) kl.measure_lt_top.ne (C := B)).mono'
        (meas.mono_measure Measure.restrict_le_self)
        (ae_restrict_of_forall_mem kl.measurableSet bd)
    have hi := iu.mul_continuousOn cl.continuousOn kl
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero hi
    intro z hz
    rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  intro φ sφ compact inside
  let η (n : ℕ) := fun z : ℝ × E => h n z.2
  have se n : ContDiff ℝ ∞ (η n) := (sh n).comp contDiff_snd
  let good (n : ℕ) := fun z => φ z * (1 - η n z)
  have sg n : ContDiff ℝ ∞ (good n) := sφ.mul (contDiff_const.sub (se n))
  have support n : tsupport (good n) ⊆ Ω \ (Prod.snd ⁻¹' closure S) := by
    intro z hz
    refine ⟨inside (tsupport_mul_subset_left hz),?_⟩
    intro bad
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    have near := (isOpen_thickening.preimage continuous_snd).mem_nhds
      (show z ∈ Prod.snd ⁻¹' thickening (r n) S from
        closure_subset_thickening (hr n) S bad)
    filter_upwards [near] with y hy
    simp [good,η,one n _ hy]
  have eq n : (∫ z, u z * L φ z ∂μ) =
      ∫ z, u z * L (fun y => φ y * η n y) z ∂μ := by
    have zero := weak (good n) (sg n) compact.mul_right (support n)
    have ident : (fun z => u z * L (good n) z) =
        fun z => u z * L φ z - u z * L (fun y => φ y * η n y) z := by
      funext z
      rw [show L (good n) = _ from sub φ (η n) sφ (se n) inside,mul_sub]
    rw [ident,integral_sub (integrable φ sφ compact inside)
      (integrable _ (sφ.mul (se n)) compact.mul_right
        (tsupport_mul_subset_left.trans inside))] at zero
    exact sub_eq_zero.mp zero
  exact tendsto_nhds_unique tendsto_const_nhds
    ((small φ sφ compact inside).congr fun n => (eq n).symm)

end RicciFlow.VolumeDichotomy.Closing
