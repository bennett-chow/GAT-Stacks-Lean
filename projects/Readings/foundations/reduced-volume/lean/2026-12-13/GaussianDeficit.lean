/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ReducedVolume.EqualityRigidity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.ShortTime.ReducedVolumeLimit

/-!
# The two terms in the deficit of reduced volume

Using Perelman's bound on the reduced Jacobian along a minimizing ray, split
the initial unit Gaussian mass into the observed reduced volume, the decrease
of density on surviving rays, and the Gaussian mass of omitted directions.
The comparison is for the genuine reduced volume of a smooth closed Ricci flow.
-/

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman
open scoped ContDiff ENNReal

namespace RicciFlow.ReducedVolume

variable {E H M : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] {D : RealTimeInterval}

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

private theorem add_integrated_deficit {α : Type*} [MeasurableSpace α]
    {A : Set α} {μ : Measure α} {f g : α → ℝ≥0∞}
    (hA : MeasurableSet A) (hf : AEMeasurable f (μ.restrict A))
    (hle : ∀ v ∈ A, f v ≤ g v) :
    (∫⁻ v in A, f v ∂μ) + (∫⁻ v in A, g v - f v ∂μ) = ∫⁻ v in A, g v ∂μ := by
  rw [← lintegral_add_left' hf]
  exact setLIntegral_congr_fun hA (fun v hv ↦ add_tsub_cancel_of_le (hle v hv))

/-- Weighted-Jacobian loss on the remaining minimizing directions and the
Gaussian mass outside them account for the entire deficit from one. -/
theorem redVolume_add_gaussian_deficits
    (S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := M) D)
    (hS : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn S)
    (T : ℝ) (p : M) (τ : ℝ) (hτ : 0 < τ) (hslab : Icc (T - τ) T ⊆ D.regular) :
    let Ω := lInjDomain S T p τ
    let G := fun v : E ↦ ENNReal.ofReal (lSourceGaussian S T p v)
    let w := fun v : E ↦ ENNReal.ofReal (lReducedJacobian S T p v τ * lSourceDensity S T p)
    redVolume S T p τ + (∫⁻ v in Ω, G v - w v ∂modelHaar) +
      (∫⁻ v in Ωᶜ, G v ∂modelHaar) = 1 := by
  intro Ω G w
  have hΩ : MeasurableSet Ω := (lInj_isOpen S hS T p τ).measurableSet
  have hw : AEMeasurable w ((modelHaar (E := E)).restrict Ω) :=
    aemeasurable_ofReal_lReducedJacobian_mul_source S hS T p τ hτ
  have hle (v : E) (hv : v ∈ Ω) : w v ≤ G v := by
    apply ENNReal.ofReal_le_ofReal
    rw [lSourceGaussian_eq_metric_norm]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right (lReducedJacobian_le_gaussian S hS T p hτ hv)
        (lSourceDensity_pos S T p).le
  have hsum : (∫⁻ v in Ω, w v ∂modelHaar) + (∫⁻ v in Ω, G v - w v ∂modelHaar) =
      ∫⁻ v in Ω, G v ∂modelHaar :=
    add_integrated_deficit hΩ hw hle
  rw [redVolume_lint S hS T p τ hτ hslab]
  change (∫⁻ v in Ω, w v ∂modelHaar) + _ + _ = 1
  rw [hsum, lintegral_add_compl G hΩ]
  exact lSourceGaussian_mass S T p

/-- The decrease between two positive backward times splits into the change
of density on surviving rays and the earlier mass of the directions lost. -/
theorem redVolume_add_interval_deficits
    (S : DifferentialGeometry.PDE.RicciFlow.SolutionOn (I := I) (M := M) D)
    (hS : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn S)
    (T : ℝ) (p : M) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (hslab : Icc (T - t) T ⊆ D.regular) :
    let Ω := fun τ ↦ lInjDomain S T p τ
    let w := fun τ (v : E) ↦ ENNReal.ofReal (lReducedJacobian S T p v τ * lSourceDensity S T p)
    redVolume S T p t + (∫⁻ v in Ω t, w s v - w t v ∂modelHaar) +
      (∫⁻ v in Ω s \ Ω t, w s v ∂modelHaar) = redVolume S T p s := by
  intro Ω w
  have ht := hs.trans_le hst
  have hsub : Ω t ⊆ Ω s := by
    rintro v ⟨σ, hσ, hmin⟩
    exact ⟨σ, hst.trans_lt hσ, hmin⟩
  have hΩ : MeasurableSet (Ω t) := (lInj_isOpen S hS T p t).measurableSet
  have hle (v : E) (hv : v ∈ Ω t) : w t v ≤ w s v :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (lReducedJacobian_anti S hS T p hs hst hv) (lSourceDensity_pos S T p).le)
  have hsum := add_integrated_deficit hΩ
    (aemeasurable_ofReal_lReducedJacobian_mul_source S hS T p t ht) hle
  have hsplit := lintegral_inter_add_sdiff (μ := modelHaar (E := E)) (w s) (Ω s) hΩ
  rw [inter_eq_right.mpr hsub] at hsplit
  rw [redVolume_lint S hS T p t ht hslab,
    redVolume_lint S hS T p s hs ((Icc_subset_Icc_left (sub_le_sub_left hst T)).trans hslab)]
  change (∫⁻ v in Ω t, w t v ∂modelHaar) + _ + _ = ∫⁻ v in Ω s, w s v ∂modelHaar
  rw [hsum, hsplit]

end RicciFlow.ReducedVolume
