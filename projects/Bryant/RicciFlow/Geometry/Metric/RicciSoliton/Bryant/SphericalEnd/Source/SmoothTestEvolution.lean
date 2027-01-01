/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyHeatSupersolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.ScalarDichotomy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat
import DifferentialGeometry.Geometry.Operator.CutoffSupport

/-! # Short-time bounds for bounded tests on the unnormalized smooth steady source -/
noncomputable section
open Set Filter MeasureTheory Function Manifold Bamler
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped NNReal ENNReal Topology ContDiff Manifold
namespace BryantBlueprint.SmoothCylindricalModel
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
    [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates M G} {d : Iio (0 : ℝ) → M → M → ℝ≥0∞}

theorem integral_test_le_elapsed [MeasurableSpace M] [BorelSpace M] (H : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞) (fun _ u x =>
      laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
    (u : C^∞⟮I₄, M; ℝ⟯) {B : ℝ} (hu : ∀ x, u x ∈ Icc 0 B) (C : ℝ≥0)
    (hL : ∀ x, weightedLaplacian g (-f) u x ≤ C)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : M) :
    (∫ y, u y ∂(backwardProbabilityIn e t q s : Measure M)) ≤ u q + C * ((t : ℝ) - s) := by
  let : ConnectedSpace M := H.connected
  obtain ⟨E, hE, hen, _⟩ := H.exists_energy_and_gradient_bound
  let a : Iio (0 : ℝ) := ⟨s, (mem_Iio.mp s.2).trans (mem_Iio.mp t.2)⟩
  let V := fun r => u + ContMDiffMap.const ((C : ℝ) * (r - a))
  apply integral_le_of_smooth_compact_minorants (backwardProbabilityIn e t q s) u
    (fun x => (hu x).1) (fun x => (hu x).2)
  intro ψ hK hψ hle
  rw [integral_backwardProbabilityIn e t q s ψ.contMDiff.continuous]
  apply steady_kernelEvolution_le_supersolution g f H.complete H.steady (Real.sqrt_nonneg E)
    (fun x => (hen x).trans (Real.sq_sqrt hE).symm) H.scalar_nonneg he a t s.2
    (fun _ h => h.2.trans_lt t.2) V (fun _ _ => C) _ _ _ _ ψ.contMDiff hK hψ _
    t ⟨s.2.le, le_rfl⟩ q
  · change ContinuousOn (fun z : ℝ × M => u z.2 + (C : ℝ) * (z.1 - a)) _
    exact ((u.contMDiff.continuous.comp continuous_snd).add
      (continuous_const.mul (continuous_fst.sub continuous_const))).continuousOn
  · exact ⟨0, fun r hr x => add_nonneg (hu x).1 (mul_nonneg C.coe_nonneg (sub_nonneg.mpr hr.1))⟩
  · intro r _ x
    change HasDerivWithinAt (fun τ : ℝ => u x + (C : ℝ) * (τ - a)) (C : ℝ) _ r
    have hd := (((hasDerivAt_id r).sub_const (a : ℝ)).const_mul (C : ℝ)).const_add (u x)
    simpa only [id_eq, mul_one] using hd.hasDerivWithinAt (s := Icc (a : ℝ) t)
  · intro r _ x
    simpa only [V, weightedLaplacian_add, weightedLaplacian_const, add_zero] using hL x
  · intro x
    change ψ x ≤ u x + (C : ℝ) * ((a : ℝ) - a)
    simpa only [sub_self, mul_zero, add_zero] using hle x

theorem abs_test_sub_initial_le (H : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞) (fun _ u x =>
      laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
    (u : C^∞⟮I₄, M; ℝ⟯) {B : ℝ} (hu : ∀ x, u x ∈ Icc 0 B) (C : ℝ≥0)
    (hL : ∀ x, |weightedLaplacian g (-f) u x| ≤ C)
    (a t : Iio (0 : ℝ)) (hat : a < t) (q : M) :
    |kernelEvolutionIn e a u t q - u q| ≤ C * ((t : ℝ) - a) := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let s : Iio (t : ℝ) := ⟨a, hat⟩
  let μ := (backwardProbabilityIn e t q s : Measure M)
  let v : C^∞⟮I₄, M; ℝ⟯ := ContMDiffMap.const B + (-1 : ℝ) • u
  have hv (x : M) : v x = B - u x := by change B + -1 * u x = _; ring
  have hLv (x : M) : weightedLaplacian g (-f) v x ≤ C := by
    simpa only [v, weightedLaplacian_add, weightedLaplacian_const, weightedLaplacian_const_smul,
      zero_add, neg_one_mul] using (neg_le_abs (weightedLaplacian g (-f) u x)).trans (hL x)
  have hlow := H.integral_test_le_elapsed he v (B := B) (fun x => hv x ▸
    ⟨sub_nonneg.mpr (hu x).2, sub_le_self _ (hu x).1⟩) C hLv t s q
  have hhigh := H.integral_test_le_elapsed he u hu C (fun x => (le_abs_self _).trans (hL x)) t s q
  have hI : Integrable (u : M → ℝ) μ :=
    Integrable.of_bound u.contMDiff.continuous.aestronglyMeasurable B
      (Eventually.of_forall fun x => by simpa [abs_of_nonneg (hu x).1] using (hu x).2)
  simp only [hv] at hlow
  change (∫ y, B - u y ∂μ) ≤ B - u q + (C : ℝ) * ((t : ℝ) - a) at hlow
  rw [integral_sub (integrable_const _) hI, integral_const] at hlow
  have hμ : μ.real univ = 1 := by simp [μ, Measure.real]
  rw [hμ, one_smul] at hlow
  change (∫ y, u y ∂μ) ≤ u q + (C : ℝ) * ((t : ℝ) - a) at hhigh
  rw [show kernelEvolutionIn e a u t q = ∫ y, u y ∂μ from
    (integral_backwardProbabilityIn e t q s u.contMDiff.continuous).symm, abs_le]
  constructor <;> linarith

/-- A single compact test has one initial-time estimate at all poles and all negative times. -/
theorem exists_initial_test_time_bound (H : SmoothCylindricalModel g f)
    (he : IsGeometricPresentation e d (ContMDiff I₄ 𝓘(ℝ) ∞) (fun _ u x =>
      laplacian (LeviCivita g) g u x + g.inner x (gradFun g f x) (gradientFun g u x)))
    (φ : C^∞⟮I₄, M; ℝ⟯) (hK : HasCompactSupport (φ : M → ℝ)) (hn : ∀ x, 0 ≤ φ x) :
    ∃ C : ℝ≥0, ∀ (a t : Iio (0 : ℝ)), a < t → ∀ x,
      |kernelEvolutionIn e a φ t x - φ x| ≤ (C : ℝ) * ((t : ℝ) - a) := by
  have hL : HasCompactSupport (weightedLaplacian g (-f) φ) := by
    apply HasCompactSupport.intro hK
    intro p hp
    obtain ⟨h₁, h₂⟩ := laplacian_gradient_eq_zero_of_eventuallyEq_const
      (LeviCivita g) g (notMem_tsupport_iff_eventuallyEq.mp hp)
    rw [← steadyHeatOperator_eq_weighted, h₁, h₂, map_zero, add_zero]
  obtain ⟨C, hC⟩ := (hL.isCompact_range (weightedLaplacian_contMDiff g (-f) φ).continuous)
    |>.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  obtain ⟨B, hB⟩ := (hK.isCompact_range φ.contMDiff.continuous).bddAbove
  let c : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  exact ⟨c, fun a t hat x => H.abs_test_sub_initial_le he φ
    (fun y => ⟨hn y, hB (mem_range_self y)⟩) c
    (fun y => (hC _ ⟨y, rfl⟩).trans (le_max_left _ _)) a t hat x⟩

end BryantBlueprint.SmoothCylindricalModel
