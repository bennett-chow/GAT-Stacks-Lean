/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted adaptation of Peng Lu's bounded trial comparison.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowForcing

/-! # Extending a terminal value by comparison with proper heat

A bounded residual on every proper slab, with one bound independent
of the right endpoint, gives one continuous approximation for each
fixed starting time. The terminal value is only needed on the labels.
-/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
open private forcing_step from RicciFlow.Geometry.Flow.RicciFlow.NativeRowForcing
namespace MMPCheck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]

/-- The singular endpoint is reached only after applying the two signs
of the comparison principle on a proper slab. -/
theorem heat_trial {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {s T C : ℝ} (hst : s < T)
    {P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ}
    (hp : ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P)
    (W : ℝ → C^∞⟮I, M; ℝ⟯) (hc : 0 ≤ C)
    (hb : ∀ b ∈ Ioo s T, nativeBoundedTrial s b T W ∧ ∀ r ∈ Ioc s b, ∀ x,
      |deriv (fun t => W t x) r - ΔG (S.family.metric r) (W r) x| ≤ C)
    {N L : Type*} [TopologicalSpace N] (j : L → M) (q : L → N) (u : N → ℝ)
    (hl : ∀ x, Tendsto (fun t => W t (j x)) (𝓝[<] T) (𝓝 (u (q x))))
    (ht : ∀ f : M →ᵇ ℝ, ∃ A : N → ℝ, Continuous A ∧ ∀ x,
      Tendsto (fun t => P s t f (j x)) (𝓝[<] T) (𝓝 (A (q x)))) :
    ∃ A : N → ℝ, Continuous A ∧ ∀ x, |u (q x) - A (q x)| ≤ C * (T - s) := by
  obtain ⟨b₀, hb₀⟩ := exists_between hst
  obtain ⟨B, hB⟩ := (hb b₀ hb₀).1.2.2
  let f := BoundedContinuousFunction.ofNormedAddCommGroup (W s) (W s).contMDiff.continuous B
    (fun x => by simpa only [Real.norm_eq_abs] using hB s ⟨le_rfl, hb₀.1.le⟩ x)
  obtain ⟨A, hA, ha⟩ := ht f
  refine ⟨A, hA, fun x => ?_⟩
  rw [abs_sub_comm]
  apply le_of_tendsto ((ha x).sub (hl x)).abs
  filter_upwards [Ioo_mem_nhdsLT hst] with b hb'
  obtain ⟨hg, he⟩ := hp b hb'
  obtain ⟨hw, hr⟩ := hb b hb'
  have bound (σ : ℝ) (hs : |σ| = 1) : σ * (P s b f (j x) - W b (j x)) ≤ C * (b - s) := by
    have z := forcing_step S hS hb'.2 le_rfl hb'.1 le_rfl hg he hw hw f
      (fun _ => rfl) σ 0 C 0 hc le_rfl (fun r h y => by
        have hm := neg_abs_le (σ * (deriv (fun t => W t y) r - ΔG (S.family.metric r) (W r) y))
        rw [abs_mul, hs, one_mul] at hm
        simp only [zero_mul, zero_sub, le_refl, and_true]
        exact (neg_le_neg (hr r h y)).trans hm) (j x)
    simpa using z
  refine le_trans (b := C * (b - s)) (abs_le.mpr ⟨?_, ?_⟩)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hb'.2.le _) hc)
  · change -(C * (b - s)) ≤ P s b f (j x) - W b (j x)
    linarith only [bound (-1) (by simp)]
  · simpa using bound 1 (by simp)
end MMPCheck
end
