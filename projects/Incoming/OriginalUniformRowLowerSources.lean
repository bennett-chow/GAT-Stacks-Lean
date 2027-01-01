/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeUniformRowLower
import OriginalRetainedHeatMassSources

/-! # Testing the completed rows on separated source intervals -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Riemannian
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : IsManifold 𝓘(ℝ, E) ∞ M := ComplexManifold.realIsManifold
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)

/-- A single intermediate gap suffices for a uniform lower integral
bound over every pole and every source clock in the prescribed slab. -/
def nativeSeparatedRowTestsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) : Prop :=
  CompactSpace X → IsSolutionOn S → ∀ (α a b r T B K₀ m : ℝ)
    (φ v : ℝ → C^∞⟮II, M; ℝ⟯), α < a → a ≤ b → b < r → r < T → 0 ≤ B → 0 < K₀ → 0 ≤ m →
    nativeAffinePotentialPath S α T φ v →
    (∀ t ∈ Icc a r, ∀ x, -B ≤ S.scalar t x) → nativeVarianceGeometry S α T →
    nativeScalarSmoothing S a T (fun s t => K₀ / (t - s) ^ m) (fun s => K₀ / (T - s) ^ m) →
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    ∀ (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (k : ∀ t, X → Lp ℝ 2 (μ t)),
      (∀ s ∈ Ico a T, ∀ c ∈ Ioo s T, nativeForcingSlab S s c T ∧ nativeForcingHeat S s c T P) →
      (∀ z, nativeFixedPoleHeat a T (fun t => nativeRowMeasure (μ t) (k t z)) P) →
      (∃ (J : G → (M →ᵇ ℝ) → ℝ) (K : ℝ), nativeHeatRowFamily (μ r)
        (Subtype.val : G → X) K (T - r) J (k r)) →
      (∀ z, ∀ᵐ x ∂μ r, 0 < k r z x) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ s ∈ Icc a b, ∀ f : M →ᵇ ℝ, (∀ x, 0 ≤ f x) → ∀ z,
        ε * (∫ x, f x ∂μ s) ≤ ∫ x, f x ∂nativeRowMeasure (μ s) (k s z)

open private slice_cont from RicciFlow.Geometry.Flow.RicciFlow.NativeHessianAction

/-- The same intermediate densities work for every earlier bounded
continuous nonnegative test, including at the first source clock. -/
theorem native_separated_row_tests {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] (G : Set X) :
    nativeSeparatedRowTestsContract S G := by
  intro compact hS α a b r T B K₀ m φ v hα hab hbr hr hB hK hm hφ hR hg hsm μ P k
    hforce hν hrow hp
  have har := hab.trans_lt hbr
  obtain ⟨D₀, hD, hret⟩ :=
    native_retention_from_geometry S hS α a r T B φ v hα har hr hB hφ hR hg
  obtain ⟨_, _, _, _, _, _, hfin, _⟩ := (hg.2 a r hα har hr).1.2.2
  have : IsFiniteMeasure (μ r) := (hfin r ⟨har.le, le_rfl⟩).1
  obtain ⟨J, K, hrow⟩ := hrow
  have hgap := sub_pos.mpr hbr
  obtain ⟨ε, hε, htest⟩ := native_uniform_row_lower (μ r) (k r) hp
    (Real.sqrt (2 * (T - r)))⁻¹ (by positivity) (fun z w => by
      simpa only [div_eq_mul_inv, mul_comm] using (hrow.2.2 z w).1)
    (K₀ / (r - b) ^ m) D₀ (by positivity) hD
  refine ⟨ε, hε, ?_⟩
  intro s hs f hf z
  have hsr := hs.2.trans_lt hbr
  have hsT : s ∈ Ico a T := ⟨hs.1, hsr.trans hr⟩
  obtain ⟨U, hU, he, hupper⟩ := (hsm s hsT).2.2 f
  have htrace := native_continuous_heat_trace S hS s T (fun c hc => (hforce s hsT c hc).1)
  have hnon := ((htrace.2 _ (htrace.1 0)).2.2 U hU).2 (fun x => by
    rw [he]
    exact hf x)
  have hle := ((htrace.2 U hU).2.2 _ (htrace.1 ‖f‖)).2 (fun x => by
    rw [he]
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x))
  have heq := native_smooth_row_testing S hS a s r T (fun t => nativeRowMeasure (μ t) (k t z))
    P hs.1 hsr hr (hν z) (hforce s hsT) f U hU he
  obtain ⟨u, hu, heu⟩ := hU.2.1
  have hsub : Icc s r ⊆ Ico s T := fun _ h => ⟨h.1, h.2.trans_lt hr⟩
  have hmass := hret s ⟨hs.1, hsr⟩ U u ‖f‖ (norm_nonneg _)
    (hU.1.mono (prod_mono_left hsub)) hu (fun t ht => heu t ⟨ht.1, ht.2.trans_lt hr⟩)
    (fun t ht x => ⟨hnon t (hsub ht) x, hle t (hsub ht) x⟩)
  rw [he] at hmass
  have hi : Integrable (U r) (μ r) := by
    refine (integrable_const ‖f‖).mono'
      (slice_cont hU.1 (t := r) ⟨hsr.le, hr⟩).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hnon r ⟨hsr.le, hr⟩ x)]
    exact hle r ⟨hsr.le, hr⟩ x
  rw [← heq]
  refine htest _ (integral_nonneg hf) (U r) hi (fun x => ⟨hnon r ⟨hsr.le, hr⟩ x, ?_⟩) hmass z
  exact (hupper hf r ⟨hsr, hr⟩ x).trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left hK.le (by positivity)
      (Real.rpow_le_rpow hgap.le (sub_le_sub_left hs.2 r) hm)) (integral_nonneg hf))

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_separated_row_tests))

end DifferentialGeometry.PDE.RicciFlow
end
