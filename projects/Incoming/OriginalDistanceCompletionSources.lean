/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDistanceCompletion
import OriginalMeanLimitSources

/-! # The true intrinsic distance to every completed pole -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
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

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

local notation "II" => 𝓘(ℝ, E)

open DifferentialGeometry.Geometry DifferentialGeometry.Integral.DivergenceTheorem
local notation "Sc" => C^∞⟮II, M; ℝ⟯

local notation "PP" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
local notation "Vec" => Cₛ^∞⟮II; E, (fun p : M => TangentSpace II p)⟯

/-- The same family realizes the distance from every center on W.
The whole proper time range is covered before the center and pole
are chosen. -/
def nativeDistanceMomentsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] [CompactSpace X]
    (G : Set X) (j : G → M) : Prop :=
  IsSolutionOn S → Dense G → ∀ (a T B K m n : ℝ), a < T → 0 ≤ B → 0 ≤ n →
    let g := S.family.metric
    let μ := fun t => riemannianVolumeMeasure II M (g t)
    let d : ℝ := Module.finrank ℝ E
    ∀ (W : TopologicalSpace.Opens M) (h : SmoothRiemannianMetric II W) (ι : W → X),
      (∀ z : G, ∃ y : W, j z = y.val ∧ ι y = z) →
      (∀ x y : W, edist (ι x) (ι y) ≤ riemannianEDistOf h x y) →
      CanonicalKahler.Hermitian h → nativeTerminalMetricLimit S T W h →
      nativeUniformOpenLog S a T W →
      ∀ (k : ∀ t, X → Lp ℝ 2 (μ t)) (ρ : X → ℝ → Sc)
        (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) (τ E₀ : ℝ → M → ℝ),
        let ν := fun z t => nativeRowMeasure (μ t) (k t z)
        let F := fun z t => normGradSqFun (g t) (fun x => Real.log (ρ z t x))
        (∀ t ∈ Ioo a T, nativeRegularClock S G j t T (k t) ∧
          CanonicalKahlerPotential.IsKahler (g t) ∧ (∀ᵐ x ∂μ t, x ∈ (W : Set M)) ∧
          (∀ x : W, τ t x = nativeMixedTrace ((g t).restrictOpen W) h x)) →
        (∀ s ∈ Ico a T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T ∧ nativeForcingHeat S s b T P) →
        (∀ z, nativeFixedPoleHeat a T (ν z) P ∧ nativeFisherFamily S a T B K m (ρ z) ∧
          ∀ t ∈ Ioo a T, ⇑(ρ z t) =ᵐ[μ t] k t z ∧ Integrable (F z t) (ν z t) ∧
            (T - t) * (∫ x, F z t x ∂ν z t) ≤ d / 2 + B * (T - t) ∧
            Integrable (τ t) (ν z t) ∧ nativeJointTraceBound t T n B (ν z) (E₀ t) τ) →
        ∃ (f : X → M → ℝ) (C : ℝ), 0 ≤ C ∧
          (∀ x, Measurable (f x) ∧ (∀ y, f x y ∈ Icc 0 C) ∧
            (∀ y : W, f x y = dist x (ι y))) ∧
          ∀ t ∈ Ioo a T, ∀ x z, Integrable (f x) (ν z t) ∧
            |(∫ y, f x y ∂ν z t) - dist x z| ≤
              4 * (16 * (n + B * (T - a) / 2) + (d + 2 * B * (T - a))) * Real.sqrt (T - t)

private lemma left_from_lag (T L : ℝ) (H : ℝ → ℝ)
    (hl : Tendsto (fun q => H (T - q)) (𝓝[>] 0) (𝓝 L)) :
    Tendsto H (𝓝[<] T) (𝓝 L) := by
  have ht : Tendsto (fun t => T - t) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hT : Tendsto (fun r : ℝ => r) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
      simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hT
    filter_upwards [Ioo_mem_nhdsLT (show T - 1 < T by linarith)] with t h
    exact sub_pos.mpr h.2
  simpa only [Function.comp_def, sub_sub_cancel] using hl.comp ht

/-- Extend the regular evaluation while the lag remains positive.
Choose measurable tests on the entire original carrier by zero extension. -/
theorem native_distance_moments {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D) {X : Type*} [MetricSpace X] [CompactSpace X]
    (G : Set X) (j : G → M) : nativeDistanceMomentsContract S G j := by
  classical
  intro hS hG a T B K m n ha hB hn g μ d W h ι hj hi hh hm ho k ρ P τ E₀ ν F
    hc hslab hdata
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace II M
  obtain ⟨C, v, hC, hv⟩ := native_intrinsic_tests W h ι hi
  let f := fun x => (W : Set M).piecewise (v x) (fun _ => 0)
  have he (x) (y : W) : f x y = dist x (ι y) := by
    rw [show f x y = v x y from piecewise_eq_of_mem _ _ _ y.property]
    exact (hv x).2.1 y
  have hm' (x) : Measurable (f x) := by
    have hu : ContinuousOn (v x) (W : Set M) :=
      fun y hy => ((hv x).2.2.1 ⟨y, hy⟩).continuousWithinAt
    exact hu.measurable_piecewise continuous_const.continuousOn W.isOpen.measurableSet
  have hb (x y) : f x y ∈ Icc 0 C := by
    by_cases hy : y ∈ (W : Set M)
    · rw [he x ⟨y, hy⟩]
      refine ⟨dist_nonneg, ?_⟩
      rw [← (hv x).2.1 ⟨y, hy⟩]
      exact (le_abs_self _).trans ((hv x).1 _)
    simp only [f, piecewise_eq_of_notMem _ _ _ hy]
    exact ⟨le_rfl, hC⟩
  have hf (x y) : |f x y| ≤ C := (abs_of_nonneg (hb x y).1).trans_le (hb x y).2
  have hq (q : ℝ) (hq' : q ∈ Ioo 0 (T - a)) : T - q ∈ Ioo a T :=
    ⟨by linarith only [hq'.2], sub_lt_self T hq'.1⟩
  have hreg := native_kahler_concentration S G j hS T (T - a) C W h k f
    (sub_pos.mpr ha) hC (fun z => by obtain ⟨y, hy, _⟩ := hj z; exact hy ▸ y.property)
    (by filter_upwards [Ioo_mem_nhdsLT ha] with t ht; exact (hc t ht).2.1) hm
    (fun q h => (hc _ (hq q h)).1) (fun x _ z => by
      obtain ⟨y, hy, hι⟩ := hj z
      rw [hy, he x y, hι]
      refine ⟨((hv x).2.2.1 y).congr ?_, rfl⟩
      filter_upwards [W.isOpen.mem_nhds y.property] with u hu
      exact (piecewise_eq_of_mem _ _ _ hu).symm)
    (fun x _ _ _ => ⟨(hm' x).aestronglyMeasurable, ae_of_all _ (hf x)⟩)
  have hfull (z t) (ht : t ∈ Ioo a T) : ∀ᵐ y ∂ν z t, y ∈ (W : Set M) := by
    have hd : ν z t ≪ μ t := withDensity_absolutelyContinuous _ _
    exact hd.ae_le (hc t ht).2.2.1
  let R := 4 * (16 * (n + B * (T - a) / 2) + (d + 2 * B * (T - a)))
  have hbound (x) (hx : x ∈ G) (z) (hz : z ∈ G) :
      ∀ t ∈ Ioo a T, |(∫ y, f x y ∂ν z t) - dist x z| ≤ R * Real.sqrt (T - t) := by
    obtain ⟨hν, hF, hu⟩ := hdata z
    refine native_regular_mean S hS a T B K m P (fun t => k t z) (ρ z) hν hslab hF
      (fun t ht => (hu t ht).1) hB (fun t ht => ⟨(hu t ht).2.1, (hu t ht).2.2.1⟩)
      W h τ E₀ n hn hh ho (fun t ht => ⟨(hc t ht).2.1, hfull z t ht,
        (hu t ht).2.2.2.1, (hc t ht).2.2.2, (hu t ht).2.2.2.2⟩)
      (f x) C (dist x z) hC (hf x) ?_ ?_
    · intro u w
      rw [he, he, ← (hv x).2.1 u, ← (hv x).2.1 w]
      exact (hv x).2.2.2.1 u w
    exact left_from_lag T _ (fun t => ∫ y, f x y ∂ν z t) (hreg x hx z hz)
  refine ⟨f, C, hC, fun x => ⟨hm' x, hb x, he x⟩, ?_⟩
  intro t ht
  obtain ⟨_, _, _, _, hμ, _, _, _, _, _, _, _, Q, L, _, hrow⟩ := (hc t ht).1
  have hν := native_row_measure (μ t) (Subtype.val : G → X) L (T - t) Q (k t) hrow
  have hi' (x) : Integrable (f x) (μ t) :=
    Integrable.of_bound (hm' x).aestronglyMeasurable C (ae_of_all _ (hf x))
  have hint (x z) := (hν z).2.2.2.2 _ (hi' x)
  have hcont (x) (_ : x ∈ G) : Continuous (fun z => ∫ y, f x y ∂ν z t) := by
    have hL : 0 ≤ L := (sq_nonneg _).trans (hrow.1 x).2.2
    refine (native_heat_l1 (μ t) (Subtype.val : G → X) L (T - t) Q (k t)
      hL hrow _ (hi' x)).1.congr ?_
    exact fun z => ((hν z).2.2.2.1 _).symm
  have hdist (x w z) : ∀ᵐ y ∂ν z t, |f x y - f w y| ≤ dist x w := by
    filter_upwards [hfull z t ht] with y hy
    rw [he x ⟨y, hy⟩, he w ⟨y, hy⟩]
    exact abs_dist_sub_le _ _ _
  intro x z
  exact ⟨hint x z, native_distance_completion G hG (fun z => ν z t) f
    (R * Real.sqrt (T - t)) (fun z => (hν z).1) hint hcont hdist
    (fun x hx z hz => hbound x hx z hz t ht) x z⟩

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_distance_moments))

end DifferentialGeometry.PDE.RicciFlow
end
