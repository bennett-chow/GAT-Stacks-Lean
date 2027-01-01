/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeLongitudinalHeat
import OriginalGradientEdgeSources

/-! # Longitudinal paths on the same completed rows -/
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

/-- Hypotheses for a single heat family and projection on a terminal interval. -/
def nativeLongitudinalInputs {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (j : G → M) (p : X → Q)
    (W : TopologicalSpace.Opens M) (a T : ℝ)
    (k : ∀ t, X → Lp ℝ 2 (riemannianVolumeMeasure II M (S.family.metric t)))
    (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ) : Prop :=
  let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
  let ν := fun z t => nativeRowMeasure (μ t) (k t z)
  (∀ x y : G, Tendsto (fun t => riemannianEDistOf (S.family.metric t) (j x) (j y))
    (𝓝[<] T) (𝓝 (edist (p x) (p y)))) ∧
  (∀ t ∈ Ioo a T, nativeRegularClock S G j t T (k t) ∧
    (∀ᵐ x ∂μ t, x ∈ (W : Set M)) ∧ (∃ c ∈ Ioo t T, nativeOpenLogSlab S W c (c - t)) ∧
    (∀ b ∈ Ioo t T, nativeForcingSlab S t b T ∧ nativeForcingHeat S t b T P) ∧
    ∃ (F : G → (M →ᵇ ℝ) → ℝ) (K : ℝ),
      nativeHeatRowFamily (μ t) (Subtype.val : G → X) K (T - t) F (k t) ∧
      ∀ y h, Tendsto (fun b => P t b h (j y)) (𝓝[<] T) (𝓝 (F y h))) ∧
  ∀ z, nativeFixedPoleHeat a T (ν z) P

/-- The same actual smooth paths work simultaneously at every
interior base parameter and all later proper times. -/
def nativeLongitudinalPathsContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (j : G → M) (p : X → Q) : Prop :=
  IsSolutionOn S → Dense G → Continuous p →
    ∀ (a T l : ℝ) (W : TopologicalSpace.Opens M) (γ : ℝ → X),
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    ∀ (k : ∀ t, X → Lp ℝ 2 (μ t)) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let ν := fun z t => nativeRowMeasure (μ t) (k t z)
    (∀ x ∈ Icc 0 l, ∀ y ∈ Icc 0 l, dist (p (γ x)) (p (γ y)) = |x - y|) →
    nativeLongitudinalInputs S G j p W a T k P →
    ∀ (r : ℕ → ℝ) (f : ℕ → M →ᵇ ℝ),
      (∀ i, r i ∈ Ioo a T ∧
        ∀ x y, edist (f i x) (f i y) ≤ riemannianEDistOf (S.family.metric (r i)) x y) →
      let w := fun i z => ∫ x, f i x ∂ν (γ z) (r i)
      ∃ u : ℕ → ℝ → C^∞⟮II, M; ℝ⟯,
        (∀ i, nativeInteriorHeat S (r i) T (u i) ∧
          (∀ t ∈ Ioo (r i) T, ∀ x, |u i t x| ≤ ‖f i‖ ∧
            normGradSqFun (S.family.metric t) (u i t) x ≤ 1) ∧
          (∀ s ∈ Ioo (r i) T, ∀ z, (∫ x, u i s x ∂ν z s) = ∫ x, f i x ∂ν z (r i)) ∧
          ∀ z, ∀ s b, r i < s → s < b → b < T → nativeHeatHessianBound S (ν z) (u i) s b) ∧
        nativeLongitudinalBounds S T l r w u (fun z => ν (γ z))

/-- Choose each proper heat path before the base parameter. Restarting
at a later slice represents both sides of every projected edge. -/
theorem native_longitudinal_paths {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X Q : Type*} [MetricSpace X] [MetricSpace Q] (G : Set X) (j : G → M) (p : X → Q) :
    nativeLongitudinalPathsContract S G j p := by
  intro hS hG hp a T l W γ μ k P ν hγ hdata r f hf w
  obtain ⟨hd, hc, hν⟩ := hdata
  have hproper (i : ℕ) (s : ℝ) (hs : s ∈ Ioo (r i) T) : s ∈ Ioo a T :=
    ⟨(hf i).1.1.trans hs.1, hs.2⟩
  choose u hu _ht hb he hH using fun i =>
    native_completed_restart S G j hS hG a (r i) T W k P (hf i).1.1.le
      (hc _ (hf i).1).1 (hc _ (hf i).1).2.1 (hc _ (hf i).1).2.2.1
      (fun s hs => ⟨(hc s (hproper i s hs)).1.2.2.2.2.1,
        (hc s (hproper i s hs)).2.2.2⟩) hν (f i) (hf i).2
  have hval (i : ℕ) (s : ℝ) (hs : s ∈ Ioo (r i) T) (z : X) :
      (∫ x, u i s x ∂ν z s) = ∫ x, f i x ∂ν z (r i) :=
    (he i s hs).choose_spec.2.2 z
  refine ⟨u, fun i => ⟨hu i, hb i, hval i, hH i⟩, ?_⟩
  refine native_longitudinal_heat S T l r w u (fun z => ν (γ z)) ?_ (fun i y _ => hH i (γ y))
  intro i s hs y hy
  have h := native_gradient_edge S G j p hS hG hp s T (k s) (hc s (hproper i s hs)).1 hd
  have hedge := (h.2 (u i s) ‖f i‖ (norm_nonneg _) (hb i s hs)).2
  refine ⟨3 * ‖f i‖ ^ 2 / (2 * (T - s) * Real.sqrt (2 * (T - s))), ?_⟩
  intro z hz
  have hv := hedge (γ y) (γ z)
  dsimp only at hv
  rw [hval i s hs (γ z), hval i s hs (γ y), hγ y hy z hz, abs_sub_comm y z] at hv
  exact hv

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_longitudinal_paths))

end DifferentialGeometry.PDE.RicciFlow
end
