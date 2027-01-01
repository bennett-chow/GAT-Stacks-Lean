/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeInteriorRestart
import OriginalRowHeatHessianSources

/-! # Restart at completed poles for one heat witness -/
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

/-- Every later smooth slice represents the original test against all
the later rows. The Hessian action uses exactly these paths and rows. -/
def nativeCompletedRestartContract {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) : Prop :=
  IsSolutionOn S → Dense G →
    ∀ (a r T : ℝ) (W : TopologicalSpace.Opens M),
    let μ := fun t => riemannianVolumeMeasure II M (S.family.metric t)
    ∀ (k : ∀ t, X → Lp ℝ 2 (μ t)) (P : ℝ → ℝ → (M →ᵇ ℝ) → M →ᵇ ℝ),
    let ν := fun z t => nativeRowMeasure (μ t) (k t z)
    a ≤ r → nativeRegularClock S G j r T (k r) →
    (∀ᵐ x ∂μ r, x ∈ (W : Set M)) → (∃ c ∈ Ioo r T, nativeOpenLogSlab S W c (c - r)) →
    (∀ t ∈ Ioo r T, IsFiniteMeasure (μ t) ∧
      (∀ b ∈ Ioo t T, nativeForcingSlab S t b T ∧ nativeForcingHeat S t b T P) ∧
      ∃ (F : G → (M →ᵇ ℝ) → ℝ) (K : ℝ),
        nativeHeatRowFamily (μ t) (Subtype.val : G → X) K (T - t) F (k t) ∧
        ∀ y h, Tendsto (fun b => P t b h (j y)) (𝓝[<] T) (𝓝 (F y h))) →
    (∀ z, nativeFixedPoleHeat a T (ν z) P) →
    ∀ f : M →ᵇ ℝ, (∀ x y, edist (f x) (f y) ≤ riemannianEDistOf (S.family.metric r) x y) →
    ∃ u : ℝ → C^∞⟮II, M; ℝ⟯, nativeInteriorHeat S r T u ∧
      (∀ y : G, Tendsto (fun t => u t (j y)) (𝓝[<] T) (𝓝 (nativeRowEval (μ r) (k r) f y))) ∧
      (∀ t ∈ Ioo r T, ∀ x, |u t x| ≤ ‖f‖ ∧ normGradSqFun (S.family.metric t) (u t) x ≤ 1) ∧
      (∀ s ∈ Ioo r T, ∃ h : M →ᵇ ℝ, (∀ x, h x = u s x) ∧
        (∀ t ∈ Ioo s T, ∀ x, P s t h x = u t x) ∧
        ∀ z, (∫ x, u s x ∂ν z s) = ∫ x, f x ∂ν z r) ∧
      ∀ z, ∀ s b : ℝ, r < s → s < b → b < T → nativeHeatHessianBound S (ν z) u s b

/-- Identify expectations on the dense regular set first, with a
single proper restart. Continuity in the pole gives all other cases. -/
theorem native_completed_restart {D : RealTimeInterval}
    (S : SolutionOn (I := II) (M := M) D)
    {X : Type*} [MetricSpace X] (G : Set X) (j : G → M) :
    nativeCompletedRestartContract S G j := by
  intro hS hG a r T W μ k P ν ha hr hw ho hc hν f hf
  obtain ⟨u, hu, ht, hb, hH⟩ := native_unit_heat_action S G j hS r T W (k r) hr hw ho f hf
  refine ⟨u, hu, ht, hb, ?_, ?_⟩
  · intro s hs
    obtain ⟨hμ, hg, F, K, hk, hlim⟩ := hc s hs
    obtain ⟨h, he, hP⟩ := native_interior_restart S hS r T s ‖f‖ P hs hg u hu
      (fun t h x => (hb t h x).1)
    refine ⟨h, he, hP, ?_⟩
    obtain ⟨_, _, _, _, hμr, _, _, _, _, _, _, _, Fr, Kr, _, hkr⟩ := hr
    let : IsFiniteMeasure (μ r) := hμr
    let : IsFiniteMeasure (μ s) := hμ
    have heq : nativeRowEval (μ s) (k s) h = nativeRowEval (μ r) (k r) f := by
      apply hG.denseRange_val.equalizer (hk.2.1 h).1 (hkr.2.1 f).1
      funext y
      change nativeRowEval (μ s) (k s) h (y : X) = _
      have hy : nativeRowEval (μ s) (k s) h (y : X) = F y h := (hk.2.1 h).2.1 y
      rw [hy]
      refine tendsto_nhds_unique (hlim y h) ((ht y).congr' ?_)
      filter_upwards [Ioo_mem_nhdsLT hs.2] with t h'
      exact (hP t h' (j y)).symm
    intro z
    have hs' := native_row_measure (μ s) (Subtype.val : G → X) K (T - s) F (k s) hk z
    have hr' := native_row_measure (μ r) (Subtype.val : G → X) Kr (T - r) Fr (k r) hkr z
    change (∫ x, u s x ∂nativeRowMeasure (μ s) (k s z)) =
      ∫ x, f x ∂nativeRowMeasure (μ r) (k r z)
    rw [show (fun x => u s x) = (h : M → ℝ) from (funext he).symm,
      hs'.2.2.2.1, hr'.2.2.2.1]
    exact congrFun heq z
  intro z s b hs hsb hb'
  obtain ⟨hg, hp⟩ := (hc s ⟨hs, hsb.trans hb'⟩).2.1 b ⟨hsb, hb'⟩
  exact hH a (ν z) P (hν z) ha s b hs hsb hb' hg hp

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_completed_restart))

end DifferentialGeometry.PDE.RicciFlow
end
