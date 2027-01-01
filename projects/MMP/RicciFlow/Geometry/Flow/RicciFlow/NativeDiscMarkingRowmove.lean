/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowglue

/-! # Heat rows and completed dual gaps under restoration of a full-volume open -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

open scoped BoundedContinuousFunction

/-- The literal dual gap on the intrinsic completion of a source slice. -/
def nativeDiscCompletedGap {U : Type*} [PseudoMetricSpace U] [MeasurableSpace U]
    (μ ν : Measure U) : ℝ :=
  let C := UniformSpace.Completion U
  letI : MeasurableSpace C := borel C
  let j := fun x : U => (x : C)
  sSup {r : ℝ | ∃ f : C → ℝ, LipschitzWith 1 f ∧
    |(∫ x, f x ∂μ.map j) - ∫ x, f x ∂ν.map j| = r}

/-- Restore a dense isometric full-volume carrier at a fixed proper time.
Every agreeing regular heat trace identifies the same physical row there. -/
def nativeDiscMarkingRowmoveContract : Prop :=
  ∀ {U : Type*} [PseudoMetricSpace U] [MeasurableSpace U] [BorelSpace U]
    {X W : Type*} [TopologicalSpace X] (μ : Measure U) (ι : W → X) (j : W → U)
    (T : ℝ) (P : ℝ → (U →ᵇ ℝ) → U →ᵇ ℝ) (k : X → Lp ℝ 2 μ),
    DenseRange ι → nativeDiscRowTrace μ ι j T P k →
    ∀ {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V] [BorelSpace V]
      (ν : Measure V) (i : U → V),
      ∀ hi : Isometry i, DenseRange i → MeasurableEmbedding i → MeasurePreserving i μ ν →
      ∃ (R : Lp ℝ 2 ν ≃ₗᵢ[ℝ] Lp ℝ 2 μ) (e : UniformSpace.Completion U ≃ᵢ UniformSpace.Completion V)
        (l : X → Lp ℝ 2 ν),
        (∀ x : U, e x = (i x : UniformSpace.Completion V)) ∧
        (∀ z, R (l z) = k z ∧ (k z : U → ℝ) =ᵐ[μ] (fun x => l z (i x)) ∧
          (nativeRowMeasure μ (k z)).map i = nativeRowMeasure ν (l z) ∧
          IsProbabilityMeasure (nativeRowMeasure ν (l z))) ∧
        (∀ z w, nativeDiscCompletedGap (nativeRowMeasure ν (l z)) (nativeRowMeasure ν (l w)) =
          nativeDiscCompletedGap (nativeRowMeasure μ (k z)) (nativeRowMeasure μ (k w))) ∧
        ∀ Q : ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ,
          (∀ (f : V →ᵇ ℝ) x, ∀ᶠ t in 𝓝[<] T,
            Q t f (i (j x)) = P t (f.compContinuous ⟨i, hi.continuous⟩) (j x)) →
          nativeDiscRowTrace ν ι (i ∘ j) T Q l ∧
            ∀ l', nativeDiscRowTrace ν ι (i ∘ j) T Q l' → l' = l

open UniformSpace
open private disc_dense_completion from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscOpenLength
open private trace_probability trace_unique from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowglue

private lemma move_gap {U V : Type*} [PseudoMetricSpace U] [MeasurableSpace U]
    [BorelSpace U] [PseudoMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    (i : U → V) (hi : Isometry i) (e : Completion U ≃ᵢ Completion V)
    (he : ∀ x : U, e x = (i x : Completion V)) (μ ν : Measure U) :
    nativeDiscCompletedGap (μ.map i) (ν.map i) = nativeDiscCompletedGap μ ν := by
  let : MeasurableSpace (Completion U) := borel _
  let : BorelSpace (Completion U) := ⟨rfl⟩
  let : MeasurableSpace (Completion V) := borel _
  let : BorelSpace (Completion V) := ⟨rfl⟩
  let a : U → Completion U := fun x => x
  let b : V → Completion V := fun x => x
  have ha : Isometry a := Completion.coe_isometry
  have hb : Isometry b := Completion.coe_isometry
  have htest (ρ : Measure U) (f : Completion V → ℝ) (hf : LipschitzWith 1 f) :
      (∫ y, f y ∂(ρ.map i).map b) = ∫ x, f (e x) ∂ρ.map a := by
    have h₁ : Continuous (fun y => f (b y)) := hf.continuous.comp hb.continuous
    have h₂ : Continuous (fun x => f (e x)) := hf.continuous.comp e.continuous
    rw [integral_map hb.continuous.measurable.aemeasurable hf.continuous.aestronglyMeasurable,
      integral_map hi.continuous.measurable.aemeasurable h₁.aestronglyMeasurable,
      integral_map ha.continuous.measurable.aemeasurable h₂.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    exact congrArg f (he x).symm
  unfold nativeDiscCompletedGap
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨f ∘ e, by simpa using hf.comp e.isometry.lipschitzWith, ?_⟩
    rw [htest μ f hf, htest ν f hf]
    rfl
  · rintro ⟨f, hf, rfl⟩
    have hg : LipschitzWith 1 (f ∘ e.symm) := by
      simpa using hf.comp e.symm.isometry.lipschitzWith
    refine ⟨f ∘ e.symm, hg, ?_⟩
    rw [htest μ _ hg, htest ν _ hg]
    simp only [Function.comp_apply, IsometryEquiv.symm_apply_apply, a]

/-- Transport the original probability laws before considering extensions of the heat. -/
theorem native_disc_marking_rowmove : nativeDiscMarkingRowmoveContract := by
  intro U _ _ _ X W _ μ ι j T P k hd hk V _ _ _ ν i hi hiD hm hp
  obtain ⟨R, hR⟩ := native_disc_open_transport μ ν i hm hp
  obtain ⟨e, he, _⟩ := disc_dense_completion i hi hiD
  let l := fun z => R.symm (k z)
  have hr (z) : (k z : U → ℝ) =ᵐ[μ] (fun x => l z (i x)) ∧
      (nativeRowMeasure μ (k z)).map i = nativeRowMeasure ν (l z) := by
    simpa only [l, LinearIsometryEquiv.apply_symm_apply] using hR (l z)
  refine ⟨R, e, l, he, ?_, ?_, ?_⟩
  · intro z
    refine ⟨R.apply_symm_apply _, (hr z).1, (hr z).2, ?_⟩
    have := trace_probability μ (k z) (hk.1 z).1 (hk.1 z).2
    rw [← (hr z).2]
    exact (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr this
  · intro z w
    rw [← (hr z).2, ← (hr w).2]
    exact move_gap i hi e he _ _
  · intro Q hQ
    suffices hl : nativeDiscRowTrace ν ι (i ∘ j) T Q l from
      ⟨hl, fun l' h' => trace_unique ν ι (i ∘ j) T Q hd l' l h' hl⟩
    constructor
    · intro z
      constructor
      · have hpos : ∀ᵐ y ∂ν, 0 ≤ l z y := by
          apply (show (∀ᵐ y ∂μ.map i, 0 ≤ l z y) → _ by rw [hp.map_eq]; exact id)
          apply hm.ae_map_iff.mpr
          filter_upwards [(hr z).1, (hk.1 z).1] with x hx hx'
          exact hx ▸ hx'
        exact hpos
      · calc
          _ = ∫ y, l z y ∂μ.map i := by rw [hp.map_eq]
          _ = 1 := by
            rw [hm.integral_map]
            exact (integral_congr_ae (hr z).1.symm).trans (hk.1 z).2
    · intro f
      let g := f.compContinuous ⟨i, hi.continuous⟩
      have hident : (fun z => ∫ y, f y ∂nativeRowMeasure ν (l z)) =
          (fun z => ∫ x, g x ∂nativeRowMeasure μ (k z)) := by
        funext z
        rw [← (hr z).2, hm.integral_map]
        rfl
      constructor
      · rw [hident]
        exact (hk.2 g).1
      intro x
      rw [hident]
      exact ((hk.2 g).2 x).congr' ((hQ f x).mono fun _ h => h.symm)

end DifferentialGeometry.PDE.RicciFlow
end
