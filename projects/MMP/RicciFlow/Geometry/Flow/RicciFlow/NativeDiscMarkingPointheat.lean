/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlength

/-! # The compact heat family from proper Dirichlet solutions -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

/-- The same evolution on all proper clocks. The initial norm is a
bound on the entire half-open interval, with exact composition. -/
def nativeDiscPointHeat {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [IsManifold 𝓘(ℝ, F) ∞ Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D)
    (T : ℝ) (P : ℝ → ℝ → (Y →ᵇ ℝ) → Y →ᵇ ℝ) : Prop :=
  nativeDiscHeatEvolution S T P ∧
  (∀ s ∈ Ioo 0 T, ∀ f, ∀ t ∈ Ico s T, ∀ x, |P s t f x| ≤ ‖f‖) ∧
  (∀ s ∈ Ioo 0 T, ∀ f : Y →ᵇ ℝ, ∀ u, nativeContinuousHeat S s T u → u s = f →
    ∀ t ∈ Ico s T, ∀ x, P s t f x = u t x) ∧
  ∀ s ∈ Ioo 0 T, ∀ r ∈ Ioo s T, ∀ f, ∀ t ∈ Ico r T, P r t (P s r f) = P s t f

/-- On a compact carrier the constant test has no boundary cost.
The short evolutions are needed only to construct the single family. -/
def nativeDiscMarkingPointheatContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [CompactSpace Y] [T2Space Y] {D : RealTimeInterval}
    (S : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D)
    (T : ℝ), Ioo 0 T ⊆ D.regular → IsSolutionOn S →
    nativeDiscHeatControl S T ∧
    (∀ s ∈ Ioo 0 T, ∀ b ∈ Ioo s T, nativeForcingSlab S s b T) ∧
    (nativeDiscShortHeat S T → ∃ P, nativeDiscPointHeat S T P)

open private focus_slab from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfocus

/-- With the whole compact manifold as test support the weighted inequality
has zero right side. The same proper solutions can then be selected before
any evaluation point, terminal metric or smoothing parameter is chosen. -/
theorem native_disc_marking_pointheat : nativeDiscMarkingPointheatContract := by
  intro F _ _ _ Y _ _ _ _ _ D S T hr hS
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hsl := focus_slab S hS T hr
  refine ⟨⟨hr, ?_, ?_⟩, hsl, ?_⟩
  · intro t _
    let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure 𝓘(ℝ, F) Y (S.family.metric t)) :=
      riemannianVolumeMeasure_isFiniteMeasureOnCompacts _
    exact ⟨isCompact_univ.measure_lt_top⟩
  · intro s c hs hsc hc
    obtain ⟨K, hk, hK⟩ := ((hsl s ⟨hs, hsc.trans hc⟩ c ⟨hsc, hc⟩).2 s ⟨le_rfl, hsc⟩).2
    refine ⟨K, hk, fun r h => hK r ⟨h.1, h.2.le⟩, ?_⟩
    intro B ε he
    let χ : C^∞⟮𝓘(ℝ, F), Y; ℝ⟯ := ⟨fun _ => 1, contMDiff_const⟩
    refine ⟨χ, 0, le_rfl, HasCompactSupport.of_compactSpace _,
      fun _ => ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · intro r _
      have hz (x : Y) : ΔG (S.family.metric r) χ x = 0 := Δ_g_const _ _ _
      simp only [hz, abs_zero, integral_zero, le_refl]
    intro t _ d _ _ h
    have ht (x : Y) : χ x = 1 := rfl
    simp only [ht, one_mul, mul_zero] at h
    exact lt_of_le_of_lt (nonpos_of_mul_nonpos_right h (Real.exp_pos _)) he
  intro hshort
  have hex := fun s hs (f : Y →ᵇ ℝ) =>
    native_heat_until S hS s T (show s ∈ Ioo 0 T from hs).2 (hsl s hs) f ‖f‖ (hshort s hs f)
  obtain ⟨P, hp, _⟩ := native_disc_heat_family S T (by
    intro s hs f
    obtain ⟨u, hu, hu₀, _, h⟩ := hex s hs f
    exact ⟨u, hu, hu₀, h⟩)
  refine ⟨P, fun s hs f => ⟨(hp s hs f).1, (hp s hs f).2.1⟩, ?_,
    fun s hs f => (hp s hs f).2.2, ?_⟩
  · intro s hs f t ht x
    obtain ⟨u, hu, hu₀, hb, _⟩ := hex s hs f
    rw [(hp s hs f).2.2 u hu hu₀ t ht x]
    exact hb t ht x
  intro s hs r hsr f t ht
  have hl := ((native_continuous_heat_trace S hS s T (hsl s hs)).2 _
    (hp s hs f).1).1 r ⟨hsr.1.le, hsr.2⟩
  exact BoundedContinuousFunction.ext
    ((hp r ⟨hs.1.trans hsr.1, hsr.2⟩ (P s r f)).2.2 _ hl rfl t ht)

end DifferentialGeometry.PDE.RicciFlow
end
