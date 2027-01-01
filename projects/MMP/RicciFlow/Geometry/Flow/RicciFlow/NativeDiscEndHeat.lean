/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import RicciFlow.Geometry.Flow.RicciFlow.NativeRowMeasure
import RicciFlow.Geometry.Flow.RicciFlow.NativeContinuousHeatTrace
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndNets

/-! # Identification of the physical scalar heat -/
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

open scoped BoundedContinuousFunction

/-- Uniqueness on all bounded continuous data from compact smooth traces
and physical domination at each fixed positive gap. -/
def nativeDiscEndHeatContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [SigmaCompactSpace Y] {D : RealTimeInterval}
    (flow : SolutionOn (I := 𝓘(ℝ, F)) (M := Y) D) (s T : ℝ),
    letI : MeasurableSpace Y := borel Y
    letI : BorelSpace Y := ⟨rfl⟩
    let μ := riemannianVolumeMeasure 𝓘(ℝ, F) Y (flow.family.metric s)
    IsFiniteMeasure μ →
    ∀ (P : ℝ → (Y →ᵇ ℝ) → Y →ᵇ ℝ) (A : ℝ → ℝ)
      (L : ℝ → Y → (Y →ᵇ ℝ) →ₗ[ℝ] ℝ)
      (u : (Y →ᵇ ℝ) → ℝ → C^∞⟮𝓘(ℝ, F), Y; ℝ⟯),
    (∀ f : Y →ᵇ ℝ, ∀ V, nativeContinuousHeat flow s T V → V s = f →
      ∀ t ∈ Ico s T, ∀ x, P t f x = V t x) →
    (∀ t ∈ Ioo s T, ∀ x, ∃ (C : ℝ) (R : (Y →ᵇ ℝ) →ₗ[ℝ] ℝ),
      0 ≤ C ∧ nativeHeatFunctional μ C R ∧ ∀ f, R f = P t f x) →
    (∀ t ∈ Ioo s T, 0 ≤ A t ∧ ∀ x, nativeHeatFunctional μ (A t) (L t x)) →
    (∀ f, nativeInteriorHeat flow s T (u f)) →
    (∀ f, ∀ t ∈ Ioo s T, ∀ x, u f t x = L t x f) →
    (∀ f : Y →ᵇ ℝ, HasCompactSupport f → ContMDiff 𝓘(ℝ, F) 𝓘(ℝ) ∞ f →
      (∀ x, u f s x = f x) ∧ ContinuousOn (fun p : ℝ × Y => u f p.1 p.2)
        (Ico s T ×ˢ (univ : Set Y))) →
    ∀ f, ∀ t ∈ Ioo s T, ∀ x, P t f x = u f t x

private lemma equal_functionals (μ : Measure M) [IsFiniteMeasure μ]
    {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A)
    {R L : (M →ᵇ ℝ) →ₗ[ℝ] ℝ} (hR : nativeHeatFunctional μ C R)
    (hL : nativeHeatFunctional μ A L)
    (he : ∀ f : M →ᵇ ℝ, HasCompactSupport f → ContMDiff II 𝓘(ℝ) ∞ f → R f = L f) :
    ∀ f, R f = L f := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace II M
  obtain ⟨k, hk, -⟩ := native_physical_row μ C hC R hR
  obtain ⟨l, hl, -⟩ := native_physical_row μ A hA L hL
  have hi : Integrable k μ := (Lp.memLp _).integrable (by norm_num)
  have hj : Integrable l μ := (Lp.memLp _).integrable (by norm_num)
  have heq : k =ᵐ[μ] (l : M → ℝ) := by
    apply ae_eq_of_integral_contMDiff_smul_eq II hi.locallyIntegrable hj.locallyIntegrable
    intro g hg hc
    let f : M →ᵇ ℝ := ofCompactSupport g hg.continuous hc
    have h := (hk.2.2.2 f).trans ((he f hc hg).trans (hl.2.2.2 f).symm)
    simp only [smul_eq_mul, mul_comm (g _)]
    exact h
  intro f
  rw [← hk.2.2.2 f, ← hl.2.2.2 f]
  exact integral_congr_ae (heq.mono fun x hx => congrArg (· * f x) hx)

/-- Only smooth compact tests require a continuous initial trace for
the second evolution. Both evaluation bounds are used at the same clock. -/
theorem native_disc_end_heat : nativeDiscEndHeatContract := by
  intro F _ _ _ Y _ _ _ _ _ D flow s T μ hμ P A L u hp hr hl hu he hc
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  intro f t ht x
  obtain ⟨C, R, hC, hR, hr'⟩ := hr t ht x
  rw [he f t ht x, ← hr' f]
  refine equal_functionals (E := F) μ hC (hl t ht).1 hR ((hl t ht).2 x) ?_ f
  intro g hcg hsg
  obtain ⟨h0, hcont⟩ := hc g hcg hsg
  have hv : nativeContinuousHeat flow s T (fun r y => u g r y) := by
    refine ⟨hcont, ⟨u g, hu g, fun _ _ _ => rfl⟩, ?_⟩
    intro b hb
    refine ⟨‖g‖, ?_⟩
    intro r h y
    have h' : r ∈ Ioo s T := ⟨h.1, h.2.trans_lt hb.2⟩
    change |u g r y| ≤ ‖g‖
    rw [he g r h' y]
    exact (native_heat_moment μ (A r) (hl r h').1 (L r y) ((hl r h').2 y) g).2.1
  exact (hr' g).trans ((hp g _ hv (funext h0) t ⟨ht.1.le, ht.2⟩ x).trans (he g t ht x))

end DifferentialGeometry.PDE.RicciFlow
end
