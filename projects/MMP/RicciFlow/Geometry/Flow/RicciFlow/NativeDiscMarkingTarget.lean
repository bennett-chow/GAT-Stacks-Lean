/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPoints

/-! # Uniform limits on the prescribed target -/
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

open scoped NNReal

/-- Transport the marking to a Hausdorff target with exactly
the same fibers, before comparing any dual distances. -/
def nativeDiscMarkingTargetContract : Prop :=
  ∀ {Y R N : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [TopologicalSpace R] [T2Space R] [TopologicalSpace N] [T2Space N]
    (F : Y → R) (q : Y → N),
    Continuous F → Continuous q → Function.Surjective q →
    (∀ x y, F x = F y ↔ q x = q y) →
    ∃ H : Set.range F ≃ₜ N, (∀ y, H ⟨F y, y, rfl⟩ = q y) ∧
      ∀ {X : Type*} [MetricSpace X] (e : X ≃ₜ Set.range F)
        (δ : ℝ → X → X → ℝ) (T : ℝ),
        let d := fun t y z => δ t (e.symm y) (e.symm z)
        let D := fun y z => dist (e.symm y) (e.symm z)
        TendstoUniformly (fun t (p : Set.range F × Set.range F) => d t p.1 p.2)
          (fun p => D p.1 p.2) (𝓝[<] T) →
        let e' := e.trans H
        let D' := fun y z => dist (e'.symm y) (e'.symm z)
        let d' := fun t y z => δ t (e'.symm y) (e'.symm z)
        TendstoUniformly (fun t (p : N × N) => d' t p.1 p.2)
          (fun p => D' p.1 p.2) (𝓝[<] T) ∧
        ∀ Δ : N → N → ℝ,
          (∀ y z, Tendsto (fun t => d' t y z) (𝓝[<] T) (𝓝 (Δ y z))) → D' = Δ

/-- The range map out of the compact source is quotient.
Descend the given target map before testing any distances. -/
theorem native_disc_marking_target : nativeDiscMarkingTargetContract := by
  intro Y R N _ _ _ _ _ _ F q hF hq hs hf
  let f := Set.rangeFactorization F
  have hc : Continuous f := hF.subtype_mk _
  have hsur : Function.Surjective f := Set.rangeFactorization_surjective
  have : CompactSpace (Set.range F) := hsur.compactSpace hc
  have hquot := hc.isClosedMap.isQuotientMap hc hsur
  choose g hg using hsur
  let H := q ∘ g
  have hh (y : Y) : H (f y) = q y :=
    (hf _ _).mp (congrArg Subtype.val (hg (f y)))
  have hbij : Function.Bijective H := by
    constructor
    · intro a b h
      have he : f (g a) = f (g b) := Subtype.ext ((hf _ _).mpr h)
      exact (hg a).symm.trans (he.trans (hg b))
    intro z
    obtain ⟨y, rfl⟩ := hs z
    exact ⟨f y, hh y⟩
  have hcont : Continuous H := by
    apply hquot.continuous_iff.mpr
    rw [show H ∘ f = q from funext hh]
    exact hq
  let A := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective H hbij) hcont
  refine ⟨A, hh, ?_⟩
  intro X _ e δ T d D hlim e' D' d'
  have h : TendstoUniformly (fun t (p : N × N) => d' t p.1 p.2)
      (fun p => D' p.1 p.2) (𝓝[<] T) :=
    hlim.comp (fun p : N × N => (A.symm p.1, A.symm p.2))
  refine ⟨h, fun Δ hΔ => ?_⟩
  funext y z
  exact tendsto_nhds_unique (h.tendsto_at (y, z)) (hΔ y z)

end DifferentialGeometry.PDE.RicciFlow
end
