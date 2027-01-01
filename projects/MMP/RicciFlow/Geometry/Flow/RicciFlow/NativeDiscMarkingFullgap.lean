/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatflow

/-! # Marked equality for restored terminal and proper carriers -/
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

/-- A homeomorphic marking, unique even among continuous extensions, and
the incoming distance identity including uniform convergence on all pairs. -/
def nativeDiscMarkedLimit {W Z N : Type*} [PseudoMetricSpace Z] [TopologicalSpace N]
    (j : W → Z) (q : W → N) (T : ℝ) (G : ℝ → N → N → ℝ) : Prop :=
  ∃ mark : Z ≃ₜ N, (∀ x, mark (j x) = q x) ∧
    (∀ p : Z → N, Continuous p → (∀ x, p (j x) = q x) → p = mark) ∧
    let D := fun y z => dist (mark.symm y) (mark.symm z)
    TendstoUniformly (fun s (p : N × N) => G s p.1 p.2)
      (fun p => D p.1 p.2) (𝓝[<] T) ∧
    let δ_in := fun y z => limUnder (𝓝[<] T) (fun s => G s y z)
    D = δ_in ∧
    ∀ Δ : N → N → ℝ, (∀ y z, Tendsto (fun s => G s y z) (𝓝[<] T) (𝓝 (Δ y z))) → D = Δ

/-- Transfer the limit using the same dense marking at the terminal slice
and exact equality of the proper gaps only on positive interior clocks. -/
def nativeDiscMarkingFullgapContract : Prop :=
  ∀ {W X Z N : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z]
    [TopologicalSpace N] [T2Space N] (ι : W → X) (j : W → Z) (q : W → N)
    (e : X ≃ₜ N) (f : X ≃ᵢ Z) (T : ℝ) (δ : ℝ → X → X → ℝ) (G : ℝ → N → N → ℝ),
    0 < T → DenseRange ι → (∀ x, f (ι x) = j x) → (∀ x, e (ι x) = q x) →
    (∀ s ∈ Ioo 0 T, ∀ y z, G s y z = δ s (e.symm y) (e.symm z)) →
    TendstoUniformly (fun s (p : N × N) => δ s (e.symm p.1) (e.symm p.2))
      (fun p => dist (e.symm p.1) (e.symm p.2)) (𝓝[<] T) →
    nativeDiscMarkedLimit j q T G

/-- A single continuous extension fixes the terminal marking. Transfer
uniformity with one eventual equality of functions on the whole square. -/
theorem native_disc_marking_fullgap : nativeDiscMarkingFullgapContract := by
  intro W X Z N _ _ _ _ ι j q e f T δ G ht hd hj he hg hu
  let m := f.symm.toHomeomorph.trans e
  have hm (x : W) : m (j x) = q x := by
    change e (f.symm (j x)) = q x
    rw [← hj, f.symm_apply_apply, he]
  refine ⟨m, hm, ?_, ?_⟩
  · intro p hp hq
    have h : p ∘ f = m ∘ f := hd.equalizer (hp.comp f.continuous)
      (m.continuous.comp f.continuous) (by
        ext x
        simp only [Function.comp_apply, hj, hm, hq])
    funext z
    obtain ⟨x, rfl⟩ := f.surjective z
    exact congrFun h x
  intro D
  have heq : (fun p : N × N => D p.1 p.2) =
      (fun p : N × N => dist (e.symm p.1) (e.symm p.2)) :=
    funext fun p => f.dist_eq _ _
  have hlim : TendstoUniformly (fun s (p : N × N) => G s p.1 p.2)
      (fun p => D p.1 p.2) (𝓝[<] T) := by
    rw [heq]
    refine (tendstoUniformly_congr ?_).mp hu
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    exact funext fun p => (hg s hs _ _).symm
  refine ⟨hlim, ?_⟩
  intro δ_in
  constructor
  · exact funext fun y => funext fun z => (hlim.tendsto_at (y, z)).limUnder_eq.symm
  intro Δ hΔ
  exact funext fun y => funext fun z =>
    tendsto_nhds_unique (hlim.tendsto_at (y, z)) (hΔ y z)

end DifferentialGeometry.PDE.RicciFlow
end
