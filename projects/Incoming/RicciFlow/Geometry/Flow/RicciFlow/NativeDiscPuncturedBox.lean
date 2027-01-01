/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Complex.Convex
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCommonIso

/-! # Preconnected neighborhoods off a union of coordinate hyperplanes -/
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

/-- A punctured polydisc can be chosen inside any prescribed
neighborhood. The deleted coordinates may be repeated or absent. -/
def nativeDiscPuncturedBoxContract : Prop :=
  ∀ (n : ℕ) {ι : Type*} (I : Finset ι) (j : ι → Fin (n + 2)),
    let G := fun z : Model (n + 2) => ∀ i ∈ I, coord n (j i) z ≠ 0
    ∀ U ∈ 𝓝 (0 : Model (n + 2)), ∃ A : Set (Model (n + 2)),
      IsPreconnected A ∧ A ⊆ U ∧ (∀ z ∈ A, G z) ∧ ∀ᶠ z in 𝓝 0, G z → z ∈ A

open Metric OpenPartialHomeomorph

private lemma punctured_complex (r : ℝ) (hr : 0 < r) :
    IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  let f := univBall (0 : ℂ) r
  have h : IsPreconnected ({0}ᶜ : Set ℂ) := by
    rw [← Complex.range_exp]
    exact isPreconnected_range Complex.continuous_exp
  have hsrc (z : ℂ) : z ∈ f.source := by simp [f]
  have h₀ : f 0 = 0 := univBall_apply_zero _ _
  have ht : f.target = ball 0 r := univBall_target _ hr
  have he : f '' ({0}ᶜ : Set ℂ) = ball 0 r \ {0} := by
    rw [← ht]
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨f.map_source (hsrc _), fun ha =>
        hw (f.injOn (hsrc w) (hsrc 0) ((show f w = 0 from ha).trans h₀.symm))⟩
    rintro ⟨hz, hn⟩
    refine ⟨f.symm z, ?_, f.right_inv hz⟩
    intro he'
    apply hn
    change z = 0
    rw [← f.right_inv hz, show f.symm z = 0 from he', h₀]
  rw [← he]
  exact h.image f (continuous_univBall _ _).continuousOn

/-- Choose a ball for the sup norm only in coordinates.
Keep precisely the active punctures and return to the model norm. -/
theorem native_disc_punctured_box : nativeDiscPuncturedBoxContract := by
  classical
  intro n ι I j G U hU
  let T := EuclideanSpace.equiv (Fin (n + 2)) ℂ
  have hh : T.symm ⁻¹' U ∈ 𝓝 (0 : Fin (n + 2) → ℂ) :=
    T.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [_root_.map_zero])
  obtain ⟨r, hr, hu⟩ := Metric.mem_nhds_iff.mp hh
  let V := fun k : Fin (n + 2) =>
    if k ∈ I.image j then ball (0 : ℂ) r \ {0} else ball (0 : ℂ) r
  have hv (k) : IsPreconnected (V k) := by
    dsimp only [V]
    split
    · exact punctured_complex r hr
    exact (convex_ball _ _).isPreconnected
  let P := Set.pi univ V
  have hm (z : Fin (n + 2) → ℂ) : z ∈ P ↔ z ∈ ball 0 r ∧ ∀ i ∈ I, z (j i) ≠ 0 := by
    rw [ball_pi _ hr]
    constructor
    · intro hz
      constructor
      · intro k hk
        have ha : z k ∈ V k := hz _ hk
        dsimp only [V] at ha
        split at ha
        · exact ha.1
        exact ha
      intro i hi
      have ha : z (j i) ∈ V (j i) := hz _ (mem_univ _)
      rw [show V (j i) = _ from ite_eq_left (Finset.mem_image_of_mem j hi)] at ha
      exact ha.2
    rintro ⟨hz, hh'⟩ k hk
    dsimp only [V]
    split
    · rename_i h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hz _ hk, hh' i hi⟩
    exact hz _ hk
  refine ⟨T.symm '' P, (isPreconnected_univ_pi hv).image _ T.symm.continuous.continuousOn,
    ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hu ((hm _).mp hz).1
  · rintro _ ⟨z, hz, rfl⟩ i hi
    change T (T.symm z) (j i) ≠ 0
    rw [T.apply_symm_apply]
    exact ((hm _).mp hz).2 i hi
  have ht : Tendsto T (𝓝 0) (𝓝 0) := by
    simpa only [_root_.map_zero] using T.continuous.tendsto 0
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hr)] with z hz hG
  exact ⟨T z, (hm _).mpr ⟨hz, hG⟩, T.symm_apply_apply _⟩

end DifferentialGeometry.PDE.RicciFlow
end
