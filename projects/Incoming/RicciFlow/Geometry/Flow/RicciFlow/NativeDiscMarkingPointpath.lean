/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Transport of the actual affine potential path -/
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

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

/-- The scalar potential and its speed on the original positive interval.
The bound is on proper slabs only. No metric derivatives are included. -/
def nativeDiscPointPath {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {V : Type*} [TopologicalSpace V] [ChartedSpace F V]
    [IsManifold 𝓘(ℂ, F) ∞ V]
    (T : ℝ) (A χ : Form F V 2) (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (f ν : ℝ → C^∞⟮𝓘(ℝ, F), V; ℝ⟯) : Prop :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, ℝ) ∞
    (fun p : ℝ × V => f p.1 p.2) (Ioo 0 T ×ˢ univ) ∧
  (∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun u => f u x) (ν t x) t) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → b < T → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ C) ∧
  ∀ t ∈ Ioo 0 T, CanonicalKahlerPotential.IsKahler (h t) ∧
    canonicalFundamentalForm (h t) = A + t • χ + manifoldDdc J (f t) (f t).contMDiff

/-- The same affine equation supplies joint metric regularity upstairs and
downstairs. Both the potential and its velocity are literal compositions. -/
def nativeDiscMarkingPointpathContract : Prop :=
  ∀ (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    [ChartedSpace F U] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U]
    [IsManifold 𝓘(ℂ, F) ∞ V]
    (j : U → V) (hj : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ j)
    (T : ℝ) (A χ : Form F V 2) (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (f ν : ℝ → C^∞⟮𝓘(ℝ, F), V; ℝ⟯) (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) U),
    nativeDiscPointTransport j h g → nativeDiscPointPath T A χ h f ν →
    let hR := SchwarzPotential.contMDiff_real_of_complex hj
    nativeDiscJointMetric h T ∧ nativeDiscJointMetric g T ∧
      nativeDiscPointPath T (DifferentialForm.pullback j hR A)
        (DifferentialForm.pullback j hR χ) g
        (fun t => ⟨(f t) ∘ j, (f t).contMDiff.comp hR⟩)
        (fun t => ⟨(ν t) ∘ j, (ν t).contMDiff.comp hR⟩)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {U V : Type*} [TopologicalSpace U] [TopologicalSpace V] [ChartedSpace F U]
  [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ U] [IsManifold 𝓘(ℂ, F) ∞ V]

open DifferentialGeometry.DifferentialForm

omit [FiniteDimensional ℂ F] in
private lemma path_form (j : U → V) (hj : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, F) ∞ j)
    (g : SmoothRiemannianMetric 𝓘(ℝ, F) U) (h : SmoothRiemannianMetric 𝓘(ℝ, F) V)
    (hi : nativeDiscPointIsometry g h j) (hh : CanonicalKahlerPotential.IsKahler h) :
    CanonicalKahlerPotential.IsKahler g ∧ canonicalFundamentalForm g =
      pullback j (SchwarzPotential.contMDiff_real_of_complex hj) (canonicalFundamentalForm h) := by
  have hJ := fun x => canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x)
  have hherm : CanonicalKahler.Hermitian g := by
    intro x u v
    rw [hi, hi, hJ, hJ, hh.1]
  have he : canonicalFundamentalForm g = SchwarzPotential.pullbackForm h j hj := by
    apply ContMDiffSection.ext
    intro x
    ext u
    have hu : u = ![u 0, u 1] := by funext i; fin_cases i <;> rfl
    rw [hu, SchwarzPotential.pullbackForm_apply, canonicalFundamentalForm_apply g hherm,
      canonicalFundamentalForm_apply h hh.1, hi, hJ]
  refine ⟨⟨hherm, ?_⟩, he⟩
  rw [he, SchwarzPotential.pullbackForm, ← exteriorDerivative_pullback, hh.2]
  ext x v
  simp [pullback_apply]

private lemma path_joint (T : ℝ) (A χ : Form F V 2)
    (h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, F) V) (f ν : ℝ → C^∞⟮𝓘(ℝ, F), V; ℝ⟯)
    (hp : nativeDiscPointPath T A χ h f ν) : nativeDiscJointMetric h T :=
  (native_disc_clock_jets A χ T h f ν hp.1 hp.2.1
    (fun t ht => ⟨(hp.2.2.2 t ht).1.1, (hp.2.2.2 t ht).2⟩)).1

/-- The two time-dependent metrics and the two potential families are
related by the same time-independent holomorphic map. -/
theorem native_disc_marking_pointpath : nativeDiscMarkingPointpathContract := by
  intro F _ _ _ U V _ _ _ _ _ _ j hj T A χ h f ν g hi hp hR
  let u : ℝ → C^∞⟮𝓘(ℝ, F), U; ℝ⟯ := fun t => ⟨(f t) ∘ j, (f t).contMDiff.comp hR⟩
  let v : ℝ → C^∞⟮𝓘(ℝ, F), U; ℝ⟯ := fun t => ⟨(ν t) ∘ j, (ν t).contMDiff.comp hR⟩
  have H : nativeDiscPointPath T (pullback j hR A) (pullback j hR χ) g u v := by
    have hm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, F)) ∞
        (fun x : ℝ × U => (x.1, j x.2)) := contMDiff_fst.prodMk (hR.comp contMDiff_snd)
    refine ⟨hp.1.comp hm.contMDiffOn (fun _ a => ⟨a.1, mem_univ _⟩),
      fun t ht x => hp.2.1 t ht (j x), ?_, ?_⟩
    · intro a b ha hab hb
      obtain ⟨C, hC⟩ := hp.2.2.1 a b ha hab hb
      exact ⟨C, fun t ht x => hC t ht (j x)⟩
    intro t ht
    obtain ⟨hh, he⟩ := hp.2.2.2 t ht
    obtain ⟨hg, hform⟩ := path_form j hj (g t) (h t) (hi t) hh
    refine ⟨hg, ?_⟩
    rw [hform, he, pullback_add, pullback_add, pullback_smul,
      pullback_manifoldDdc J J hR
        (fun x w => canonicalRealTangentJ_mfderiv (hj.mdifferentiable (by simp) x) w)]
    rfl
  exact ⟨path_joint T A χ h f ν hp, path_joint _ _ _ _ _ _ H, H⟩

end DifferentialGeometry.PDE.RicciFlow
end
