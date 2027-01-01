/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCurve
import OriginalDiscOpenEndpointsSources

/-! # The low dimensional exceptional case -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.ComplexDifferential
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.ConvexLogCutoff
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow


variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ∞ X]
attribute [local instance] ComplexManifold.realIsManifold
local notation "II" => 𝓘(ℝ, E)
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance (Ω : TopologicalSpace.Opens X) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens X) : BorelSpace Ω := ⟨rfl⟩


/-- A point of the missing locus would give an evaluation
of a normal affine ring killing every cleared inverse entry. -/
def nativeDiscMissingEvaluation (n : ℕ) : Prop :=
  ∃ (A K : Type) (_ : CommRing A) (_ : Field K) (_ : Algebra A K) (_ : IsDomain A)
    (_ : IsNoetherianRing A) (_ : IsIntegrallyClosed A) (_ : IsFractionRing A K)
    (_ : Algebra ℂ A) (l : ℕ) (x : Fin l → K) (e : A →ₐ[ℂ] ℂ),
    (∃ j, x j = 1) ∧ Algebra.trdeg ℂ A ≤ ↑n ∧
      ∀ a ∈ nativeDiscDenominators A x, ∀ j, ∀ b : A, algebraMap A K b = a • x j → e b = 0

/-- In dimension at most one, exclude any exceptional point
and recover the exact empty product and zero action on the original carrier. -/
def nativeDiscLowDimensionContract (Ω : TopologicalSpace.Opens X) : Prop :=
  Module.finrank ℂ E ≤ 1 →
  (∀ p, p ∉ Ω → nativeDiscMissingEvaluation (Module.finrank ℂ E)) →
  ∀ {ι : Type*} [Fintype ι] (r : X → ι → ℝ),
    (∀ p, p ∈ Ω ↔ 0 < ∏ i, r p i) → (∀ i, ∃ p, r p i = 0) →
    letI : SigmaCompactSpace Ω := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen II Ω.isOpen)
    (∀ p, p ∈ Ω) ∧ IsEmpty ι ∧
    ∃ F : C^∞⟮II, Ω; ℝ⟯, (∀ x, F x = 1 - Real.log (∏ i, r x i)) ∧
    ∀ {D : RealTimeInterval} (S : SolutionOn (I := II) (M := Ω) D) (a T : ℝ),
      exceptionalSlabBounds S a T F ∧
        (∫ u, ∫ x, normGradSqFun (S.family.metric (a + u)) F x
          ∂riemannianVolumeMeasure II Ω (S.family.metric (a + u)) ∂timeMeasure T) = 0

private lemma missing_absurd {n : ℕ} (hn : n ≤ 1) (h : nativeDiscMissingEvaluation n) :
    False := by
  obtain ⟨A, K, cr, fld, alg, dom, noeth, ic, frac, ca, l, x, e, hx, hd, he⟩ := h
  have ht : Algebra.trdeg ℂ A ≤ ↑((0 : ℕ) + 1) := hd.trans (Nat.cast_le.mpr hn)
  let z : Fin 0 → A := Fin.elim0
  have hdiff : HasStrictFDerivAt (fun _ : Model 0 => fun j => e (z j))
      (0 : Model 0 →L[ℂ] (Fin 0 → ℂ)) 0 := hasStrictFDerivAt_const _ _
  obtain ⟨v, hv, _⟩ := native_disc_row_kernel A x hx 0 ht 0 (fun _ => e) z 0 0 hdiff
    (fun a ha j b hb => Eventually.of_forall fun _ => he a ha j b hb)
  exact hv (Subsingleton.elim _ _)

/-- A nonempty missing locus in dimension at most one would force
a nonzero vector in the zero-dimensional model. -/
theorem native_disc_low_dimension (Ω : TopologicalSpace.Opens X) :
    nativeDiscLowDimensionContract (E := E) Ω := by
  intro hd h ι _ r ho hr
  have hall (p : X) : p ∈ Ω := by
    by_contra hp
    exact missing_absurd hd (h p hp)
  have hi : IsEmpty ι := ⟨fun i => by
    obtain ⟨p, hp⟩ := hr i
    exact ((ho p).mp (hall p)).ne' (Finset.prod_eq_zero (Finset.mem_univ i) hp)⟩
  refine ⟨hall, hi, ⟨fun _ => 1, contMDiff_const⟩, ?_, native_disc_curve (E := E) Ω hall⟩
  intro x
  change 1 = 1 - Real.log (∏ i, r x i)
  simp

run_cmd Lean.Elab.Command.elabCommand (← `(command| #print axioms native_disc_low_dimension))

end DifferentialGeometry.PDE.RicciFlow
end
