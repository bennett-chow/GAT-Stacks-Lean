/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted restriction of algebraic opens to a labelled analytic manifold.
-/
import AnalyticImmersion
import DifferentialFrame
import OrdinaryFiberTransfer
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdense
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgrading
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointrank

/-! # Ordinary density of the labels over a nonempty Zariski open -/

open CategoryTheory AlgebraicGeometry DifferentialGeometry.PDE.RicciFlow
open AlgebraicGeometry.ProjectiveComplexPoints AlgebraicGeometry.AffineComplexCoordinates
open Set Manifold
open scoped Manifold ContDiff

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {X : Scheme.{0}} [IsIntegral X] {d : ℕ} {E Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ, E) ∞ Z]

/-- A chart of the prescribed dimension cannot map an analytic neighborhood
into the complement of a nonempty algebraic open. The scalar germs give
the immersed projective coordinates used by the density theorem. -/
theorem regular_open_dense (s : X ⟶ Sℂ) [TopologicalSpace (OverPoint s)]
    (i : X ⟶ Proj (grading d)) [IsClosedImmersion i] (hi : i ≫ projectiveBase d = s)
    (f : OverPoint s → Projectivization ℂ (Fin (d + 1) → ℂ))
    (hf : Topology.IsClosedEmbedding f)
    (hl : ∀ (y : OverPoint s) (P : MvPolynomial (Fin (d + 1)) ℂ), P.IsHomogeneous 1 →
      (P ∈ (i (y.val (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal ↔
        MvPolynomial.eval (f y).rep P = 0))
    (lab : Z → OverPoint s) (hg : AnalyticGerms E (fun y => (f y).rep) lab)
    (hd : Order.krullDim X = Module.finrank ℂ E) (W : X.Opens) (hW : Nonempty W) :
    Dense {z : Z | (lab z).val (IsLocalRing.closedPoint ℂ) ∈ W} := by
  let : LocallyOfFiniteType s := embedding_finite_type s ⟨d, i, inferInstance, hi⟩
  have ht := (rational_frame s (Module.finrank ℂ E) hd).1
  let r := fun z => (lab z).val
  let m := fun z => r z (IsLocalRing.closedPoint ℂ)
  let ε := fun z => nativeDiscPointEvaluation (r z)
  let : ∀ z, IsLocalHom (ε z) := fun z => Scheme.isLocalHom_stalkClosedPointTo' (r z)
  have himm := analytic_immersion s i hi f hf hl lab hg
  have hsec := (native_disc_marking_pointcompatible d i E r himm).1
  let c := chartAt E (M := Z)
  have hc (z : Z) : c z ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ Z ∧ z ∈ (c z).source :=
    ⟨IsManifold.chart_mem_maximalAtlas z, mem_chart_source E z⟩
  let k := fun z => (himm z).choose
  have hk := fun z => (himm z).choose_spec.1
  have hp := (native_disc_marking_pointrank (grading d) i MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) (native_disc_marking_pointgrading d).2.1
    E m ε c k hc hk).1.mp (fun z => (himm z).choose_spec.2)
  apply native_disc_marking_pointdense s r (fun z => (lab z).property) _ hsec hp W hW
  unfold nativeDiscPointHeight at ht
  exact ht.le

end MMPCheck.Projective
