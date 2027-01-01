/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ProjectedPairing

/-! # Exceptional components on the prescribed projective resolution -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "II" => 𝓘(ℝ, E)
local notation "IC" => 𝓘(ℂ, E)
local notation "vol" => riemannianVolumeMeasure II G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮II, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


open private height_dimension from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointstalks

omit [T2Space G] [FiniteDimensional ℂ E] in
/-- The algebraic coordinates and the chart used in the potential
are the same normalized ratios. Identify their evaluation kernel
on a neighborhood, keeping the pair of tangent vectors at y. -/
theorem point_projection [IsIntegral X] (p : M ⟶ X) (s : X ⟶ Sℂ) [LocallyOfFiniteType s]
    (b : ℕ) (k : X ⟶ Proj (gradeℂ b)) [IsClosedImmersion k] (r : G → (Sℂ ⟶ M))
    (A : Form E G 2) (d : ℕ) (normal : ∀ x, IsIntegrallyClosed (X.presheaf.stalk x))
    (dim : Order.krullDim X = ↑(d + 2 : ℕ)) (hr : ∀ y, r y ≫ p ≫ s = 𝟙 _) :
    let m := fun y => r y (IsLocalRing.closedPoint ℂ)
    let ε := fun y => nativeDiscPointEvaluation (r y)
    nativeDiscPointSections E m ε →
    nativeDiscPointAmbient (gradeℂ b) (p ≫ k) MvPolynomial.X (MvPolynomial.isHomogeneous_X ℂ)
      m ε A →
    IsSemipositive11 A → ∀ y, ProjectionAt p m A d y := by
  intro m ε sec amb sem y
  let v : Fin (b + 1) → MvPolynomial (Fin (b + 1)) ℂ := MvPolynomial.X
  let hv : ∀ i, v i ∈ gradeℂ b 1 := MvPolynomial.isHomogeneous_X ℂ
  let c := chartAt E y
  obtain ⟨i, P, hi, hP, _, eq⟩ := amb.2 y
  let D := fun a : Fin (b + 1) → ℂ => fun j : {j : Fin (b + 1) // j ≠ i} => a j
  let W := Proj.basicOpen (gradeℂ b) (v i)
  let U := k ⁻¹ᵁ W
  have hu : IsAffineOpen U :=
    (Proj.isAffineOpen_basicOpen (gradeℂ b) (v i) (hv i) Nat.one_pos).preimage k
  have hy : p (m y) ∈ U := hi
  have ne : Nonempty U := ⟨⟨_, hy⟩⟩
  obtain ⟨n, hn⟩ := finite_height_of_finite_type s
  have en : n = d + 2 := by exact_mod_cast (height_dimension s n hn).symm.trans dim
  subst n
  have gen := native_disc_marking_pointgrading b
  obtain ⟨noeth, closed, alg, const, deg⟩ :=
    (native_disc_marking_pointnormal (gradeℂ b) k v gen.2.1 s (d + 2) normal hn.le).2 U hu ne
  have ev (w : G) := native_disc_marking_pointevaluation p s (r w) (hr w)
  have : ∀ w, IsLocalHom (ε w) := fun w => (ev w).1
  obtain ⟨e, he⟩ := native_disc_projected_values p m ε (nativeDiscPointScalars s)
    (fun w => (ev w).2.1) U hu const y hy
  let z := fun j => k.app W (Proj.awayToSection (gradeℂ b) (v i)
    (Away.isLocalizationElem (hv i) (hv j)))
  let ρ := fun w j => nativeDiscPatchEval (gradeℂ b) (p ≫ k) m ε (v i)
    (Away.isLocalizationElem (hv i) (hv j)) w
  have val (j w) (h : p (m w) ∈ U) :
      ρ w j = ε w (M.presheaf.germ (p ⁻¹ᵁ U) (m w) h (p.app U (z j))) := by
    change (p ≫ k) (m w) ∈ Proj.basicOpen (gradeℂ b) (v i) at h
    unfold ρ nativeDiscPatchEval
    rw [dite_eq_left h]
    rfl
  have hol : ContMDiffAt IC 𝓘(ℂ, Fin (b + 1) → ℂ) ∞ ρ y := by
    apply contMDiffAt_pi_space.mpr
    exact fun j => sec.2 _ y hy (p.app U (z j)) _ (Eventually.of_forall (val j))
  refine ⟨U, hu, ne, noeth, closed, alg, b+1, z, e, ρ, deg, hol, ?_, ?_⟩
  · filter_upwards [sec.1.1.continuousAt.eventually
      ((p ⁻¹ᵁ U).isOpen.eventually_mem (show m y ∈ p ⁻¹ᵁ U from hy))] with w hw
    exact ⟨funext fun j => (val j w hw).trans ((he w hw).1 (z j)).symm, (he w hw).2⟩
  apply projected_pairing A sem ρ (P ∘ D) y hol
  · have hc := mem_chart_source E y
    have reg := (native_disc_marking_pointpatch (gradeℂ b) (p ≫ k) v hv E m ε sec c
      (IsManifold.chart_mem_maximalAtlas y) (c y) (c.map_source hc) i
      (by rw [c.left_inv hc]; exact hi)).1
    exact contDiffAt_pi.mpr fun j => (reg.2.2 j).of_le (by simp)
  · exact (native_disc_affine_coordinates i P (ρ (c.symm (c y))) hP).1
  · exact eq

end MMPCheck.Projective
end
