/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import PointProjection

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


private theorem entry_vanish [IsIntegral X] {p : M ⟶ X} {l : ℕ} {x : Fin l → X.functionField}
    (row : nativeDiscPointCurveRow p x) (U : X.Opens) (hU : IsAffineOpen U)
    [Nonempty U] [IsNoetherianRing Γ(X, U)] [IsIntegrallyClosed Γ(X, U)] [Algebra ℂ Γ(X, U)]
    (e : Γ(X, U) →ₐ[ℂ] ℂ)
    (missing : ¬ ∃ O : X.Opens, hU.fromSpec ⟨RingHom.ker e, RingHom.ker_isPrime e⟩ ∈ O ∧
      IsIso (p ∣_ O)) (a : Γ(X, U)) (ha : a ∈ nativeDiscDenominators Γ(X, U) x)
    (j : Fin l) (b : Γ(X, U)) (hb : algebraMap Γ(X, U) X.functionField b = a • x j) :
    e b = 0 := by
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  let q := RingHom.ker e
  have prime : q.IsPrime := RingHom.ker_isPrime e
  have test := (native_disc_proj_eval p U hU x row.1 (row.2 U hU)).2 ⟨q, prime⟩
  obtain ⟨_, _, _, _, _, entry, inv⟩ := native_disc_local_ratios Γ(X, U) x row.1
  have all : nativeDiscEntryIdeal Γ(X, U) x ≤ q := by
    apply (entry q).mpr
    intro k i
    by_contra hn
    exact missing (test.mp ((inv q prime).mpr ⟨k, i, hn⟩))
  exact all (Ideal.subset_span ⟨a, ha, j, hb⟩)

omit [T2Space G] [FiniteDimensional ℂ E] [CompactSpace G] in
private theorem affine_axes [IsIntegral X] {p : M ⟶ X} {l : ℕ} {x : Fin l → X.functionField}
    (row : nativeDiscPointCurveRow p x) {m : G → M} {A : Form E G 2} {d : ℕ}
    (proj : ∀ y, ProjectionAt p m A d y) {ι : Type*} {z : ι → M} {t : ι → Sc}
    (res : ResolutionCoordinates p z (d + 2)) (support : ∀ y i, 0 < t i y ↔ ¬ z i ⤳ m y)
    (c : G) (axes : ∃ χ : OpenPartialHomeomorph G (Model (d + 2)), c ∈ χ.source ∧ χ c = 0 ∧
      ContMDiffOn IC 𝓘(ℂ, Model (d + 2)) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℂ, Model (d + 2)) IC ∞ χ.symm χ.target ∧
      ∃ (I : Finset ι) (j : ι → Fin (d + 2)), Set.InjOn j (I : Set ι) ∧
        nativeDiscAxisGerms (fun q i => t i q) c χ I j) :
    nativeDiscAffineChart (fun q i => t i q) A d c := by
  obtain ⟨χ, hp, hz, hd, hf, I, j, hj, hu⟩ := axes
  have ht : (0 : Model (d + 2)) ∈ χ.target := hz ▸ χ.map_source hp
  refine ⟨χ, hp, hz, hd, hf, I, j, hj, hu, ?_⟩
  intro i hi
  obtain ⟨u, _, he⟩ := hu.2 i hi
  have hs : Tendsto (swapCoord d (j i)) (𝓝 0) (𝓝 0) := by
    simpa using (swapCoord d (j i)).continuous.tendsto 0
  have near := (χ.open_target.eventually_mem ht).and he
  filter_upwards [hs.eventually near.eventually_nhds] with v hgood
  intro y hy
  subst v
  let T := nativeDiscBranchAxis (j i)
  have hty := T.continuous.continuousAt (x := y)
  have hloc := hty.eventually hgood
  obtain ⟨U, hU, hne, hno, hic, ha, n, f, e, ρ, hdim, hρ, ev, H, hH⟩ := proj (χ.symm (T y))
  have eval := ((χ.continuousAt_symm hloc.self_of_nhds.1).comp hty).eventually ev
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  refine ⟨Γ(X, U), X.functionField, inferInstance, inferInstance, inferInstance,
    inferInstance, hno, hic, inferInstance, ha, l, n, x, f, fun w => e (χ.symm (T w)),
    ρ, H, row.1, hdim, hρ, eval.mono fun _ h => h.1, ?_, hH⟩
  intro a hmem k b hb
  filter_upwards [hloc, eval] with w hw hw'
  apply entry_vanish row U hU (e (χ.symm (T w))) _ a hmem k b hb
  have hw0 : t i (χ.symm (T w)) = 0 := by
    refine hw.2.2.trans ?_
    change u _ * ‖coord d (j i) (swapCoord d (j i) (tangentInclusion d w))‖ ^ 2 = 0
    simp
  have ker := hw'.2
  simp only [Function.comp_apply] at ker
  rw [ker, ← res.support]
  intro h
  exact ((support _ i).mpr (h i)).ne' hw0

/-- Apply the same projective inverse at every incident point. An axis
stays in the exceptional locus by its own vanishing component. The
potential and the projection can therefore be chosen at that point. -/
theorem resolution_factors [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (s : X ⟶ Sℂ)
    (a b : ℕ) (j : M ⟶ Proj (gradeℂ a)) (k : X ⟶ Proj (gradeℂ b))
    (r : G → (Sℂ ⟶ M)) {ι : Type*} [Finite ι] (z : ι → M)
    (d : ℕ) (h : SmoothRiemannianMetric II G) (A : Form E G 2) (t : ι → Sc) :
    ResolutionFactors p s a b j k r z d h A t := by
  unfold ResolutionFactors
  intro m ε hj hk baseM baseX norm dim res hr sec hd kh amb pos axes
  have : IsProper (baseℂ b) := (native_disc_marking_pointgrading b).2.2.2.2.1
  have : IsProper s := by rw [← baseX]; infer_instance
  obtain ⟨y, W, hy, hi⟩ := res.nonempty
  obtain ⟨x, row⟩ :=
    projective_inverse_row p s a j hj inferInstance baseM ⟨W, ⟨⟨_, hy⟩⟩, hi⟩
  have : ∀ w, IsLocalHom (ε w) := fun w => (native_disc_marking_pointevaluation p s (r w) (hr w)).1
  have sem := (native_disc_marking_pointpositive (gradeℂ b) (p ≫ k) MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) (native_disc_marking_pointgrading b).2.1 E m ε A sec amb).1
  have proj := point_projection p s b k r A d norm dim hr sec amb sem
  refine ⟨sem, factor_charts d h A t hd kh sem ?_⟩
  intro q
  exact factors_of_affine t sem q (affine_axes row proj res pos q (axes q))

end MMPCheck.Projective
end
