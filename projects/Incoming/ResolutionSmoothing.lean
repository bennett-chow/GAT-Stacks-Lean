/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ResolutionSmoothingInputs

/-! # Global lower comparison for a fixed implicit spatial step -/

noncomputable section

open Bundle Set Filter Manifold ComplexManifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.CurvedMapEnergy
open scoped Manifold ContDiff BigOperators

open MeasureTheory DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Topology ENNReal

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    {B : Type*} [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℂ, F) ∞ B]

local notation "I" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)

variable [T2Space G] [CompactSpace G] [T2Space B]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "vol" => riemannianVolumeMeasure I G

open ContinuousLinearMap
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open MixedTrace
open ComplexManifold.PotentialCurrent
open FCapacityCanonicalApproximation FCapacityPotentialRicciFlow
open FCapacityReferenceVolumeRicciProof FCapacityPotentialRicciFlowProof
open DifferentialGeometry.Geometry DifferentialGeometry.PDE.RicciFlow

open scoped Matrix ComplexOrder

local notation "n" => Module.finrank ℂ E
local notation "κ" => Fin n

variable {S : Type*}
private local instance (Ω : TopologicalSpace.Opens G) : MeasurableSpace Ω := borel Ω
private local instance (Ω : TopologicalSpace.Opens G) : BorelSpace Ω := ⟨rfl⟩


open CategoryTheory AlgebraicGeometry HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun b : ℕ => MvPolynomial.homogeneousSubmodule (Fin (b + 1)) ℂ)
local notation "baseℂ" => (fun b : ℕ =>
  Proj.toSpecZero (gradeℂ b) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants b)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


local notation "Sc" => C^∞⟮I, G; ℝ⟯

open DifferentialGeometry.DifferentialForm (exteriorDerivative_add exteriorDerivative_smul)

omit [FiniteDimensional ℂ F] [T2Space B] in
/-- Fixed-step metric smoothing on the supplied chart of the
prescribed resolution. The open slope and compact volume equality
refer to exactly the same section factors. -/
theorem resolution_smoothing [ConnectedSpace G] [IsIntegral M] [IsIntegral X]
    (p : M ⟶ X) (s : X ⟶ Sℂ)
    (b₀ b₁ : ℕ) (j : M ⟶ Proj (gradeℂ b₀)) (i : X ⟶ Proj (gradeℂ b₁))
    (pt : G → (Sℂ ⟶ M)) {ι : Type*} [Fintype ι] (z : ι → M) (d : ℕ)
    (h : SmoothRiemannianMetric I G) (A A₀ : Form E G 2) (t : ι → Sc) (a : ι → ℝ)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric I G) (q : Sc)
    (u r : ℕ → Sc) (l c : ℝ) (k : SmoothRiemannianMetric IF B) (f : G → B)
    (Ω : TopologicalSpace.Opens G) (W : Ω → ℝ) (C : RegularMassChart Ω S n)
    (e : Ω → Module.Basis κ ℂ E) (A' : Form E Ω 2) (V : ℕ → S → ℝ) :
    ResolutionSmoothing p s b₀ b₁ j i pt z d h A A₀ t a δ g q u r l c k f Ω W C e A' V := by
  unfold ResolutionSmoothing
  intro m ε ν μ hj hi baseM baseX norm dim res hr sec hd kh amb pos axes
    patch small lim klt op hl old kg form mass hc major prev center agree value
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hd]; omega)
  have : ∀ w, IsLocalHom (ε w) := fun w =>
    (native_disc_marking_pointevaluation p s (pt w) (hr w)).1
  have sem := (native_disc_marking_pointpositive (gradeℂ b₁) (p ≫ i) MvPolynomial.X
    (MvPolynomial.isHomogeneous_X ℂ) (native_disc_marking_pointgrading b₁).2.1 E m ε A sec amb).1
  have closed : IsClosedReal11 A := by
    refine ⟨?_, amb.1⟩
    have eq := (kg 0).2
    rw [form 0, exteriorDerivative_add, exteriorDerivative_add, exteriorDerivative_smul,
      kh.2, exteriorDerivative_manifoldDdc, smul_zero, add_zero, add_zero] at eq
    exact eq
  have nonneg (i : ι) (y : G) : 0 ≤ t i y := by
    obtain ⟨_, _, _, _, _, germs, _⟩ := axes y
    obtain ⟨_, _, positive, equality⟩ := germs.self_of_nhds i
    exact (mul_nonneg positive.le (sq_nonneg _)).trans_eq equality.symm
  obtain ⟨R, hR, size⟩ := spatial_bound h A t a δ g q u r l kh closed sem patch nonneg
    small lim klt hl old kg form mass
  obtain ⟨_, χ, β, step, _⟩ := resolution_step p s b₀ b₁ j i pt z d h A t δ g u R
    hj hi baseM baseX norm dim res hr sec hd kh amb pos axes small lim kg size form
  have aff := compact_affine_volume Ω W h A A₀ t χ a q l step.sectionLaw op
  exact equation_smoothing (d := d + 1) Ω C e A' V β h A A₀ t χ a δ g q u r l c R k f
    center agree value step hR ⟨hl, hc, major, prev, aff, mass⟩

end MMPCheck.Projective
end
