/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SectionRealization

/-! # The compact step from local squared norms on the resolution -/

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


open DifferentialGeometry.DifferentialForm (exteriorDerivative_add exteriorDerivative_smul)

/-- Realize the compact step without choosing section curvature or
supplying tangential estimates or fixed intersection numbers. -/
theorem resolution_step [IsIntegral M] [IsIntegral X] (p : M ⟶ X) (s : X ⟶ Sℂ)
    (a b : ℕ) (j : M ⟶ Proj (gradeℂ a)) (k : X ⟶ Proj (gradeℂ b))
    (r : G → (Sℂ ⟶ M)) {ι : Type*} [Finite ι] (z : ι → M)
    (d : ℕ) (h : SmoothRiemannianMetric II G) (A : Form E G 2) (t : ι → Sc)
    (δ : ℕ → ℝ) (g : ℕ → SmoothRiemannianMetric II G) (u : ℕ → Sc) (R : ℝ) :
    ResolutionStep p s a b j k r z d h A t δ g u R := by
  unfold ResolutionStep
  intro m ε hj hk baseM baseX norm dim res hr sec hd kh amb pos axes small lim kg bd form
  obtain ⟨sem, charts⟩ := resolution_factors p s a b j k r z d h A t
    hj hk baseM baseX norm dim res hr sec hd kh amb pos
    (native_disc_marking_pointaxes _ d hd axes).2
  have weights (i : ι) : SectionGerms (t i) := by
    intro y
    obtain ⟨_, f, H, _, _, e, _⟩ := axes y
    exact ⟨f i, H i, e.mono fun _ hw => hw i⟩
  have dense (i : ι) : Dense {y | 0 < t i y} := by
    obtain ⟨Ω, ae, val, _⟩ := charts i
    let : (vol h).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
    exact (vol h).dense_of_ae (ae.mono fun y hy => val ⟨y, hy⟩)
  choose χ hχ using fun i => (section_realization (t i) (weights i) (dense i)).exists
  have closed : IsClosedReal11 A := by
    refine ⟨?_, amb.1⟩
    have eq := (kg 0).2
    rw [form 0, exteriorDerivative_add, exteriorDerivative_add, exteriorDerivative_smul,
      kh.2, exteriorDerivative_manifoldDdc, smul_zero, add_zero, add_zero] at eq
    exact eq
  obtain ⟨β, step⟩ := resolved_step d h A t χ δ g u R hd kh closed (fun i => (hχ i).1)
    charts small lim kg bd form
  exact ⟨sem, χ, β, step, fun i => (hχ i).2⟩

end MMPCheck.Projective
end
