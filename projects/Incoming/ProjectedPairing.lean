/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ResolutionFactorInputs

/-! # Exceptional components on the prescribed projective resolution -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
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


attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

private theorem levi_pair {l : ℕ} (P : (Fin l → ℂ) → ℝ) (z : Fin l → ℂ) :
    ∃ H : (Fin l → ℂ) →L[ℝ] (Fin l → ℂ) →L[ℝ] ℝ,
      (∀ u, H u u = nativeDiscLevi P z u) ∧ ∀ u v, H u v = H v u := by
  let D := fderiv ℝ (fderiv ℝ P) z
  let R := (Complex.I • ContinuousLinearMap.id ℂ (Fin l → ℂ)).restrictScalars ℝ
  let C := D + D.bilinearComp R R
  refine ⟨(1 / 4 : ℝ) • (C + C.flip), ?_, ?_⟩
  · intro u
    change 1 / (4 : ℝ) * (D u u + D (R u) (R u) + (D u u + D (R u) (R u))) =
      (D u u + D (R u) (R u)) / 2
    ring
  · intro u v
    change 1 / (4 : ℝ) * (C u v + C v u) = 1 / 4 * (C v u + C u v)
    rw [add_comm]

omit [CompactSpace G] [T2Space G] [IsManifold IC ∞ G] [FiniteDimensional ℂ E] in
private lemma ratio_derivative {l : ℕ} (ρ : G → Fin l → ℂ) (y : G)
    (hol : ContMDiffAt IC 𝓘(ℂ, Fin l → ℂ) ∞ ρ y)
    (sm : ContDiffAt ℂ 2 (ρ ∘ (chartAt E y).symm) (chartAt E y y)) :
    ∀ u : TangentSpace II y, mfderiv II 𝓘(ℝ, Fin l → ℂ) ρ y u =
      fderiv ℂ (ρ ∘ (chartAt E y).symm) (chartAt E y y) u := by
  intro u
  have hd := mdifferentiableAt_real_of_complex (hol.mdifferentiableAt (by simp))
  have hs := (sm.differentiableAt (by decide)).fderiv_restrictScalars ℝ
  rw [mfderiv, ite_eq_left hd]
  simp only [mfld_simps, fderivWithin_univ]
  exact DFunLike.congr_fun hs u

omit [CompactSpace G] [T2Space G] [FiniteDimensional ℂ E] in
/-- Compute in the incident normalized coordinates. A polarization
on real tangent vectors requires no inverse to the differential. -/
theorem projected_pairing (A : Form E G 2) (sem : IsSemipositive11 A) {l : ℕ}
    (ρ : G → Fin l → ℂ) (P : (Fin l → ℂ) → ℝ) (y : G)
    (hol : ContMDiffAt IC 𝓘(ℂ, Fin l → ℂ) ∞ ρ y) :
    let c := chartAt E y
    let Z := ρ ∘ c.symm
    ContDiffAt ℂ 2 Z (c y) → ContDiffAt ℝ 2 P (Z (c y)) →
    (∀ w : TangentSpace II y, nativeDiscLevi (P ∘ Z) (c y) w = A y ![w, J y w]) →
    ∃ H : (Fin l → ℂ) →L[ℝ] (Fin l → ℂ) →L[ℝ] ℝ,
      let D := mfderiv II 𝓘(ℝ, Fin l → ℂ) ρ y
      ∀ u v, A y ![u, J y v] = H (D u) (D v) := by
  intro c Z sm smooth eq
  obtain ⟨H, diag, symm⟩ := levi_pair P (Z (c y))
  refine ⟨H, ?_⟩
  intro D
  let L : TangentSpace II y →L[ℝ] (Fin l → ℂ) := D
  change ∀ u v, A y ![u, J y v] = H (L u) (L v)
  have hd (u : TangentSpace II y) : A.twistedBilinear J y u u = H (L u) (L u) := by
    rw [DifferentialForm.twistedBilinear_apply, ← eq, diag]
    exact ((native_disc_pullback Z P _ sm smooth).2 u).trans
      (congrArg (nativeDiscLevi P (Z (c y))) (ratio_derivative ρ y hol sm u).symm)
  intro u v
  have cross := hd (u + v)
  simp only [map_add, _root_.add_apply] at cross
  have sq (x : G) (w : TangentSpace II x) : J x (J x w) = -w := canonicalRealTangentJ_sq x w
  rw [A.twistedBilinear_symm J sq sem.1 y v u, symm (L v) (L u)] at cross
  rw [← DifferentialForm.twistedBilinear_apply]
  linarith only [cross, hd u, hd v]

end MMPCheck.Projective
end
