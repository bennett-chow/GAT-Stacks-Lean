/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import EquationSmoothingInputs

/-! # Matching the same smoothed metrics to the interior jets -/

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

open MeasureTheory.RegularMassChart
open private real_dir imag_dir from RicciFlow.Analysis.Elliptic.ChartDisks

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


private theorem hess_line {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (Q : R → ℝ) (z : R) (c : ℝ) (line : ∀ t : ℝ, Q (t • z) = t * t * c / 2) :
    Real.axisHessian Q z z = c := by
  have first : deriv (fun t : ℝ => Q (t • z)) = fun t => t * c := by
    funext t
    simp_rw [line]
    have h := (((hasDerivAt_id' t).mul (hasDerivAt_id' t)).mul_const c).div_const 2
    refine h.deriv.trans ?_
    ring
  rw [Real.axisHessian_self, first, ((hasDerivAt_id' 0).mul_const c).deriv, one_mul]

omit [FiniteDimensional ℂ E] [T2Space G] [CompactSpace G] in
/-- The Levi matrix of half the frozen real quadratic form in the
given coordinates has the required conjugate-slot convention. -/
theorem frame_realization (h : SmoothRiemannianMetric I G) : FrameRealization h := by
  intro herm x e
  let L := e.equivFun.symm.toContinuousLinearEquiv
  let Q := fun z => h.inner x (L z) (L z) / 2
  have smooth : ContDiffAt ℝ ∞ Q 0 := by
    have sm : ContDiff ℝ ∞ (fun z => (L z : TangentSpace I x)) := L.contDiff.restrict_scalars ℝ
    exact ((((h.inner x).contDiff.comp sm).clm_apply sm).div_const 2).contDiffAt
  refine ⟨Real.chartLevi Q realAxis imagAxis, ?_⟩
  have line (z : κ → ℂ) : Real.axisHessian Q z z = h.inner x (L z) (L z) := by
    apply hess_line
    intro s
    have mul : (L (s • z) : TangentSpace I x) = s • (L z : TangentSpace I x) :=
      L.toLinearEquiv.map_smul_of_tower s z
    have aux (w : TangentSpace I x) :
        h.inner x (s • w) (s • w) / 2 = s * s * h.inner x w w / 2 := by
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    unfold Q
    rw [mul]
    exact aux (L z)
  intro v
  rw [Matrix.chartValue, Real.chartLevi_quadratic smooth, real_dir, imag_dir, line, line]
  have hJ : h.inner x (Complex.I • v) (Complex.I • v) = h.inner x v v := by
    have H := herm x v v
    rw [FCapacityNineConsumers.canonicalRealTangentJ_eq_smul (E := E) x v] at H
    exact H
  have inv : L (e.equivFun v) = v := e.equivFun.symm_apply_apply v
  simp only [star_star, map_smul, inv, Complex.ofReal_re, hJ]
  ring

end MMPCheck.Projective
end
