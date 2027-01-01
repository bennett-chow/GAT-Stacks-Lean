/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialLawInputs

/-! # The regular chart equation from a compact smooth step -/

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
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)

variable [T2Space G] [CompactSpace G]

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

local notation "Sc" => C^∞⟮I, G; ℝ⟯
open MeasureTheory.RegularMassChart
variable {ι : Type*} [Fintype ι]

open Matrix

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℂ E] in
private theorem positive_frame (h : SmoothRiemannianMetric I G) (x : G)
    (e : Module.Basis κ ℂ E) (H : Matrix κ κ ℂ)
    (hh : H.IsHermitian) (pair : FrameQuadratic e h x H) : H.PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨hh, ?_⟩
  intro w hw
  let v := e.equivFun.symm (star w)
  have hv : v ≠ 0 := e.equivFun.symm.map_ne_zero_iff.mpr (star_ne_zero.mpr hw)
  have pos := h.pos x v hv
  rw [pair v, show e.equivFun v = star w from e.equivFun.apply_symm_apply _,
    star_star, Matrix.chartValue] at pos
  exact Complex.lt_def.mpr ⟨by simpa only [Complex.zero_re] using
    (pos_of_mul_pos_right pos two_pos.le), (hh.im_star_dotProduct_mulVec_self w).symm⟩

omit [T2Space G] [CompactSpace G] [FiniteDimensional ℂ E] in
private theorem hermitian_frame (h : SmoothRiemannianMetric I G)
    (herm : CanonicalKahler.Hermitian h) (x : G) (e : Module.Basis κ ℂ E) :
    ∃ H : Matrix κ κ ℂ, H.IsHermitian ∧ FrameQuadratic e h x H := by
  obtain ⟨M, hm⟩ := frame_realization h herm x e
  have symm : (M + Mᴴ).IsHermitian := by simp [Matrix.IsHermitian, add_comm]
  refine ⟨(2 : ℝ)⁻¹ • (M + Mᴴ), symm.smul (star_trivial _), fun v => ?_⟩
  have same (w : κ → ℂ) : (star w ⬝ᵥ (Mᴴ *ᵥ w)).re = (star w ⬝ᵥ (M *ᵥ w)).re := by
    rw [dotProduct_mulVec, vecMul_conjTranspose, star_star, star_dotProduct]
    simp
  rw [hm v]
  simp only [Matrix.chartValue, smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul,
    add_mulVec, dotProduct_add, Complex.add_re, same]
  ring

private theorem coefficient_exp (h g : SmoothRiemannianMetric I G) (z : G → ℝ)
    (sm : ContMDiff I 𝓘(ℝ) ∞ z)
    (mass : kahlerVolume g = (kahlerVolume h).withDensity
      (fun x => ENNReal.ofReal (Real.exp (z x))))
    (x : G) (e : Module.Basis κ ℂ E) :
    kltCoefficient e h x * Real.exp (z x) = kltCoefficient e g x := by
  have speed := speed_of_measure h g (fun _ => 1) (fun y => 2 * z y)
    continuous_const (fun _ => one_pos) (continuous_const.mul sm.continuous) (by
      simpa only [adaptedVolume, kahlerVolume, mul_one,
        show ∀ y, 2 * z y / 2 = z y by intro y; ring] using mass)
  have eq := klt_log_speed e h g x (R := 1) one_pos
  rw [one_mul, ← speed x, mul_div_cancel_left₀ _ two_ne_zero] at eq
  exact eq


end MMPCheck.Projective
end
