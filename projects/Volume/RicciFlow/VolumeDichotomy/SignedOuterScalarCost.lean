/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedExteriorScalarSwitch
import RicciFlow.VolumeDichotomy.ScalarTailSupport
import RicciFlow.VolumeDichotomy.HighPowerDensity

/-! # The fixed and switching scalar reaction gaps in the signed multiplier estimate -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- On the full switching band H has one uniform lower bound and the squared scalar
gradient one upper bound, both independent of T, the ramp and the exponent p. -/
theorem original_signed_switch_cost_bounds_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn)
    : ∃ B : ℝ, 0 < B ∧ ∀ x, 2 ≤ metricScalarAt g x → metricScalarAt g x ≤ 4 →
      normGradSqFun g (metricScalarAt g) x ≤ B ∧ ∀ T ≥ 4, -B ≤ scalarWeightH g f T x := by
  obtain ⟨m,hm,hfloor⟩ := scalar_lower_bound_of_zero_avr_at_center hn hdim hzero κ
    hcompare hreg hexclude
  obtain ⟨A,hA,hbound⟩ := scalar_quotients_on_tail_support_of_zero_avr hn hdim hzero κ
    hcompare hreg hexclude hm hfloor
  refine ⟨64*A+4,by positivity,?_⟩
  intro x hs hs'
  let S := metricScalarAt g x
  have hspos : 0 < S := by dsimp only [S]; linarith
  have h₂ : S^2 ≤ 4^2 := pow_le_pow_left₀ hspos.le hs' 2
  have h₃ : S^3 ≤ 4^3 := pow_le_pow_left₀ hspos.le hs' 3
  obtain ⟨hl,hz,_⟩ := hbound x (Or.inr hs')
  have hgrad := (div_le_iff₀ (pow_pos hspos 3)).mp (le_trans (le_abs_self _) hz)
  have hlap := (le_div_iff₀ (pow_pos hspos 2)).mp (abs_le.mp hl).1
  constructor
  · linarith only [hgrad,mul_le_mul_of_nonneg_left h₃ hA.le]
  intro T hT
  rw [scalarWeightH_eq_laplacian_ricci hn]
  have hTpos : 0 < T := by linarith
  have ht : 2/T ≤ 1 := (div_le_iff₀ hTpos).mpr (by linarith)
  have ht0 : 0 ≤ 2/T := by positivity
  have hL : -16*A ≤ laplacian (LeviCivita g) g (metricScalarAt g) x := by
    linarith only [hlap,mul_le_mul_of_nonneg_left h₂ hA.le]
  have hR : -4 ≤ 2*normSq0S g x 2 (metricRicciAt g x) - metricScalarAt g x := by
    linarith only [normSq0S_nonneg g x 2 (metricRicciAt g x),hs']
  have t₁ := mul_le_mul_of_nonneg_left hL (show 0 ≤ 2-2/T by linarith)
  have t₂ := mul_le_mul_of_nonneg_left hR (show 0 ≤ 1-2/T by linarith)
  nlinarith only [t₁,t₂,ht0,hA.le,mul_nonneg ht0 hA.le]

/-- The fixed negative scalar reaction pays all scalar-multiplier derivatives
on the outer branch. A single small exponent works before choosing N and ρ. -/
theorem signed_outer_derivative_cost_absorbed
    {B d : ℝ} (hB : 0 < B) (hd : 0 < d) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 ≤ p → p ≤ p₀ →
      ∀ S H Z h dh ddh Qa ρ : ℝ, 2 ≤ S → S ≤ 4 → -B ≤ H → 0 ≤ Z → Z ≤ B →
      0 ≤ h → dh ≤ 0 → |dh| ≤ p*h/S → ddh ≤ (1+p)*|dh|/S →
      Qa ≤ -d → 0 ≤ ρ → ρ ≤ 1/2 →
      h*(1-ρ)*Qa+(1-ρ)*(S/2)*(dh*H+ddh*Z) ≤ -(d/4)*h := by
  refine ⟨min 1 (d/(16*(B+1))), lt_min one_pos (by positivity),?_⟩
  intro p hp hp₀ S H Z h dh ddh Qa ρ hS hS' hH hZ hZ' hh hdh hslope hsecond hQ hρ hρ'
  have hp1 := hp₀.trans (min_le_left _ _)
  have hpB := (le_div_iff₀ (by positivity : 0 < 16*(B+1))).mp (hp₀.trans (min_le_right _ _))
  have hSpos : 0 < S := by linarith
  have hs := (le_div_iff₀ hSpos).mp hslope
  have hdd := (le_div_iff₀ hSpos).mp hsecond
  have hAbs := abs_nonneg dh
  have hs' : |dh| ≤ p*h := by nlinarith only [hs,mul_nonneg hAbs (show 0 ≤ S-1 by linarith)]
  have hdd' : ddh ≤ |dh| := by
    by_contra! hgt
    nlinarith only [hdd,mul_pos (sub_pos.mpr hgt) hSpos,
      mul_nonneg hAbs (show 0 ≤ S-(1+p) by linarith)]
  have hH' := mul_le_mul_of_nonpos_left hH hdh
  have hZc := (mul_le_mul_of_nonneg_right hdd' hZ).trans (mul_le_mul_of_nonneg_left hZ' hAbs)
  have hrow : dh*H+ddh*Z ≤ 2*B*(p*h) := by
    have hHabs : dh*H ≤ B*|dh| := by rw [abs_of_nonpos hdh]; linarith only [hH']
    linarith only [hHabs,hZc,mul_le_mul_of_nonneg_left hs' hB.le]
  have hL : (1-ρ)*(S/2) ≤ 2 := by
    nlinarith only [hS',mul_nonneg hρ hSpos.le]
  have hLpos : 0 ≤ (1-ρ)*(S/2) := mul_nonneg (by linarith) (by positivity)
  have hrow' := (mul_le_mul_of_nonneg_left hrow hLpos).trans
    (mul_le_mul_of_nonneg_right hL (by positivity))
  have hq' := mul_le_mul_of_nonneg_left hQ (mul_nonneg hh (by linarith : 0 ≤ 1-ρ))
  nlinarith only [hrow',hq',mul_le_mul_of_nonneg_right hpB hh,
    mul_nonneg hd.le (mul_nonneg hh (show 0 ≤ 1/2-ρ by linarith)),mul_nonneg hp hh,
    mul_nonneg (mul_nonneg hB.le hp) hh]

end RicciFlow.VolumeDichotomy
