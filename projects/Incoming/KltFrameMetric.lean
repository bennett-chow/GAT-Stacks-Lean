/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming scalar equation.
-/
import RicciFlow.Analysis.Complex.ComplexMixedTraceVolume
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow

/-! # The incoming form and volume in one real tangent basis -/

noncomputable section

open Set Bundle Manifold ComplexManifold ComplexManifold.PotentialCurrent
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow FCapacityReferenceVolumeRicciProof
open scoped Manifold ContDiff

open private levi_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointleviflow

namespace MMPCheck

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [TopologicalSpace V] [ChartedSpace F V] [IsManifold 𝓘(ℂ, F) ∞ V]
attribute [local instance] ComplexManifold.realIsManifold

local notation "II" => 𝓘(ℝ, F)
local notation "Iₙ" => Fin (Module.finrank ℂ F)

/-- The coefficient of n! times Riemannian volume in the real basis of E. -/
def kltCoefficient (E : Module.Basis Iₙ ℂ F) (h : SmoothRiemannianMetric II V) (x : V) :
    ℝ :=
  ((Module.finrank ℂ F).factorial : ℝ) *
    Real.sqrt (MixedTrace.metricGram h x (complexRealBasis (E := F) E)).det

omit [FiniteDimensional ℂ F] in
theorem klt_coefficient_pos (E : Module.Basis Iₙ ℂ F)
    (h : SmoothRiemannianMetric II V) (x : V) : 0 < kltCoefficient E h x :=
  mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Real.sqrt_pos.mpr (MixedTrace.metricGram_posDef h x (complexRealBasis (E := F) E)).det_pos)

/-- The affine local potential realizes both slots of the prescribed metric.
This also identifies the off-diagonal entries of its real Gram determinant. -/
theorem klt_levi_pair {A B : Form F V 2} {H K : V → V → ℝ}
    (ha : nativeDiscPointModel H A) (hb : nativeDiscPointModel K B)
    {g : SmoothRiemannianMetric II V} (hg : CanonicalKahler.Hermitian g)
    {T t : ℝ} {φ : C^∞⟮II, V; ℝ⟯}
    (he : canonicalFundamentalForm g =
      A + t • (T⁻¹ • (B - A)) + manifoldDdc J φ φ.contMDiff)
    (x : V) (u w : TangentSpace II x) :
    localDdc (fun y => (1 - t / T) * H x y + t / T * K x y + φ y) x u (J x w) =
      g.inner x u w := by
  rw [levi_pair T t H K A B ha hb φ φ.contMDiff, ← manifoldDdc_eq_localDdc φ φ.contMDiff]
  change (A + t • (T⁻¹ • (B - A)) + manifoldDdc J φ φ.contMDiff) x ![u, J x w] = _
  rw [← he, canonicalFundamentalForm_apply g hg, hg]

variable [T2Space V] [SigmaCompactSpace V]

/-- Use the adapted volume written as R times n! times the volume of h.
The derivative in real flow time has the factor two. -/
theorem klt_log_speed (E : Module.Basis Iₙ ℂ F) (h g : SmoothRiemannianMetric II V)
    (x : V) {R : ℝ} (hR : 0 < R) :
    R * kltCoefficient E h x *
      Real.exp ((2 * Real.log (riemannianVolumeDensity h g x / R)) / 2) =
      kltCoefficient E g x := by
  have hp := (MixedTrace.metricGram_posDef h x (complexRealBasis (E := F) E)).det_pos
  have gp := (MixedTrace.metricGram_posDef g x (complexRealBasis (E := F) E)).det_pos
  have hr := MixedTrace.riemannianVolumeDensity_eq_gram_ratio h g x (complexRealBasis (E := F) E)
  rw [Real.sqrt_div gp.le] at hr
  have hv : 0 < riemannianVolumeDensity h g x := by
    rw [hr]
    exact div_pos (Real.sqrt_pos.mpr gp) (Real.sqrt_pos.mpr hp)
  rw [mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (div_pos hv hR), hr]
  unfold kltCoefficient
  have hh := (Real.sqrt_pos.mpr hp).ne'
  field_simp

end MMPCheck
end
