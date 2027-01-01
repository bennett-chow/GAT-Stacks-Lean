/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyRescaledPhase
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldScalarLower

/-! # Lipschitz constants for blowdowns of the unnormalized physical potential -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Bamler.MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open scoped ENNReal NNReal Topology ContDiff Manifold
open BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
local notation "I₄" => 𝓘(ℝ, Euc 4)
universe u v
variable {M : Type u} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
    {A : Atlas M} {g : RiemannianMetric A} {f : SmoothFunction A}
    {I : Set ℝ} (F : MetricFlow.{v} I) (e : SliceCoordinates M F) (hI : Iio (0 : ℝ) ⊆ I)
    (b : I) (p : F.Slice b) (l : ℝ≥0) [NeZero l]

omit [MeasurableSpace M] [BorelSpace M] in
/-- A chartwise gradient bound bounds differences of the function along
all finite chart chains, and hence for the intrinsic orbifold distance. -/
theorem SmoothFunction.edist_le_mul_length (f : SmoothFunction A) {B : ℝ≥0} (hB : 0 < B)
    (hgrad : ∀ x, g.energy f x ≤ (B : ℝ) ^ 2) (x y : M) :
    edist (f x) (f y) ≤ (B : ℝ≥0∞) * g.lengthEDist x y := by
  have hseg (p : M) (u v : (A.chart p).Domain) : edist (f.lift p u) (f.lift p v) ≤
      (B : ℝ≥0∞) * g.chartEDist p u v := by
    apply edist_map_le_of_metric_mfderiv_bound (g.lift p) hB ((f.lift p).contMDiff.of_le (by simp))
    intro z v
    change |mvfderiv model (f.lift p) z v| ≤ (B : ℝ) * Real.sqrt ((g.lift p).inner z v v)
    have he : mvfderiv model (f.lift p) z v =
        (g.lift p).inner z (gradFun (g.lift p) (f.lift p) z) v := (inner_gradFun _ _ _ _).symm
    rw [he]
    apply ((g.lift p).abs_metric_inner_le_sqrt_metric_quadratic z _ _).trans
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply Real.sqrt_le_iff.mpr
    refine ⟨B.coe_nonneg,?_⟩
    have hh := hgrad ((A.chart p).project z)
    rw [g.energy_project] at hh
    exact hh
  have hchain {a b : M} {L : ℝ≥0∞} (h : g.ChainCost a b L) : edist (f a) (f b) ≤ (B:ℝ≥0∞)*L := by
    induction h with
    | refl => simp
    | prepend p u v _ ih =>
      rw [mul_add]
      exact (edist_triangle _ _ _).trans (add_le_add (hseg p u v) ih)
  have hB0 : (B:ℝ≥0∞) ≠ 0 := by exact_mod_cast hB.ne'
  change edist (f x) (f y) ≤ (B:ℝ≥0∞) * sInf {L | g.ChainCost x y L}
  rw [sInf_eq_iInf,ENNReal.mul_iInf_of_ne hB0 ENNReal.coe_ne_top]
  refine le_iInf fun L => ?_
  rw [ENNReal.mul_iInf_of_ne hB0 ENNReal.coe_ne_top]
  exact le_iInf fun h => hchain h

omit [MeasurableSpace M] [BorelSpace M] in
/-- The original Hamilton energy bounds the Lipschitz constant on every
rescaled strict-past slice by its square root, uniformly in pole and scale. -/
theorem CylindricalModel.lipschitzWith_rescaled_steady_potential (S : CylindricalModel g f)
    (hd : ∀ t x y, edist (negativeCoordinates F e hI t x) (negativeCoordinates F e hI t y) =
      g.lengthEDist x y)
    {E : ℝ} (hE : 0 < E) (henergy : ∀ x, g.scalar x + g.energy f x = E)
    (hb : (b : ℝ) ≤ 0) (s : (F.rescaledPointedPair b p l).times) :
    LipschitzWith (⟨Real.sqrt E, Real.sqrt_nonneg E⟩ : ℝ≥0)
      (fun y => (l : ℝ) * f (steadyPoint e b p l s y)) := by
  let a := F.pointedPhysicalTime b p l s
  let a' : Iio (0 : ℝ) :=
    ⟨a,(show (a : ℝ) < b from F.pointedPhysicalTime_lt_pole b p l s).trans_le hb⟩
  let B : ℝ≥0 := ⟨Real.sqrt E,Real.sqrt_nonneg E⟩
  have hB : 0 < B := Real.sqrt_pos.mpr hE
  have hgrad (x : M) : g.energy f x ≤ (B:ℝ)^2 := by
    rw [show (B:ℝ)^2 = E from Real.sq_sqrt hE.le, ← henergy x]
    exact le_add_of_nonneg_left (S.scalar_nonneg x)
  have hL (x y : M) : |f x - f y| ≤ Real.sqrt E * dist (e a x) (e a y) := by
    have h := f.edist_le_mul_length hB hgrad x y
    rw [← hd a'] at h
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) h
    change (edist (f x) (f y)).toReal ≤ ((B:ℝ≥0∞) * edist (e a x) (e a y)).toReal at hh
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal,← dist_edist,← dist_edist,Real.dist_eq] at hh
    exact hh
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let u := steadyPoint e b p l s
  let j := F.pointedPhysicalPoint b p l s
  have hxy : |f (u x) - f (u y)| ≤ Real.sqrt E * dist (j x) (j y) := by
    have hh : |f (u x) - f (u y)| ≤ Real.sqrt E *
        dist (e a ((e a).symm (j x))) (e a ((e a).symm (j y))) := hL (u x) (u y)
    simpa only [Homeomorph.apply_symm_apply] using hh
  have hdist : dist x y = (l : ℝ) * dist (j x) (j y) := by
    simpa only [← dist_edist, ENNReal.toReal_mul, ENNReal.coe_toReal]
      using congrArg ENNReal.toReal (F.edist_pointedPhysicalPoint b p l s x y)
  rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg l.coe_nonneg, hdist]
  change _ ≤ Real.sqrt E * (_ * _)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hxy l.coe_nonneg

end BryantOrbifold
