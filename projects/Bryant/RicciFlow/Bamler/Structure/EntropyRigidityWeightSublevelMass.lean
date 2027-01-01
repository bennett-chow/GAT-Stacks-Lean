/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.EntropyRigidityWeightMass
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-! # Mass of the actual entropy cutoff on a coordinate sublevel

Coordinate second moments and the actual potential/Gram errors control both
the mass retained by the cutoff and its continuous transition weight `w * (1 - w)`.
These are the probability-mass inputs to `Cl_m_12` in arXiv:2009.03243v2.
The sublevel is strict, as in the source, and every integrability fact is derived.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

namespace RicciFlow.Bamler.Structure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual cutoff retains probability mass on the strict coordinate sublevel,
and its continuous transition weight has small mass there. No coordinate regularity,
Jacobian, boundaryless, positive-dimension or supplied integrability premise is needed. -/
theorem entropyRigidityWeight_sublevel_mass_bounds
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (y : Fin (Module.finrank ℝ E) → M → ℝ)
    (hy : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i))
    {Z α W A δ : ℝ} (hZ : 0 < Z) (hα : 0 < α) (hW : W ≤ 0)
    (hmom : ∀ i, (∫ p, y i p ^ 2 ∂μ) ≤ A)
    (hdef : (∫ p, |f p - (∑ i, y i p ^ 2) / 4 - W| ∂μ) ≤ δ)
    (hgram : (∫ p, ∑ i, ∑ j,
      |g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
        (if i = j then 1 else 0)| ∂μ) ≤ δ) :
    let w := entropyRigidityWeight g f y Z α
    (1 - (Module.finrank ℝ E : ℝ) * A / (4 * Z) - δ - δ / Real.sqrt α ≤
      ∫ p in {p | (∑ i, y i p ^ 2) / 4 < Z}, w p ∂μ) ∧
    (∫ p in {p | (∑ i, y i p ^ 2) / 4 < Z}, w p * (1 - w p) ∂μ) ≤
      δ + δ / Real.sqrt α := by
  let w := entropyRigidityWeight g f y Z α
  let Q := fun p => (∑ i, y i p ^ 2) / 4
  let F := fun p => |f p - Q p - W|
  let L := fun p => ∑ i, ∑ j,
    |g.inner p (gradientFun g (y i) p) (gradientFun g (y j) p) -
      (if i = j then 1 else 0)|
  let R := fun p => F p + L p / Real.sqrt α
  let S := {p | Q p < Z}
  have hQ : Continuous Q :=
    (continuous_finsetSum _ fun i _ => (hy i).continuous.pow 2).div_const 4
  have hF : Continuous F := ((hf.continuous.sub hQ).sub continuous_const).abs
  have hL : Continuous L := by
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    let V (k : Fin (Module.finrank ℝ E)) : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨gradientFun g (y k), gradientFun_smooth g (hy k)⟩
    exact ((contMDiff_g_inner_of_smooth_sections g (V i) (V j)).continuous.sub
      continuous_const).abs
  have hQI : Integrable Q μ := hQ.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace Q)
  have hFI : Integrable F μ := hF.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace F)
  have hLI : Integrable L μ := hL.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace L)
  have hRI : Integrable R μ := hFI.add (hLI.div_const _)
  have hR (p : M) : 0 ≤ R p := add_nonneg (abs_nonneg _) (div_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
    (Real.sqrt_nonneg _))
  have hQ0 (p : M) : 0 ≤ Q p := div_nonneg
    (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hspec := entropyRigidityWeight_spec g hf y hy Z hα
  have hw : Continuous w := hspec.1.continuous
  have hwi (p : M) : w p ∈ Icc (0 : ℝ) 1 := hspec.2.1 p
  have hwI : Integrable w μ := hw.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace w)
  have hvI : Integrable (fun p => w p * (1 - w p)) μ :=
    (hw.mul (continuous_const.sub hw)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hS : MeasurableSet S := (isOpen_lt hQ continuous_const).measurableSet
  have hbad (p : M) (hp : p ∈ S) (hwp : w p < 1) : 1 ≤ R p :=
    entropyRigidityWeight_bad_point_bound g f y Z hα hW hp.le hwp
  have hRb : (∫ p, R p ∂μ) ≤ δ + δ / Real.sqrt α := by
    rw [show (∫ p, R p ∂μ) = (∫ p, F p ∂μ) + (∫ p, L p ∂μ) / Real.sqrt α by
      exact (integral_add hFI (hLI.div_const _)).trans (by rw [integral_div])]
    exact add_le_add hdef (div_le_div_of_nonneg_right hgram (Real.sqrt_nonneg _))
  have hyI (i : Fin (Module.finrank ℝ E)) : Integrable (fun p => y i p ^ 2) μ :=
    ((hy i).continuous.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hQb : (∫ p, Q p ∂μ) ≤ (Module.finrank ℝ E : ℝ) * A / 4 := by
    change (∫ p, (∑ i, y i p ^ 2) / 4 ∂μ) ≤ _
    rw [integral_div, integral_finsetSum _ (fun i _ => hyI i)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hmom i)
  constructor
  · have hpoint (p : M) : 1 ≤ S.indicator w p + Q p / Z + R p := by
      by_cases hp : p ∈ S
      · rw [indicator_of_mem hp]
        by_cases hwp : w p < 1
        · linarith [hbad p hp hwp, (hwi p).1, div_nonneg (hQ0 p) hZ.le]
        · linarith [le_of_not_gt hwp, hR p, div_nonneg (hQ0 p) hZ.le]
      · rw [indicator_of_notMem hp]
        have hq : Z ≤ Q p := le_of_not_gt hp
        have hd : (1 : ℝ) ≤ Q p / Z := (le_div_iff₀ hZ).mpr (by simpa using hq)
        linarith [hR p]
    have hm := integral_mono (integrable_const (1 : ℝ))
      (((hwI.indicator hS).add (hQI.div_const Z)).add hRI) hpoint
    simp only [Pi.add_apply] at hm
    rw [integral_add (f := fun p => S.indicator w p + Q p / Z)
        ((hwI.indicator hS).add (hQI.div_const Z)) hRI,
      integral_add (hwI.indicator hS) (hQI.div_const Z), integral_indicator hS,
      integral_div] at hm
    have hconst : (∫ _p : M, (1 : ℝ) ∂μ) = 1 := by simp
    rw [hconst] at hm
    have hQZ := div_le_div_of_nonneg_right hQb hZ.le
    have heq : (Module.finrank ℝ E : ℝ) * A / 4 / Z =
        (Module.finrank ℝ E : ℝ) * A / (4 * Z) := by ring
    rw [heq] at hQZ
    linarith
  · calc
      (∫ p in S, w p * (1 - w p) ∂μ) ≤ ∫ p in S, R p ∂μ := by
        apply setIntegral_mono_on hvI.integrableOn hRI.integrableOn hS
        intro p hp
        by_cases hwp : w p < 1
        · have hv : w p * (1 - w p) ≤ 1 := by nlinarith [(hwi p).1, (hwi p).2]
          exact hv.trans (hbad p hp hwp)
        · have heq : w p = 1 := le_antisymm (hwi p).2 (le_of_not_gt hwp)
          simpa only [heq, sub_self, mul_zero] using hR p
      _ ≤ ∫ p, R p ∂μ := setIntegral_le_integral hRI (Filter.Eventually.of_forall hR)
      _ ≤ δ + δ / Real.sqrt α := hRb

end RicciFlow.Bamler.Structure
