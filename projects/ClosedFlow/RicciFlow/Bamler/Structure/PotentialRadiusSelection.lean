/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureRadiusContinuity
import RicciFlow.Bamler.Entropy.NashBasepoint

/-! # Potential-weighted selection on an actual compact fiber

This supplies the optimization step for the good-fiber argument in Bamler III,
Section 17 (`Cl_r_pp_point_picking`). Curvature radius is that of the entire
original source; the potential is that of its supplied pole kernel. A compact
fiber is represented by a compact space with its actual continuous inclusion.
No slicing or Morrey estimate is assumed proved here.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure

private theorem exists_weighted_radius_maximizer
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (R w : X → ℝ) (hR : Continuous R) (hw : Continuous w)
    (hRpos : ∀ x, 0 < R x) (hwnn : ∀ x, 0 ≤ w x)
    {c : ℝ} (hc : 0 < c) (hwle : ∀ x, w x ≤ c) (p : X) (hwp : w p = c) :
    ∃ q : X, 0 < w q ∧ R q ≤ R p ∧
      R q ≤ R p * (w q / c) ^ 4 ∧
      ∀ z, R q * (w z / w q) ^ 4 ≤ R z := by
  have hcont : Continuous (fun x => w x ^ 4 / R x) :=
    (hw.pow 4).div hR (fun x => (hRpos x).ne')
  obtain ⟨q, _, hq⟩ := isCompact_univ.exists_isMaxOn ⟨p, mem_univ p⟩ hcont.continuousOn
  have hbase := hq (mem_univ p)
  change w p ^ 4 / R p ≤ w q ^ 4 / R q at hbase
  rw [hwp] at hbase
  have hwq : 0 < w q := by
    have hpos := lt_of_lt_of_le (div_pos (pow_pos hc 4) (hRpos p)) hbase
    by_contra hn
    have hz : w q = 0 := le_antisymm (le_of_not_gt hn) (hwnn q)
    rw [hz, zero_pow (by decide : 4 ≠ 0), zero_div] at hpos
    exact (lt_irrefl 0) hpos
  have hRq : R q ≤ R p := by
    have hb := (div_le_div_iff₀ (hRpos p) (hRpos q)).mp hbase
    have hpow := pow_le_pow_left₀ (hwnn q) (hwle q) 4
    have hh : c ^ 4 * R q ≤ c ^ 4 * R p :=
      hb.trans (mul_le_mul_of_nonneg_right hpow (hRpos p).le)
    exact (mul_le_mul_iff_right₀ (pow_pos hc 4)).mp hh
  have hweighted : R q ≤ R p * (w q / c) ^ 4 := by
    rw [div_pow, ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hc 4)).mpr
    have hh := (div_le_div_iff₀ (hRpos p) (hRpos q)).mp hbase
    simpa only [mul_comm] using hh
  refine ⟨q, hwq, hRq, hweighted, ?_⟩
  intro z
  have hz := (div_le_div_iff₀ (hRpos z) (hRpos q)).mp (hq (mem_univ z))
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hwq 4)).mpr
  simpa only [mul_comm] using hz

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- A continuous cutoff of the ACTUAL kernel potential, capped at half the
initial sublevel weight. Its fourth power is used in the radius maximization. -/
def kernelPotentialCutoffWeight (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) (s T : ℝ) (pole : M) (F : ℝ) (x : M) : ℝ :=
  min (Real.exp (-F / 4) / 2)
    (max 0 (Real.exp (-kernelPotential g K s T pole x / 4) - Real.exp (-F / 4) / 2))

/-- On a compact actual fiber, a point initially in the F-sublevel produces
one selected point with no larger ORIGINAL curvature radius and at least half
the original potential weight. The global fourth-power radius comparison is
the quantitative output used in the subsequent path-stopping argument. -/
theorem exists_actual_potential_radius_weighted_selection
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hi : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (hs : s ∈ D.carrier) (pole : M)
    {Fiber : Type*} [TopologicalSpace Fiber] [CompactSpace Fiber] (ι : Fiber → M) (hι :
        Continuous ι)
    (p : Fiber) {F : ℝ} (hF : kernelPotential S.base.metric K s T pole (ι p) ≤ F)
    (hfinite : curvatureRadius S (ι p) s ≠ ⊤) :
    ∃ q : Fiber,
      0 < kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q) ∧
      curvatureRadius S (ι q) s ≤
        curvatureRadius S (ι p) s ∧
      Real.exp (-F / 4) / 2 <
        Real.exp (-kernelPotential S.base.metric K s T pole (ι q) / 4) ∧
      (curvatureRadius S (ι q) s).toReal ≤ (curvatureRadius S (ι p) s).toReal *
        (kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q) /
          (Real.exp (-F / 4) / 2)) ^ 4 ∧
      ∀ z : Fiber,
        (curvatureRadius S (ι q) s).toReal *
          (kernelPotentialCutoffWeight S.base.metric K s T pole F (ι z) /
            kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q)) ^ 4 ≤
        (curvatureRadius S (ι z) s).toReal := by
  let R (z : Fiber) := (curvatureRadius S (ι z) s).toReal
  let u (z : Fiber) := Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4)
  let c := Real.exp (-F / 4) / 2
  let w (z : Fiber) := min c (max 0 (u z - c))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hfin (x : M) : curvatureRadius S x s ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨hfinite, riemannianEDistOf_ne_top (S.base.metric s) x (ι p)⟩)
      (curvatureRadius_le_add_riemannianEDistOf S x (ι p) s)
  have hRpos (z : Fiber) : 0 < R z :=
    ENNReal.toReal_pos (curvatureRadius_pos S hS hs (ι z)).ne'
      (hfin (ι z))
  have hRc : Continuous (fun z : Fiber => curvatureRadius S (ι z) s) :=
    (continuousOn_curvatureRadius S hS hi hreg).comp_continuous
      (continuous_const.prodMk hι) (fun _ => ⟨hs, mem_univ _⟩)
  have hR : Continuous R := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact ContinuousAt.comp (f := fun w : Fiber => curvatureRadius S (ι w) s)
      (g := ENNReal.toReal) (x := z) (ENNReal.continuousAt_toReal (hfin (ι z))) hRc.continuousAt
  have hu : Continuous u := Real.continuous_exp.comp
    ((((kernelPotential_contMDiff hK has hsT hTb pole).continuous.comp hι).neg).div_const 4)
  have hw : Continuous w := continuous_const.min (continuous_const.max (hu.sub continuous_const))
  have hwnn (z : Fiber) : 0 ≤ w z := le_min hc.le (le_max_left _ _)
  have hwle (z : Fiber) : w z ≤ c := min_le_left _ _
  have hwp : w p = c := by
    apply min_eq_left
    apply le_trans ?_ (le_max_right _ _)
    have he : Real.exp (-F / 4) ≤ u p := by
      apply Real.exp_le_exp.mpr
      linarith only [hF]
    change Real.exp (-F / 4) / 2 ≤ u p - Real.exp (-F / 4) / 2
    linarith only [he]
  obtain ⟨q, hwq, hRq, hweighted, hcomp⟩ := exists_weighted_radius_maximizer R w hR hw hRpos
      hwnn hc hwle p hwp
  have huq : c < u q := by
    have hh : 0 < max 0 (u q - c) := hwq.trans_le (min_le_right _ _)
    by_contra hn
    rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt hn))] at hh
    exact (lt_irrefl 0) hh
  exact ⟨q, hwq, (ENNReal.toReal_le_toReal (hfin (ι q)) (hfin (ι p))).mp hRq, huq, hweighted, hcomp⟩

end RicciFlow.Bamler.Structure
