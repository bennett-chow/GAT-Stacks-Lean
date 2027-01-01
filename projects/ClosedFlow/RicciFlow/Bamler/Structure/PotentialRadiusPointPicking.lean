/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.PotentialRadiusChains
import Mathlib.Algebra.Order.Floor.Semiring

/-! # Quantitative potential-preserving point selection

Bamler III, arXiv:2009.03243v2, `Cl_r_pp_point_picking` (a)--(c).
Compact maximization and genuine intrinsic geodesic chains give one point q
and the half-radius bound on its entire intrinsic D*r(q) ball. Only the local
fourth-root potential oscillation estimate remains a geometric input. The
weighted-radius comparison and q-dependent chain budget are conclusions of
the proof, not caller hypotheses. All curvature radii use the original flow.
-/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure

/-- An explicit uniform radius threshold for the finite-chain argument.
Its inputs are the oscillation constant, potential level, and ball multiplier. -/
def potentialRadiusPointPickingThreshold (C F D : ℝ) : ℝ :=
  min (1 / 10) (((Real.exp (-F / 4) / 2) /
    (20 * ((Nat.ceil (20 * D) + 1 : ℕ) : ℝ) * (C + 1))) ^ 4)

/-- The threshold is positive and at most one tenth. -/
theorem potentialRadiusPointPickingThreshold_mem {C : ℝ} (hC : 0 ≤ C) (F D : ℝ) :
    potentialRadiusPointPickingThreshold C F D ∈ Ioc (0 : ℝ) (1 / 10) := by
  constructor
  · unfold potentialRadiusPointPickingThreshold
    apply lt_min (by norm_num)
    apply pow_pos
    apply div_pos (by positivity)
    have hm : (0 : ℝ) < ((Nat.ceil (20 * D) + 1 : ℕ) : ℝ) := by positivity
    exact mul_pos (mul_pos (by norm_num) hm) (by linarith only [hC])
  · exact min_le_left _ _

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

/-- From an actual sublevel bad point, obtain one potential-retaining point
with no larger original radius and a half-radius bound on the WHOLE intrinsic
ball centered at that same point. The sole analytic geometric input is the
uniform local h^(1/4) oscillation bound; no chosen-point budget is assumed. -/
theorem exists_actual_potential_radius_point_picking
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hi : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (hs : s ∈ D.carrier) (pole : M)
    {F₀ Fiber : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace Fiber] [ChartedSpace F₀ Fiber] [IsManifold 𝓘(ℝ, F₀) ∞ Fiber]
    [CompactSpace Fiber] [T2Space Fiber] [PreconnectedSpace Fiber]
    (gFiber : SmoothRiemannianMetric 𝓘(ℝ, F₀) Fiber) (ι : Fiber → M) (hι : Continuous ι)
    {C F D₀ : ℝ} (hC : 0 ≤ C) (hD : 0 < D₀)
    (hosc : ∀ z z' : Fiber, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
      h ≤ (curvatureRadius S (ι z) s).toReal →
      Real.exp (-F / 4) / 2 < Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) →
      riemannianEDistOf gFiber z z' < ENNReal.ofReal (h / 10) →
      |Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) -
        Real.exp (-kernelPotential S.base.metric K s T pole (ι z') / 4)| ≤ C * h ^ (1 / 4 : ℝ))
    (p : Fiber) (hF : kernelPotential S.base.metric K s T pole (ι p) ≤ F)
    (hbad : curvatureRadius S (ι p) s <
      ENNReal.ofReal (potentialRadiusPointPickingThreshold C F D₀)) :
    ∃ q : Fiber,
      Real.exp (-F / 4) / 2 <
        Real.exp (-kernelPotential S.base.metric K s T pole (ι q) / 4) ∧
      curvatureRadius S (ι q) s ≤ curvatureRadius S (ι p) s ∧
      curvatureRadius S (ι q) s <
        ENNReal.ofReal (potentialRadiusPointPickingThreshold C F D₀) ∧
      ∀ z : Fiber, riemannianEDistOf gFiber q z <
        ENNReal.ofReal (D₀ * (curvatureRadius S (ι q) s).toReal) →
        (curvatureRadius S (ι q) s).toReal / 2 ≤ (curvatureRadius S (ι z) s).toReal := by
  let c := Real.exp (-F / 4) / 2
  let m : ℕ := Nat.ceil (20 * D₀) + 1
  let α := c / (20 * (m : ℝ) * (C + 1))
  let σ := potentialRadiusPointPickingThreshold C F D₀
  have hc : 0 < c := by dsimp only [c]; positivity
  have hmpos : 0 < (m : ℝ) := by dsimp only [m]; positivity
  have hm : 20 * D₀ < (m : ℝ) := by
    have hh := Nat.le_ceil (20 * D₀)
    dsimp only [m]
    push_cast
    linarith only [hh]
  have hC1 : 0 < C + 1 := by linarith only [hC]
  have hα : 0 < α := div_pos hc (mul_pos (mul_pos (by norm_num) hmpos) hC1)
  have hσ : σ ∈ Ioc (0 : ℝ) (1 / 10) :=
    potentialRadiusPointPickingThreshold_mem hC F D₀
  have hfinite : curvatureRadius S (ι p) s ≠ ⊤ := ne_top_of_lt hbad
  obtain ⟨q, hwq, hqp, huq, hweighted, hcompare⟩ :=
    exists_actual_potential_radius_weighted_selection S hS hi hreg hK has hsT hTb hs pole
      ι hι p hF hfinite
  let R := (curvatureRadius S (ι q) s).toReal
  let w := kernelPotentialCutoffWeight S.base.metric K s T pole F (ι q)
  have hRqfin : curvatureRadius S (ι q) s ≠ ⊤ := ne_top_of_le_ne_top hfinite hqp
  have hR : 0 < R := ENNReal.toReal_pos (curvatureRadius_pos S hS hs (ι q)).ne' hRqfin
  have hw : 0 < w := hwq
  have hratio : 0 < w / c := div_pos hw hc
  have hpσ : (curvatureRadius S (ι p) s).toReal < σ := by
    have hh := (ENNReal.toReal_lt_toReal hfinite ENNReal.ofReal_ne_top).mpr hbad
    change (curvatureRadius S (ι p) s).toReal < (ENNReal.ofReal σ).toReal at hh
    rw [ENNReal.toReal_ofReal hσ.1.le] at hh
    exact hh
  have hσα : σ ≤ α ^ 4 := min_le_right _ _
  have hRfour : R < (α * (w / c)) ^ 4 := by
    calc
      R ≤ (curvatureRadius S (ι p) s).toReal * (w / c) ^ 4 := hweighted
      _ < σ * (w / c) ^ 4 := mul_lt_mul_of_pos_right hpσ (pow_pos hratio 4)
      _ ≤ α ^ 4 * (w / c) ^ 4 := mul_le_mul_of_nonneg_right hσα (pow_nonneg hratio.le 4)
      _ = _ := (mul_pow _ _ _).symm
  have hRσ : R < σ :=
    (ENNReal.toReal_le_toReal hRqfin hfinite).mpr hqp |>.trans_lt hpσ
  let root := (R / 2) ^ (1 / 4 : ℝ)
  have hroot : 0 ≤ root := Real.rpow_nonneg (by linarith only [hR]) _
  have hrootfour : root ^ 4 = R / 2 := by
    have hh := Real.rpow_inv_natCast_pow (n := 4) (by linarith only [hR] : 0 ≤ R / 2)
      (by decide : (4 : ℕ) ≠ 0)
    norm_num only [show ((4 : ℕ) : ℝ)⁻¹ = (1 / 4 : ℝ) by norm_num] at hh
    exact hh
  have hrootlt : root < α * (w / c) := by
    apply (pow_lt_pow_iff_left₀ hroot (mul_pos hα hratio).le (by decide : (4 : ℕ) ≠ 0)).mp
    rw [hrootfour]
    exact (by linarith only [hR] : R / 2 ≤ R).trans_lt hRfour
  let L := C * root
  have hL : 0 ≤ L := mul_nonneg hC hroot
  have hbudget : (m : ℝ) * L < (1 - (9 / 10 : ℝ)) * w := by
    have hcoef : C / (20 * (C + 1)) < (1 / 10 : ℝ) := by
      apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 20) hC1)).mpr
      nlinarith only [hC]
    calc
      (m : ℝ) * L ≤ (m : ℝ) * (C * (α * (w / c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrootlt.le hC) hmpos.le
      _ = (C / (20 * (C + 1))) * w := by
        dsimp only [α]
        field_simp [hc.ne', hmpos.ne', hC1.ne']
      _ < (1 / 10 : ℝ) * w := mul_lt_mul_of_pos_right hcoef hw
      _ = _ := by ring
  have hosc' (z z' : Fiber)
      (hz : R / 2 ≤ (curvatureRadius S (ι z) s).toReal)
      (hu : c < Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4))
      (hd : riemannianEDistOf gFiber z z' < ENNReal.ofReal (R / 20)) :
      |Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) -
        Real.exp (-kernelPotential S.base.metric K s T pole (ι z') / 4)| ≤ L := by
    have hsmall : R / 2 ≤ (1 / 10 : ℝ) := by linarith only [hRσ, hσ.2, hR]
    apply hosc z z' (R / 2) ⟨by linarith only [hR], hsmall⟩ hz hu
    simpa only [show R / 2 / 10 = R / 20 by ring] using hd
  refine ⟨q, huq, hqp, hqp.trans_lt hbad, ?_⟩
  intro z hz
  exact (actual_potential_radius_half_bound_on_intrinsic_ball S K s T pole F gFiber ι q
    hR hwq hcompare (by norm_num : (0 : ℝ) < 9 / 10) (by norm_num) hL hosc'
    hD m hm hbudget z hz).2

end RicciFlow.Bamler.Structure
