/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Volume.Noncollapse
import RicciFlow.Geometry.Curvature.Metric.NormConversion

/-!
# Noncollapse at every center in a terminal ball

One original-reference basepoint entropy bound gives smaller-scale entropy
bounds at all points of a terminal ball. The actual waiting-time Lipschitz
estimate produces every scalar input used for this comparison. A local
terminal curvature bound then supplies the scalar upper bound needed by
the actual-kernel noncollapse theorem.

The inner center ball is closed and the outer curvature ball is open.
Every positive radius below the supplied cutoff is covered by one explicit
coefficient. This supports the local compactness arguments in Section 10
of Bamler I, arXiv:2008.07093v3; it does not assert an original-reference
entropy lower bound at other poles or a completed regularity theorem.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Volume

/-- The explicit volume coefficient from one basepoint entropy bound and
the actual waiting-time spatial entropy comparison. -/
def allCenterNoncollapseConstant (n : ℕ) (Y R τ : ℝ) : ℝ :=
  noncollapseVolumeConstant n *
    Real.exp (-Y - 2 * Real.sqrt (2 * (n : ℝ) / 3) * R / Real.sqrt τ)

/-- Positivity of the coefficient does not need restrictions on its
real arguments; its geometric use has positive time scale. -/
theorem allCenterNoncollapseConstant_pos (n : ℕ) (Y R τ : ℝ) :
    0 < allCenterNoncollapseConstant n Y R τ :=
  mul_pos (noncollapseVolumeConstant_pos n) (Real.exp_pos _)

/-- Joint continuous dependence on entropy deficit, terminal radius and
positive reference scale. The dimension is fixed. -/
theorem continuousOn_allCenterNoncollapseConstant (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => allCenterNoncollapseConstant n p.1 p.2.1 p.2.2)
      {p | 0 < p.2.2} := by
  intro p hp
  have hnum : Continuous (fun q : ℝ × ℝ × ℝ =>
      2 * Real.sqrt (2 * (n : ℝ) / 3) * q.2.1) := by fun_prop
  have hden : Continuous (fun q : ℝ × ℝ × ℝ => Real.sqrt q.2.2) := by fun_prop
  have hne : Real.sqrt p.2.2 ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  have harg : ContinuousAt (fun q : ℝ × ℝ × ℝ =>
      -q.1 - 2 * Real.sqrt (2 * (n : ℝ) / 3) * q.2.1 / Real.sqrt q.2.2) p :=
    continuousAt_fst.neg.sub (hnum.continuousAt.div hden.continuousAt hne)
  have hc : ContinuousAt
      (fun q : ℝ × ℝ × ℝ => allCenterNoncollapseConstant n q.1 q.2.1 q.2.2) p :=
    continuousAt_const.mul (Real.continuous_exp.continuousAt.comp harg)
  exact hc.continuousWithinAt

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An original-reference entropy bound at one pole and curvature on an
open outer terminal ball give volume lower bounds at every center of the
closed inner ball and every positive smaller radius. All scalar and
smaller-scale entropy inputs are produced from the actual Ricci flow. -/
theorem volume_ball_ge_of_basepoint_entropy_and_curvature
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b t τ R q₀ C Y : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (hτ : 0 < τ) (hR : 0 ≤ R) (hq₀ : 0 < q₀) (hsmall : q₀ ≤ Real.sqrt τ / 2)
    (hC : 0 ≤ C) (hcap : (Module.finrank ℝ E : ℝ) ^ 2 * C * q₀ ^ 2 ≤ 1)
    (hpast : a ≤ t - τ) (htb : t ≤ b) (hn : 0 < Module.finrank ℝ E) (x : M)
    (hN : -Y ≤ pointedNashEntropy S.family.metric K (t - τ) t x)
    (hRm : ∀ y ∈ riemannianBallOf (S.family.metric t) x (R + q₀),
      curvDerivNorm 0 (S.family.metric t) y ≤ C) :
    ∀ y ∈ riemannianClosedBallOf (S.family.metric t) x R,
      ∀ q : ℝ, 0 < q → q ≤ q₀ →
      allCenterNoncollapseConstant (Module.finrank ℝ E) Y R τ * q ^ Module.finrank ℝ E ≤
        (sliceVolume S.family.metric t).real (riemannianBallOf (S.family.metric t) y q) := by
  let : ConnectedSpace M := ⟨⟨x⟩⟩
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  let g := S.family.metric t
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let n := Module.finrank ℝ E
  let ρ := Real.sqrt τ / 2
  have hsqrt : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hρ : 0 < ρ := half_pos hsqrt
  have hfour : 4 * ρ ^ 2 = τ := by
    dsimp only [ρ]
    nlinarith only [Real.sq_sqrt hτ.le]
  have hρτ : ρ ^ 2 ≤ τ := by nlinarith only [hfour, sq_nonneg ρ]
  have hlip := pointedNashEntropy_lipschitz_of_waiting_time S hS hK hg hflow hcarrier
    hρ (by rw [hfour]; exact hpast) htb hn
  have hmono (z : M) := pointedNashEntropy_antitoneOn_scale S hS hK hg htb
    (fun v hv => hflow ⟨hv.1, hv.2.trans_le htb⟩)
    (fun v hv => hcarrier ⟨hv.1, hv.2.trans htb⟩) hn z
  have hρscale : ρ ^ 2 ∈ Ioc 0 (t - a) :=
    ⟨sq_pos_of_pos hρ, by linarith only [hpast, hρτ]⟩
  have hτscale : τ ∈ Ioc 0 (t - a) := ⟨hτ, by linarith only [hpast]⟩
  have hNx : -Y ≤ pointedNashEntropy S.family.metric K (t - ρ ^ 2) t x :=
    hN.trans (hmono x hρscale hτscale hρτ)
  intro y hy q hq hqq₀
  have hqρ : q ≤ ρ := hqq₀.trans hsmall
  have hqρsq : q ^ 2 ≤ ρ ^ 2 := (sq_le_sq₀ hq.le hρ.le).mpr hqρ
  have hqτ : q ^ 2 ≤ τ := hqρsq.trans hρτ
  have hyR : (riemannianEDistOf g x y).toReal ≤ R := calc
    _ ≤ (ENNReal.ofReal R).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
    _ = R := ENNReal.toReal_ofReal hR
  have hosc := hlip.dist_le_mul x y
  change |pointedNashEntropy S.family.metric K (t - ρ ^ 2) t x -
      pointedNashEntropy S.family.metric K (t - ρ ^ 2) t y| ≤
    (Real.sqrt (2 * (n : ℝ) / 3) / ρ) * (riemannianEDistOf g x y).toReal at hosc
  have hoscR := hosc.trans (mul_le_mul_of_nonneg_left hyR
    (div_nonneg (Real.sqrt_nonneg _) hρ.le))
  have hcoefficient :
      (Real.sqrt (2 * (n : ℝ) / 3) / ρ) * R =
        2 * Real.sqrt (2 * (n : ℝ) / 3) * R / Real.sqrt τ := by
    dsimp only [ρ]
    field_simp [hsqrt.ne']
  rw [hcoefficient] at hoscR
  have hNy : -Y - 2 * Real.sqrt (2 * (n : ℝ) / 3) * R / Real.sqrt τ ≤
      pointedNashEntropy S.family.metric K (t - q ^ 2) t y := by
    have hcompare := hmono y
      (show q ^ 2 ∈ Ioc 0 (t - a) from
        ⟨sq_pos_of_pos hq, by linarith only [hpast, hqτ]⟩) hρscale hqρsq
    have hupper := (abs_le.mp hoscR).2
    linarith only [hNx, hupper, hcompare]
  have houter : riemannianBallOf g y q ⊆ riemannianBallOf g x (R + q₀) := by
    intro z hz
    have hyfin : riemannianEDistOf g x y ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hy
    have hsum := ENNReal.add_lt_add_of_le_of_lt hyfin hy hz
    rw [← ENNReal.ofReal_add hR hq.le] at hsum
    exact ((riemannianEDistOf_triangle g x y z).trans_lt hsum).trans_le
      (ENNReal.ofReal_le_ofReal (add_le_add le_rfl hqq₀))
  have hqcap : (n : ℝ) ^ 2 * C * q ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ hq.le hq₀.le).mpr hqq₀) (mul_nonneg (sq_nonneg _) hC)).trans hcap
  have hscalar (z : M) (hz : z ∈ riemannianBallOf g y q) :
      metricScalarAt g z ≤ q⁻¹ ^ 2 := by
    have hbound : (n : ℝ) ^ 2 * C ≤ q⁻¹ ^ 2 := by
      have h := (le_div_iff₀ (sq_pos_of_pos hq)).mpr hqcap
      simpa only [one_div, inv_pow] using h
    exact ((le_abs_self _).trans ((abs_scalar_le_curvDerivNorm g z).trans
      (mul_le_mul_of_nonneg_left (hRm z (houter hz)) (sq_nonneg _)))).trans hbound
  have hvol := volume_ball_ge_entropy_of_scalar_le S hS hK hg hflow hcarrier hq
    (by linarith only [hpast, hqτ]) htb hn y hscalar
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hNy)
      (noncollapseVolumeConstant_pos n).le) (pow_pos hq n).le).trans hvol

end RicciFlow.Bamler.Volume
