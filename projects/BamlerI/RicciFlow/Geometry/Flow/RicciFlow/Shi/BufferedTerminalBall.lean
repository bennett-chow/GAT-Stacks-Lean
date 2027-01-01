/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall

/-!
# Shi bounds with arbitrary terminal spatial and initial time margins

The curvature cap uses the actual fixed terminal ball throughout the original
closed slab. Any positive spatial margin and time margin give one explicit
bound for each curvature derivative, uniformly through the terminal face.
The coefficient depends only on dimension, derivative order and the displayed
scalar data; it is defined before the flow, manifold and center are supplied.

This is the local geometric producer needed to retain the progress of a
curvature collar enlargement. It asserts no entropy propagation or extraction.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow

/-- The terminal Shi coefficient with total time length `T`, positive time
margin `τ` and positive spatial margin `R`. It contains no geometric choices. -/
def shiBufferedTerminalBound (n m : ℕ) (C T τ R : ℝ) : ℝ :=
  let timeGap := τ / 2
  let L := Real.exp ((n : ℝ) ^ 2 * C * T)
  let r := R / (8 * L)
  shiLocalUniformBound n m (C * timeGap)
      (r * Real.sqrt C / (4 * Real.exp ((n : ℝ) ^ 2 * C * timeGap))) *
    C / Real.sqrt timeGap ^ m

/-- Nonnegativity of the numerical coefficient needs only a nonnegative
curvature cap; geometric applications supply positive margins separately. -/
theorem shiBufferedTerminalBound_nonneg (n m : ℕ) {C T τ R : ℝ} (hC : 0 ≤ C) :
    0 ≤ shiBufferedTerminalBound n m C T τ R := by
  exact div_nonneg (mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hC)
    (pow_nonneg (Real.sqrt_nonneg _) _)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Arbitrary positive spatial and time margins in the ORIGINAL terminal-ball
curvature cylinder give uniform bounds of every derivative order. Both faces
of `[α,b]` are included; `α=b` and `Rin=0` are allowed. No positive-dimension
assumption, curvature outside the original ball or higher derivative premise
is required. The actual terminal Shi theorem handles dimensions zero and one. -/
theorem shi_curvDerivNorm_on_buffered_terminal_ball
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {s α b C Rin Rout : ℝ} (hsα : s < α) (hαb : α ≤ b)
    (hC : 0 < C) (hRin : 0 ≤ Rin) (hR : Rin < Rout)
    (hcarrier : Icc s b ⊆ D.carrier) (hregular : Ioo s b ⊆ D.regular)
    (p : M)
    (hcurv : ∀ t ∈ Icc s b, ∀ x ∈ riemannianClosedBallOf (S.base.metric b) p Rout,
      curvDerivNormSq 0 (S.base.metric t) x ≤ C ^ 2) :
    ∀ m : ℕ, ∀ t ∈ Icc α b,
      ∀ x ∈ riemannianClosedBallOf (S.base.metric b) p Rin,
        curvDerivNorm m (S.base.metric t) x ≤
          shiBufferedTerminalBound (Module.finrank ℝ E) m C (b-s) (α-s) (Rout-Rin) := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let timeGap : ℝ := (α - s) / 2
  let L : ℝ := Real.exp ((Module.finrank ℝ E : ℝ) ^ 2 * C * (b - s))
  let r : ℝ := (Rout - Rin) / (8 * L)
  have htimeGap : 0 < timeGap := half_pos (sub_pos.mpr hsα)
  have hL : 0 < L := Real.exp_pos _
  have hr : 0 < r := div_pos (sub_pos.mpr hR) (by positivity)
  have hsb : s < b := hsα.trans_le hαb
  have hcompact : IsCompact (riemannianClosedBallOf (S.base.metric b) p Rout) :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  have hquad (t : ℝ) (ht : t ∈ Icc s b)
      (y : M) (hy : y ∈ riemannianClosedBallOf (S.base.metric b) p Rout)
      (v : TangentSpace I y) :
      (S.base.metric b).inner y v v ≤ L ^ 2 * (S.base.metric t).inner y v v := by
    have hRm (u : ℝ) (hu : u ∈ Icc s b) :
        Tensor0SBundle.normSq0S (S.base.metric u) y 4 (S.base.rm04 u y) ≤ C ^ 2 :=
      hcurv u hu y hy
    have hcmp := (metric_inner_exp_bounds_of_curvature_bound S hS hcarrier hregular y
      hRm ⟨hsb.le, le_rfl⟩ ht v).2
    rw [Real.sqrt_sq hC.le] at hcmp
    have hfactor : Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * C * |b-t|) ≤
        L ^ 2 := by
      dsimp only [L]
      rw [pow_two (Real.exp _), ← Real.exp_add, Real.exp_le_exp,
        abs_of_nonneg (sub_nonneg.mpr ht.2)]
      nlinarith only [mul_le_mul_of_nonneg_left ht.1
        (by positivity : 0 ≤ 2 * (Module.finrank ℝ E : ℝ) ^ 2 * C)]
    exact hcmp.trans (mul_le_mul_of_nonneg_right hfactor
      (metric_inner_self_nonneg (S.base.metric t) y v))
  intro m t ht x hx
  have ht' : t ∈ Icc s b := ⟨hsα.le.trans ht.1, ht.2⟩
  have hcontain : riemannianClosedBallOf (S.base.metric t) x r ⊆
      riemannianClosedBallOf (S.base.metric b) p Rout := by
    let F := PartialDiffeomorph.refl (I := I) M
    have hcap := PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower
      (S.base.metric b) (S.base.metric t) F (O := p) (x := x)
      (r := Rin + (Rout-Rin)/2) (R := Rout) (A := (Rout-Rin)/(4*L))
      hL.le hcompact (fun _ _ => mem_univ _) (by
        intro y hy v
        change (S.base.metric b).inner y v v ≤ L ^ 2 *
          (S.base.metric t).inner y (mfderiv I I id y v) (mfderiv I I id y v)
        rw [mfderiv_id]
        exact hquad t ht' y hy v)
      (hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)))
      (by
        have hcancel : L * ((Rout-Rin)/(4*L)) = (Rout-Rin)/4 := by field_simp
        rw [hcancel]
        linarith)
    intro y hy
    have hrsmall : r < (Rout-Rin)/(4*L) := by
      dsimp only [r]
      exact div_lt_div_of_pos_left (sub_pos.mpr hR) (by positivity) (by linarith)
    have hy' : y ∈ riemannianBallOf (S.base.metric t) x ((Rout-Rin)/(4*L)) :=
      hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hrsmall)
    obtain ⟨z, hz, hzy⟩ := hcap hy'
    have hzy' : z = y := hzy
    exact hzy' ▸ hz
  have hlocalCompact : IsCompact (riemannianClosedBallOf (S.base.metric t) x r) :=
    (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _).isCompact
  have hsub : Icc (t-timeGap) t ⊆ Icc s b := by
    intro u hu
    dsimp only [timeGap] at hu
    constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
  have hlocalRegular : Ico (t-timeGap) t ⊆ D.regular := by
    intro u hu
    apply hregular
    dsimp only [timeGap] at hu
    constructor <;> linarith [hu.1, hu.2, ht.1, ht.2]
  have hjets := shi_curvDerivNorm_terminal_of_terminal_ball S hS
    (show t-timeGap < t by linarith) hC hr (hsub.trans hcarrier) hlocalRegular x
    hlocalCompact (fun u hu y hy => hcurv u (hsub hu) y (hcontain hy)) m
  have hgap : t-(t-timeGap) = timeGap := by ring
  rw [hgap] at hjets
  exact hjets

end DifferentialGeometry.PDE.RicciFlow
