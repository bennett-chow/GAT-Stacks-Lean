/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.CurvatureCylinderContinuation
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Curvature bounds on every fixed backward cylinder

The actual entropy regularity theorem produces a first cylinder. Finite continuation toward earlier
times and then finite spatial enlargement yield a scalar bound
chosen before all source geometry and radii. The eventual index may depend on
the requested radius. The same canonical kernel and original reference remain
in the only entropy hypothesis. No complete limit, curvature vanishing, future
window or original-reference entropy conclusion is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact PointedFlowData.t2TangentBundle

/-- One scalar family, chosen before geometry and the spatial radius, bounds
curvature on every fixed original backward cylinder away from the original
entropy reference. Each radius has its own eventual index. The initial
curvature cylinder is produced from actual entropy regularity, not assumed. -/
theorem exists_canonical_curvature_cylinder_exhaustion :
    ∃ C : ℝ → ℝ → ℝ → ℝ,
      ∀ (ρ q t : ℝ), ρ < q → q < t → 0 < C ρ q t ∧
        ∀ (X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E)) {D : RealTimeInterval}
          (S : ∀ j, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj j).M) D)
          (_ : ∀ j, IsSolutionOn (S j))
          (hcompact : ∀ j, CompactSpace (X.obj j).M)
          (hconn : ∀ j, ConnectedSpace (X.obj j).M)
          (hinterval : OrdConnected D.carrier),
          interior D.carrier ⊆ D.regular →
          ∀ (hflow : ∀ j, RicciFlow.Geometry.Flow.IsRicciFlowOn
            (S j).base.metric D.carrier),
          let K : ∀ j, KernelFunction (X.obj j).M := fun j =>
            let : CompactSpace (X.obj j).M := hcompact j
            let : ConnectedSpace (X.obj j).M := hconn j
            intervalHeatKernel (S j).base.metric hinterval (hflow j).metric_local_extension
          ∀ (a b : ℝ), Icc a b ⊆ D.carrier → a ≤ ρ → t ≤ b →
            (∀ j, (S j).base.metric t = (X.obj j).metric) →
            Tendsto (fun j =>
              let : CompactSpace (X.obj j).M := hcompact j
              pointedNashEntropy (S j).family.metric (K j) ρ t (X.obj j).basepoint)
              atTop (𝓝 0) →
            ∀ R : ℝ, 0 ≤ R → ∀ᶠ j in atTop, ∀ v ∈ Icc q t,
              ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
                curvDerivNorm 0 ((S j).base.metric v) x ≤ C ρ q t ∧
                curvDerivNormSq 0 ((S j).base.metric v) x ≤ (C ρ q t) ^ 2 := by
  obtain ⟨ε₀, hε₀, hseed⟩ :=
    exists_entropy_regularity_scale.{u, uE, uE} (I := 𝓘(ℝ, E))
  obtain ⟨ε, hε, hε1, hcontinuation⟩ :=
    exists_canonical_curvature_cylinder_continuation.{u, uE} (E := E)
  refine ⟨fun ρ q t => curvatureContinuationBound ε ρ q t, ?_⟩
  intro ρ q t hρq hqt
  obtain ⟨hρq', hq'q, hgainq, hboundq, hstepq⟩ := hcontinuation ρ q t hρq hqt
  refine ⟨hboundq, ?_⟩
  intro X D S hS hcompact hconn hinterval hregular hflow K
    a b hcarrier haρ htb hterminal hN
  let : ∀ j, CompactSpace (X.obj j).M := hcompact
  let : ∀ j, ConnectedSpace (X.obj j).M := hconn
  let Xflow := X.withFlow S hS
  let : ∀ j, CompactSpace (Xflow.term j).M := hcompact
  let : ∀ j, ConnectedSpace (Xflow.term j).M := hconn
  have hρt : ρ < t := hρq.trans hqt
  have hK (j : ℕ) : IsEvolvingHeatKernelOn (S j).base.metric D.carrier (K j) :=
    isEvolvingHeatKernelOn_intervalHeatKernel (S j).base.metric hinterval
      (hflow j).metric_local_extension
  let e₀ := min ε₀ 1
  have he₀ : 0 < e₀ := lt_min hε₀ zero_lt_one
  have he₀1 : e₀ ≤ 1 := min_le_right _ _
  have he₀ε : e₀ ≤ ε₀ := min_le_left _ _
  let r₀ := e₀ * Real.sqrt (t - ρ) / 2
  let R₀ := r₀ / 2
  let s₀ := t - r₀ ^ 2 / 2
  let C₀ := r₀⁻¹ ^ 2
  have hsqrt : 0 < Real.sqrt (t - ρ) := Real.sqrt_pos.mpr (sub_pos.mpr hρt)
  have hr₀ : 0 < r₀ := half_pos (mul_pos he₀ hsqrt)
  have hR₀ : 0 < R₀ := half_pos hr₀
  have hC₀ : 0 < C₀ := sq_pos_of_pos (inv_pos.mpr hr₀)
  have hrsq : r₀ ^ 2 = e₀ ^ 2 * (t - ρ) / 4 := by
    dsimp only [r₀]
    rw [div_pow, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hρt.le)]
    norm_num
  have he₀sq : e₀ ^ 2 ≤ 1 := by nlinarith only [he₀, he₀1]
  have hrbound : r₀ ^ 2 ≤ (t - ρ) / 4 := by
    rw [hrsq]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right he₀sq (sub_nonneg.mpr hρt.le)).trans_eq (one_mul _))
      (by norm_num)
  have hs₀ : ρ < s₀ := by dsimp only [s₀]; linarith only [hrbound, hρt]
  have hs₀t : s₀ < t := by dsimp only [s₀]; nlinarith only [sq_pos_of_pos hr₀]
  have hstart : t - Real.sqrt (t - ρ) ^ 2 = ρ := by
    rw [Real.sq_sqrt (sub_nonneg.mpr hρt.le)]
    ring
  have hwindow : Icc (t - Real.sqrt (t - ρ) ^ 2) t ⊆ D.carrier := by
    rw [hstart]
    exact (Icc_subset_Icc haρ htb).trans hcarrier
  have hNlower : ∀ᶠ j in atTop,
      -ε₀ ≤ pointedNashEntropy (S j).family.metric (K j) ρ t (X.obj j).basepoint := by
    filter_upwards [hN.eventually (lt_mem_nhds (neg_neg_of_pos hε₀))] with j hj
    exact hj.le
  have hseedRadius : ∀ᶠ j in atTop,
      IsCurvatureRadius (S j) (X.obj j).basepoint t r₀ := by
    filter_upwards [hNlower] with j hj
    have hh := hseed D (Xflow.term j) hinterval hregular (hflow j) (K j) (hK j)
      t (Real.sqrt (t - ρ)) hsqrt hwindow (X.obj j).basepoint
      (by simpa only [Xflow, PointedRiemannianSeq.withFlow, hstart,
        SolutionOn.family_metric] using hj)
    apply isCurvatureRadius_of_lt (S j) hr₀
    have hprod : 0 < ε₀ * Real.sqrt (t - ρ) := mul_pos hε₀ hsqrt
    have hsmall : r₀ < ε₀ * Real.sqrt (t - ρ) :=
      (half_lt_self (mul_pos he₀ hsqrt)).trans_le
        (mul_le_mul_of_nonneg_right he₀ε hsqrt.le)
    exact ((ENNReal.ofReal_lt_ofReal_iff hprod).mpr hsmall).trans_le hh
  let Cyl := fun (s R B : ℝ) =>
    ∀ᶠ j in atTop, ∀ v ∈ Icc s t,
      ∀ x ∈ riemannianClosedBallOf (X.obj j).metric (X.obj j).basepoint R,
        curvDerivNormSq 0 ((S j).base.metric v) x ≤ B ^ 2
  have hfirst : Cyl s₀ R₀ C₀ := by
    filter_upwards [hseedRadius] with j hj
    intro v hv x hx
    have hvD : v ∈ D.carrier :=
      hcarrier ⟨haρ.trans (hs₀.le.trans hv.1), hv.2.trans htb⟩
    have htime : |v - t| ≤ r₀ ^ 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hv.2)]
      dsimp only [s₀] at hv
      linarith only [hv.1, sq_nonneg r₀]
    have hspace : riemannianEDistOf ((S j).base.metric t)
        (X.obj j).basepoint x < ENNReal.ofReal r₀ := by
      rw [hterminal]
      exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (half_lt_self hr₀))
    have hh := hj.2 v hvD htime x hspace
    exact (Real.sqrt_le_iff.mp hh).2
  have step (s R B : ℝ) (hρs : ρ < s) (hst : s < t) (hR : 0 < R)
      (hB : 0 < B) (hc : Cyl s R B) :
      Cyl (curvatureContinuationTime ε ρ s)
        (R + curvatureContinuationGain (Module.finrank ℝ E) ε ρ s t)
        (curvatureContinuationBound ε ρ s t) := by
    have hh := (hcontinuation ρ s t hρs hst).2.2.2.2
      X S hS hcompact hconn hinterval hregular hflow
      a b R B hcarrier haρ htb hR hB hterminal hc hN
    filter_upwards [hh] with j hj
    intro v hv x hx
    exact (hj v hv x hx).2
  let β := 1 - ε ^ 2 / 16
  have hεsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hεsq1 : ε ^ 2 ≤ 1 := by nlinarith only [hε, hε1]
  have hβ : 0 < β := by dsimp only [β]; linarith only [hεsq1]
  have hβ1 : β < 1 := by dsimp only [β]; linarith only [hεsq]
  let lower := fun k : ℕ => ρ + β ^ k * (s₀ - ρ)
  have hlower (k : ℕ) : ρ < lower k ∧ lower k < t := by
    have hp := pow_pos hβ k
    have hp1 : β ^ k ≤ 1 := pow_le_one₀ hβ.le hβ1.le
    have hm : 0 < β ^ k * (s₀ - ρ) := mul_pos hp (sub_pos.mpr hs₀)
    have hm1 : β ^ k * (s₀ - ρ) ≤ s₀ - ρ :=
      (mul_le_mul_of_nonneg_right hp1 (sub_nonneg.mpr hs₀.le)).trans_eq (one_mul _)
    dsimp only [lower]
    constructor <;> linarith only [hm, hm1, hs₀t]
  have hsucc (k : ℕ) :
      lower (k + 1) = curvatureContinuationTime ε ρ (lower k) := by
    dsimp only [lower, curvatureContinuationTime, β]
    rw [pow_succ]
    ring
  have htime (k : ℕ) : ∃ B : ℝ, 0 < B ∧ Cyl (lower k) R₀ B := by
    induction k with
    | zero =>
      refine ⟨C₀, hC₀, ?_⟩
      simpa only [lower, pow_zero, one_mul, add_sub_cancel] using hfirst
    | succ k ih =>
      obtain ⟨B, hB, hc⟩ := ih
      have hs := hlower k
      obtain ⟨_, _, hgain, hbound, _⟩ := hcontinuation ρ (lower k) t hs.1 hs.2
      refine ⟨curvatureContinuationBound ε ρ (lower k) t, hbound, ?_⟩
      have hh := step (lower k) R₀ B hs.1 hs.2 hR₀ hB hc
      rw [hsucc]
      filter_upwards [hh] with j hj
      intro v hv x hx
      exact hj v hv x (riemannianClosedBallOf_mono _ _
        (le_add_of_nonneg_right hgain.le) hx)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one
    (div_pos (sub_pos.mpr hρq) (sub_pos.mpr hs₀)) hβ1
  have hlowq : lower k < q := by
    have hh := (lt_div_iff₀ (sub_pos.mpr hs₀)).mp hk
    dsimp only [lower]
    linarith only [hh]
  obtain ⟨B₀, hB₀, hBc⟩ := htime k
  have hqseed : Cyl q R₀ B₀ := by
    filter_upwards [hBc] with j hj
    intro v hv x hx
    exact hj v ⟨hlowq.le.trans hv.1, hv.2⟩ x hx
  let gain := curvatureContinuationGain (Module.finrank ℝ E) ε ρ q t
  let radius := fun k : ℕ => R₀ + (k : ℝ) * gain
  have hradius (k : ℕ) : 0 < radius k :=
    add_pos_of_pos_of_nonneg hR₀ (mul_nonneg (Nat.cast_nonneg _) hgainq.le)
  have hspace (k : ℕ) : ∃ B : ℝ, 0 < B ∧ Cyl q (radius k) B := by
    induction k with
    | zero =>
      refine ⟨B₀, hB₀, ?_⟩
      simpa only [radius, Nat.cast_zero, zero_mul, add_zero] using hqseed
    | succ k ih =>
      obtain ⟨B, hB, hc⟩ := ih
      refine ⟨curvatureContinuationBound ε ρ q t, hboundq, ?_⟩
      have hh := step q (radius k) B hρq hqt (hradius k) hB hc
      have heq : radius (k + 1) = radius k + gain := by
        simp only [radius, Nat.cast_add, Nat.cast_one]
        ring
      rw [heq]
      filter_upwards [hh] with j hj
      intro v hv x hx
      exact hj v ⟨hq'q.le.trans hv.1, hv.2⟩ x hx
  intro R _hR
  obtain ⟨k, hk⟩ := exists_nat_gt (R / gain)
  have hRradius : R ≤ radius k := by
    have hh := (div_lt_iff₀ hgainq).mp hk
    dsimp only [radius]
    linarith only [hh, hR₀]
  obtain ⟨B, hB, hc⟩ := hspace k
  have hh := hstepq X S hS hcompact hconn hinterval hregular hflow
    a b (radius k) B hcarrier haρ htb (hradius k) hB hterminal hc hN
  filter_upwards [hh] with j hj
  intro v hv x hx
  exact hj v ⟨hq'q.le.trans hv.1, hv.2⟩ x
    (riemannianClosedBallOf_mono _ _
      (hRradius.trans (le_add_of_nonneg_right hgainq.le)) hx)

end RicciFlow.Bamler.Regularity
