/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.ChartCutoffTime
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalBall
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.ConstantMonotonicity
import DifferentialGeometry.Geometry.Metric.Distance.LocalBall

/-!
# The chart cutoff along a Ricci flow from a curvature bound alone (CP-G2c)

This file discharges the Shi-shaped hypothesis (H4) of the CP-G2b cutoff
`exists_flowCutoff_of_curvature_bound` (Lemma S of the W0 design for Lemma 9.19(b)) and states
**Theorem W0** with the curvature hypotheses (H2), (H3) only: along a smooth Ricci flow on a slab
`[t₁, t₂]`, `t₂ - t₁ ≤ A r²`, with `B_{g t₂}(p, 2r)` relatively compact and `|Rm| ≤ r⁻²` there,
one smooth time-independent cutoff `w` has `|∇w|_{g s} ≤ C/r` and `|Δ_{g s} w| ≤ C/r²` at every
time of the slab, with `C = C(n, A)`.

## Lemma S (the local Shi discharge)

Fix an interior time `s ∈ (t₁, t₂)` and a point `y`. DifferentialGeometry's local Shi estimate
`shi_curvDerivNorm_on_terminal_ball` is applied on the window `[t₁, s]`, **recentred at `y`**,
with the terminal ball `B̄_{g s}(y, R_s)` measured at the time `s` itself:
- the terminal ball lies in `B_{g t₂}(y, r)`: under `|Ric| ≤ n² |Rm| ≤ n² r⁻²` on `B_{g t₂}(y, r)`
  the ball capture `ball_subset_of_local_ricci_norm` gives
  `B_{g s}(y, e^{-n² A} r) ⊆ B_{g t₂}(y, r)`, and `R_s ≤ e^{-n² A} r / 2`;
- it is closed, so compact inside the compact closure of `B_{g t₂}(y, r)`;
- the radius `R_s = 16 ρ₀ L_s E_s r` is chosen so that Shi's scale-invariant radius argument
  `(R_s / (4 L_s)) √K / (4 E_s)` is the **fixed** number `ρ₀ = e^{-9 n² A / 4} / 32`
  (`K = r⁻²`, `L_s = e^{n² K (s - t₁)}`, `E_s = e^{n² K (s - t₁) / 4}`); the remaining time
  argument `K (s - t₁) / 4 ≤ A / 4` is uniformized by `shiLocalUniformBound_mono`.
The conclusion at the terminal time `s` and the centre `y` is
`|∇Rm|_{g s}(y) ≤ shiDischargeConst n A / (r² √(s - t₁))`: Shi's `K / √((s - t₁)/4)` is
`2 / (r² √(s - t₁))`.

For `y ∈ B_{g t₂}(p, r)` the ball `B_{g t₂}(y, r)` lies in `B_{g t₂}(p, 2r)`, so **(H2) and (H3)
on `B_{g t₂}(p, 2r)` suffice**: these are exactly the hypotheses CP-G2b already asks for. No
larger ball is needed, because Shi is applied at the centre of its terminal ball only, and (H4)
is asked on `B(p, r/2) ⊆ B(p, r)`.

## Main results

- `shiDischargeConst`: the constant `C₁(n, A)` of Lemma S.
- `curvDerivNorm_one_le_of_curvature_bound_centre`: Lemma S at the centre of a ball on which
  `|Rm| ≤ r⁻²`.
- `curvDerivNorm_one_le_of_curvature_bound`: **Lemma S**, (H2) and (H3) imply (H4) on
  `B_{g t₂}(p, r)`.
- `exists_flowCutoff_of_rm_bound`: **Theorem W0** (CP-G2c), with `C = C(n, A)`.
-/

noncomputable section

open Bundle Function Manifold Set
open scoped ContDiff ENNReal Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff

open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow

/-- The constant `C₁(n, A)` of Lemma S: `|∇Rm|_{g s} ≤ C₁ / (r² √(s - t₁))` at the interior times
of a slab `[t₁, t₂]`, `t₂ - t₁ ≤ A r²`, under `|Rm| ≤ r⁻²` on a relatively compact ball of
radius `r`. It is twice DifferentialGeometry's first-order local Shi constant at the time
argument `A / 4` and the radius argument `e^{-9 n² A / 4} / 32`. -/
def shiDischargeConst (d : ℕ) (A : ℝ) : ℝ :=
  2 * shiLocalUniformBound d 1 (A / 4) (Real.exp (-(9 / 4 * ((d : ℝ) ^ 2 * A))) / 32)

theorem shiDischargeConst_nonneg (d : ℕ) (A : ℝ) : 0 ≤ shiDischargeConst d A :=
  mul_nonneg zero_le_two (shiLocalUniformBound_nonneg _ _ _ _)

section LemmaS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **Lemma S at the centre of a ball.** Along a smooth Ricci flow on `[t₁, t₂]`,
`t₂ - t₁ ≤ A r²`, if `B_{g t₂}(y, r)` is relatively compact and `|Rm_{g σ}| ≤ r⁻²` on it for all
`σ ∈ [t₁, t₂]`, then at every interior time `s ∈ (t₁, t₂)`,
`|∇Rm_{g s}|(y) ≤ shiDischargeConst n A / (r² √(s - t₁))`. -/
theorem curvDerivNorm_one_le_of_curvature_bound_centre (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {A t₁ t₂ r : ℝ} (h12 : t₁ < t₂)
    (hJ : Icc t₁ t₂ ⊆ J) (hr : 0 < r) (hA12 : t₂ - t₁ ≤ A * r ^ 2) (y : M)
    (hcpt : IsCompact (closure {z | riemannianEDistOf (g t₂) y z < ENNReal.ofReal r}))
    (hRm : ∀ σ ∈ Icc t₁ t₂, ∀ z, riemannianEDistOf (g t₂) y z < ENNReal.ofReal r →
      CheegerGromovCompactness.curvDerivNorm 0 (g σ) z ≤ (r ^ 2)⁻¹)
    {s : ℝ} (hs : s ∈ Ioo t₁ t₂) :
    CheegerGromovCompactness.curvDerivNorm 1 (g s) y ≤
      shiDischargeConst (Module.finrank ℝ E) A / (r ^ 2 * Real.sqrt (s - t₁)) := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  obtain ⟨K, hK_def⟩ : ∃ K : ℝ, K = (r ^ 2)⁻¹ := ⟨_, rfl⟩
  have hr2 : 0 < r ^ 2 := by positivity
  have hK : 0 < K := hK_def ▸ inv_pos.2 hr2
  have hT : 0 < s - t₁ := sub_pos.2 hs.1
  have hKt : K * (t₂ - t₁) ≤ A := by
    rw [hK_def, inv_mul_le_iff₀ hr2]
    linarith [mul_comm A (r ^ 2)]
  have hKs : K * (s - t₁) ≤ A :=
    (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hK.le).trans hKt
  set D := RealTimeInterval.closed t₁ t₂ h12.le with hD_def
  set S := RicciFlow.Geometry.toSolutionOn g D with hS_def
  have hS : IsSolutionOn S := hg.isSolutionOn_closed h12 hJ
  -- ball capture: `B_{g s}(y, e^{-n² A} r) ⊆ B_{g t₂}(y, r)`
  have hcap : ∀ z, riemannianEDistOf (g s) y z < ENNReal.ofReal (Real.exp (-(n ^ 2 * A)) * r) →
      riemannianEDistOf (g t₂) y z < ENNReal.ofReal r := by
    have h := ball_subset_of_local_ricci_norm S hS (a := t₁) (b := t₂) (K := n ^ 2 * K) (t := s)
      (t₀ := t₂) (R := r) (by positivity) y (fun _ h => h) (fun _ h => h)
      (fun σ hσ z hz => by
        have h1 := sqrt_normSq0S_ricciAt_le_curvDerivNorm g D σ z
        rw [← hn] at h1
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg n))
        rw [hK_def]
        exact hRm σ hσ z hz)
      (Ioo_subset_Icc_self hs) (right_mem_Icc.2 h12.le)
    intro z hz
    refine h (hz.trans_le (ENNReal.ofReal_le_ofReal ?_))
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hr.le
    have htds : Real.timeDisplacementSup t₁ t₂ t₂ ≤ t₂ - t₁ := by
      rw [Real.timeDisplacementSup_eq_max h12.le, sub_self, abs_zero,
        abs_of_neg (by linarith : t₁ - t₂ < 0)]
      exact max_le (by linarith) (by linarith)
    have h1 : K * Real.timeDisplacementSup t₁ t₂ t₂ ≤ A :=
      (mul_le_mul_of_nonneg_left htds hK.le).trans hKt
    have h2 : n ^ 2 * (K * Real.timeDisplacementSup t₁ t₂ t₂) ≤ n ^ 2 * A :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg n)
    linarith [mul_assoc (n ^ 2) K (Real.timeDisplacementSup t₁ t₂ t₂)]
  -- the Shi radius, chosen so that Shi's radius argument is the fixed `ρ₀`
  obtain ⟨ρ₀, hρ₀_def⟩ : ∃ ρ₀ : ℝ, ρ₀ = Real.exp (-(9 / 4 * (n ^ 2 * A))) / 32 := ⟨_, rfl⟩
  have hρ₀ : 0 < ρ₀ := hρ₀_def ▸ by positivity
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = 16 * ρ₀ * Real.exp (n ^ 2 * K * (s - t₁)) *
      Real.exp (n ^ 2 * K * ((s - t₁) / 4)) * r := ⟨_, rfl⟩
  have hR : 0 < R := hR_def ▸ by positivity
  have hLE : Real.exp (n ^ 2 * K * (s - t₁)) * Real.exp (n ^ 2 * K * ((s - t₁) / 4)) ≤
      Real.exp (5 / 4 * (n ^ 2 * A)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have h1 : n ^ 2 * (K * (s - t₁)) ≤ n ^ 2 * A := mul_le_mul_of_nonneg_left hKs (sq_nonneg n)
    nlinarith [h1]
  have h2R : 2 * R ≤ Real.exp (-(n ^ 2 * A)) * r := by
    calc 2 * R = Real.exp (-(9 / 4 * (n ^ 2 * A))) *
          (Real.exp (n ^ 2 * K * (s - t₁)) * Real.exp (n ^ 2 * K * ((s - t₁) / 4))) * r := by
          rw [hR_def, hρ₀_def]
          ring
      _ ≤ Real.exp (-(9 / 4 * (n ^ 2 * A))) * Real.exp (5 / 4 * (n ^ 2 * A)) * r := by
          gcongr
      _ = Real.exp (-(n ^ 2 * A)) * r := by
          rw [← Real.exp_add]
          congr 2
          ring
  -- the terminal ball `B̄_{g s}(y, R)` lies in `B_{g t₂}(y, r)` and is compact
  have hsub : riemannianClosedBallOf (g s) y R ⊆
      {z | riemannianEDistOf (g t₂) y z < ENNReal.ofReal r} := by
    intro z hz
    have hz' : riemannianEDistOf (g s) y z ≤ ENNReal.ofReal R := hz
    exact hcap z (hz'.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)))
  have hcompact : IsCompact (riemannianClosedBallOf (S.base.metric s) y R) :=
    hcpt.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _)
      (fun z hz => subset_closure (hsub hz))
  have hcurv : ∀ σ ∈ Icc t₁ s, ∀ z ∈ riemannianClosedBallOf (S.base.metric s) y R,
      CheegerGromovCompactness.curvDerivNormSq 0 (S.base.metric σ) z ≤ K ^ 2 := by
    intro σ hσ z hz
    have h1 := hRm σ ⟨hσ.1, hσ.2.trans hs.2.le⟩ z (hsub hz)
    rw [← hK_def] at h1
    have h0 : 0 ≤ CheegerGromovCompactness.curvDerivNormSq 0 (S.base.metric σ) z :=
      Tensor0SBundle.normSq0S_nonneg _ _ _ _
    rw [← Real.sq_sqrt h0]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  -- Shi on the window `[t₁, s]`, at the terminal time `s` and the centre `y`
  have hshi := shi_curvDerivNorm_on_terminal_ball S hS (a := t₁) (b := s) (K := K) (R := R)
    hs.1 hK hR (Icc_subset_Icc_right hs.2.le) (Ioo_subset_Ioo_right hs.2.le) y hcompact hcurv
    1 s ⟨by linarith [hs.1], le_rfl⟩ y (by
      change riemannianEDistOf (g s) y y ≤ _
      rw [riemannianEDistOf_self]
      exact bot_le)
  rw [← hn] at hshi
  have hsqrtK : Real.sqrt K = r⁻¹ := by rw [hK_def, Real.sqrt_inv, Real.sqrt_sq hr.le]
  have hρ : R / (4 * Real.exp (n ^ 2 * K * (s - t₁))) * Real.sqrt K /
      (4 * Real.exp (n ^ 2 * K * ((s - t₁) / 4))) = ρ₀ := by
    rw [hR_def, hsqrtK]
    field_simp
    norm_num
  rw [hρ] at hshi
  have hmono : shiLocalUniformBound (Module.finrank ℝ E) 1 (K * ((s - t₁) / 4)) ρ₀ ≤
      shiLocalUniformBound (Module.finrank ℝ E) 1 (A / 4) ρ₀ :=
    shiLocalUniformBound_mono _ 1 hρ₀ (by positivity) (by linarith [hKs])
  have hsq : Real.sqrt ((s - t₁) / 4) = Real.sqrt (s - t₁) / 2 := by
    rw [show (s - t₁) / 4 = (s - t₁) * (1 / 2) ^ 2 by ring, Real.sqrt_mul hT.le,
      Real.sqrt_sq (by norm_num)]
    ring
  have hsT : 0 < Real.sqrt (s - t₁) := Real.sqrt_pos.2 hT
  calc CheegerGromovCompactness.curvDerivNorm 1 (g s) y
      ≤ shiLocalUniformBound (Module.finrank ℝ E) 1 (K * ((s - t₁) / 4)) ρ₀ * K /
          Real.sqrt ((s - t₁) / 4) ^ 1 := hshi
    _ ≤ shiLocalUniformBound (Module.finrank ℝ E) 1 (A / 4) ρ₀ * K /
          Real.sqrt ((s - t₁) / 4) ^ 1 := by
        gcongr
    _ = shiDischargeConst (Module.finrank ℝ E) A / (r ^ 2 * Real.sqrt (s - t₁)) := by
        rw [pow_one, hsq, hK_def, shiDischargeConst, ← hn, ← hρ₀_def]
        field_simp

/-- **Lemma S (the local Shi discharge of (H4)).** Along a smooth Ricci flow on `[t₁, t₂]`,
`t₂ - t₁ ≤ A r²`, with (H2) `B_{g t₂}(p, 2r)` relatively compact and (H3) `|Rm_{g σ}| ≤ r⁻²` on
it for all `σ ∈ [t₁, t₂]`: at every interior time `s ∈ (t₁, t₂)` and every `y ∈ B_{g t₂}(p, r)`,
`|∇Rm_{g s}|(y) ≤ C₁ / (r² √(s - t₁))` with `C₁ = shiDischargeConst n A`. -/
theorem curvDerivNorm_one_le_of_curvature_bound (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {A t₁ t₂ r : ℝ} (h12 : t₁ < t₂)
    (hJ : Icc t₁ t₂ ⊆ J) (hr : 0 < r) (hA12 : t₂ - t₁ ≤ A * r ^ 2) (p : M)
    (hcpt : IsCompact (closure {y | riemannianEDistOf (g t₂) p y < ENNReal.ofReal (2 * r)}))
    (hRm : ∀ σ ∈ Icc t₁ t₂, ∀ y, riemannianEDistOf (g t₂) p y < ENNReal.ofReal (2 * r) →
      CheegerGromovCompactness.curvDerivNorm 0 (g σ) y ≤ (r ^ 2)⁻¹)
    {s : ℝ} (hs : s ∈ Ioo t₁ t₂) {y : M} (hy : riemannianEDistOf (g t₂) p y < ENNReal.ofReal r) :
    CheegerGromovCompactness.curvDerivNorm 1 (g s) y ≤
      shiDischargeConst (Module.finrank ℝ E) A / (r ^ 2 * Real.sqrt (s - t₁)) := by
  have hball : ∀ z, riemannianEDistOf (g t₂) y z < ENNReal.ofReal r →
      riemannianEDistOf (g t₂) p z < ENNReal.ofReal (2 * r) := by
    intro z hz
    refine (riemannianEDistOf_triangle (g t₂) p y z).trans_lt ?_
    rw [two_mul, ENNReal.ofReal_add hr.le hr.le]
    exact ENNReal.add_lt_add hy hz
  exact curvDerivNorm_one_le_of_curvature_bound_centre g hg h12 hJ hr hA12 y
    (hcpt.of_isClosed_subset isClosed_closure (closure_mono hball))
    (fun σ hσ z hz => hRm σ hσ z (hball z hz)) hs

end LemmaS

section FlowTheorem

universe u

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **Theorem W0 along a Ricci flow (CP-G2c): the time-independent chart cutoff from a curvature
bound alone.** Fix `A`. There is `C = C(n, A) > 0` such that the following holds for every
smooth Ricci flow `g` (the repository's `IsRicciFlowOn`; not assumed complete, compact, connected
or noncollapsed) on a manifold modelled on `E`, every slab `[t₁, t₂]` of its times with
`t₂ - t₁ ≤ A r²`, and every `p`, `r > 0`, writing `B(ρ)` for the `g t₂`-ball `B_{g t₂}(p, ρ)`:
* (H2) the closure of `B(2r)` is compact;
* (H3) `|Rm_{g s}| ≤ r⁻²` on `B(2r)` for all `s ∈ [t₁, t₂]`.

Then there is ONE smooth function `w : M → [0, 1]`, built at the reference time `t₂`, with
`w = 1` on `B(r/4)` and `tsupport w ⊆ B(r/2)`, such that at EVERY time `s ∈ [t₁, t₂]`:
`|∇w|_{g s} ≤ C / r`, `|Δ_{g s} w| ≤ C / r²`, and `Δ_{g s} w = 0` on `B(r/4)`.

The Shi-shaped hypothesis (H4) of `exists_flowCutoff_of_curvature_bound` is discharged by
Lemma S (`curvDerivNorm_one_le_of_curvature_bound`), with `C₁ = shiDischargeConst n A`. No sign
condition on `A` is needed (R-AIR4 AD-5): for `A < 0` the slab condition contradicts `t₁ < t₂`. -/
theorem exists_flowCutoff_of_rm_bound (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
      {J : Set ℝ}, RicciFlow.Geometry.IsRicciFlowOn g J →
      ∀ {t₁ t₂ r : ℝ} (p : M), t₁ < t₂ → Icc t₁ t₂ ⊆ J → 0 < r → t₂ - t₁ ≤ A * r ^ 2 →
      IsCompact (closure {y | riemannianEDistOf (g t₂) p y < ENNReal.ofReal (2 * r)}) →
      (∀ s ∈ Icc t₁ t₂, ∀ y, riemannianEDistOf (g t₂) p y < ENNReal.ofReal (2 * r) →
        CheegerGromovCompactness.curvDerivNorm 0 (g s) y ≤ (r ^ 2)⁻¹) →
      ∃ w : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w ∧ (∀ y, w y ∈ Icc (0 : ℝ) 1) ∧
        (∀ y, riemannianEDistOf (g t₂) p y < ENNReal.ofReal (r / 4) → w y = 1) ∧
        tsupport w ⊆ {y | riemannianEDistOf (g t₂) p y < ENNReal.ofReal (r / 2)} ∧
        ∀ s ∈ Icc t₁ t₂, ∀ y,
          Real.sqrt ((g s).inner y (gradientFun (g s) w y) (gradientFun (g s) w y)) ≤ C / r ∧
          |laplacian (Geometry.Connection.LeviCivita (g s)) (g s) w y| ≤ C / r ^ 2 ∧
          (laplacian (Geometry.Connection.LeviCivita (g s)) (g s) w y ≠ 0 →
            ENNReal.ofReal (r / 4) ≤ riemannianEDistOf (g t₂) p y) := by
  obtain ⟨C, hC, hcut⟩ := exists_flowCutoff_of_curvature_bound.{u} E A
    (shiDischargeConst (Module.finrank ℝ E) A)
  refine ⟨C, hC, ?_⟩
  intro M _ _ _ _ _ g J hg t₁ t₂ r p h12 hJ hr hA12 hcpt hRm
  exact hcut M g hg p h12 hJ hr hA12 hcpt hRm fun s hs y hy =>
    curvDerivNorm_one_le_of_curvature_bound g hg h12 hJ hr hA12 p hcpt hRm hs
      (hy.trans_le (ENNReal.ofReal_le_ofReal (by linarith)))

end FlowTheorem

end RicciFlow.Geometry.ChartCutoff
