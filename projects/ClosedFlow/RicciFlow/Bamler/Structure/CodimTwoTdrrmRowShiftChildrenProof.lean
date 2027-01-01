/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowSplitLargeProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioCentreProof
import RicciFlow.Bamler.Structure.CodimTwoTdrrmRowRadiusRatioTransport

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** `CodimTwoTdrrmRowSplitLargeStatementGen`,
`StaticSplitTransfer`, the interim shift sibling (C1–C4, incl. the l.5826 source-gap leaf C4)
and the shift leaves are not on the Prop 16.1 route: the Claim `eq_tdrrm_q_bound` is proved by
the local radius floor (`codimTwoTdrrmQBound_of_local`, `CodimTwoTdrrmQBoundLocalProof.lean`).
Kept for reference; not deleted. -/

/-! # The shift transport child over a radius floor along the chart worldlines

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, the Claim `eq_tdrrm_q_bound`
(lines 5803–5834, `Lem_nu_Pstar_bound` and the completeness of the trajectories of `∂_t`);
Bamler II (Inventiones 2023), Lemma 9.19(a).

`codimTwoTdrrmRowShiftTransport_of_radiusFloor` proves
`CodimTwoTdrrmRowShiftTransportStatementGen` (`CodimTwoTdrrmRowSplitLargeProof.lean`) over one
new child, which the radial mass child (`CodimTwoTdrrmRowShiftRadialMassProof.lean`) also uses:

* `CodimTwoTdrrmRowShiftRadiusFloorStatementGen` (a uniform curvature-radius floor at the
  spatial chart points `x'ᵢ = ψᵢ(z)` at every time of `[Tᵢ - s, Tᵢ - a]`).

Proved here:

* `LimitRow.exists_wassersteinOne_drift_le`: under `r_Rm(x, t') > r` and `t' - t ≤ r²`,
  `d_{W₁}^{g_t}(ν_{x, t'; t}, δ_x) ≤ C r + 2 √H_n r` (Lemma 9.19(a) through
  `LimitRow.exists_edist_center_le`, plus `d_{W₁}(ν, δ_w) ≤ √(H_n (t' - t))` at a centre `w`);
* `LimitRow.wassersteinOne_segment_le`: iterating it in `k` steps of length `r²` with the
  `W₁`-monotonicity of conjugate kernels gives `d_{W₁}^{g_t}(ν_{x, t₁; t}, δ_x) ≤ k B` for
  `t₁ - t ≤ k r²`;
* the assembly: `d_{W₁}^{Tᵢ-s}(ν_{xᵢ,Tᵢ}, δ_{x'ᵢ}) ≤ d_{W₁}^{Tᵢ-a}(ν_{xᵢ,Tᵢ}, δ_{x'ᵢ}) + k B`,
  with the first term bounded by the proved `codimTwoTdrrmRatioTransport` at `s = a`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Variance
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    MeasurableSpace X.M := borel _
private local instance {n : ℕ} {Y : ℝ} (X : CodimTwoBadRowGen.{u} E n Y) :
    BorelSpace X.M := ⟨rfl⟩

/-! ## The child -/

variable (E) in
/-- **Child (a curvature-radius floor along the chart worldlines).** In the situation of
`CodimTwoTdrrmRowSplitLargeStatementGen` (slice convergence at `-a`), for every `z` and every
`s ≥ a` there is `r₀ > 0` such that on late rows `r_Rm(x'ᵢ, t) ≥ r₀` for every
`t ∈ [Tᵢ - s, Tᵢ - a]`, where `x'ᵢ = ψᵢ(z)` is the chart point at time `-a`.

Why true (the source, lines 5831–5834, and Bamler II, Theorem 9.31). The limit is static and
by `Lem_tdrrm` the trajectory `γ` of `∂_t` through `(z, -a)` is defined on `(-∞, t*)` with
`t* > -a`, inside `ℛ`; its segment over `[-s, -a]` is compact, so a space-time neighbourhood
of it lies in `ℛ` with a curvature bound. The maps `ψᵢ` of Theorem 9.31 satisfy
`ψᵢ^* ∂_t → ∂_t`, so the row worldline `t ↦ (x'ᵢ, Tᵢ + t)` stays, for `t ∈ [-s, -a]`, in the
`ψᵢ`-image of that neighbourhood (`x'ᵢ` converges to `(z, -a)` within the correspondence,
`hpt`), where the pulled back metrics converge smoothly; this gives the uniform floor. At
`s = a` it is `SliceConvergence.radius_lower` on `{z}`. -/
def CodimTwoTdrrmRowShiftRadiusFloorStatementGen (n : ℕ) : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = n →
  ∀ (Y : ℝ) (X : ℕ → CodimTwoBadRowGen.{u} E n Y),
    Tendsto (fun i => (X i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u}
        (fun o => (varyingFamily (I := fun k => Icc (X (φ k)).shiftStart 0)
          (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ))),
      IsBadRowSlabLimit X φ R C → ∀ a ∈ Ioo (1 : ℝ) 2,
      ∀ σ : ℕ → ℕ, StrictMono σ →
      ∀ L : SliceConvergence (fun i => (X i).toLimitRow) (fun i => φ (σ i)) (-a)
        (MetricFlow.SliceManifold.metric R.flow (-a) n),
      (∀ z, LimitRowPointsConvergeWithin (Z := fun i => (X i).toLimitRow) C σ (fun _ => -a)
        (fun i => L.chart i z) (sliceManifoldInclusion R.flow (-a) n z)) →
      ∀ z, ∀ s : ℝ, a ≤ s → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ᶠ i in atTop,
        ∀ t ∈ Icc ((X (φ (σ i))).T + -s) ((X (φ (σ i))).T + -a),
          ENNReal.ofReal r₀ ≤ curvatureRadius (X (φ (σ i))).S (L.chart i z) t

/-! ## Short-time drift and its iteration on a limit row -/

/-- **Short-time `W₁` drift of a conjugate kernel from its base point** (Bamler II,
Lemma 9.19(a), on a smooth limit row): under `r_Rm(x, t') > r` and `t' - t ≤ r²`,
`d_{W₁}^{g_t}(ν_{x, t'; t}, δ_x) ≤ C r + 2 √H_n r`. -/
theorem LimitRow.exists_wassersteinOne_drift_le [NeZero (Module.finrank ℝ E)] :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y : ℝ} (Z : LimitRow.{u} E Y) (x : Z.M) {t t' r : ℝ}, 0 < r →
      ∀ (h₁ : splittingStart Z.T Z.tolerance 1 ≤ t) (h₂ : t ≤ t') (h₃ : t' ≤ Z.T),
      splittingStart Z.T Z.tolerance 1 < t → t' < Z.T → t' - t ≤ r ^ 2 →
      ENNReal.ofReal r < curvatureRadius Z.S x t' →
      (riemannianWassersteinOne (Z.S.base.metric t)
        (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ h₃ x)
        (Measure.dirac x).toProbabilityMeasure).toReal ≤
        C * r + 2 * (Real.sqrt (Hn (Module.finrank ℝ E)) * r) := by
  obtain ⟨C, hC, hcen⟩ := LimitRow.exists_edist_center_le.{u} (E := E)
  refine ⟨C, hC, ?_⟩
  intro Y Z x t t' r hr h₁ h₂ h₃ hst ht'T hgap hrad
  obtain ⟨w, hw⟩ := Z.exists_isHnCenter_of_start_lt x hst h₂ h₃
  have hd := hcen Z x hr hst h₂ ht'T hgap hrad w hw
  have hH := Hn_pos (Module.finrank ℝ E)
  have hsq : Real.sqrt (t' - t) ≤ r := by
    calc Real.sqrt (t' - t) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hgap
      _ = r := Real.sqrt_sq hr.le
  have hsplit : Real.sqrt (Hn (Module.finrank ℝ E) * (t' - t)) =
      Real.sqrt (Hn (Module.finrank ℝ E)) * Real.sqrt (t' - t) := Real.sqrt_mul hH.le _
  have hdr : (riemannianEDistOf (Z.S.base.metric t) x w).toReal ≤
      C * Real.sqrt (t' - t) + Real.sqrt (Hn (Module.finrank ℝ E) * (t' - t)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hd
  have hc : (riemannianWassersteinOne (Z.S.base.metric t) (Measure.dirac w).toProbabilityMeasure
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ h₃ x)).toReal ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (t' - t)) :=
    hw.wassersteinOne_dirac_le Z.heatKernel h₁ h₃
  have htri := riemannianWassersteinOne_toReal_triangle (Z.S.base.metric t)
    (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ h₃ x)
    (Measure.dirac w).toProbabilityMeasure (Measure.dirac x).toProbabilityMeasure
  rw [riemannianWassersteinOne_comm (Z.S.base.metric t)
      (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ h₃ x)
      (Measure.dirac w).toProbabilityMeasure,
    riemannianWassersteinOne_comm (Z.S.base.metric t) (Measure.dirac w).toProbabilityMeasure
      (Measure.dirac x).toProbabilityMeasure, riemannianWassersteinOne_dirac_dirac] at htri
  have hcen' : Real.sqrt (Hn (Module.finrank ℝ E) * (t' - t)) ≤
      Real.sqrt (Hn (Module.finrank ℝ E)) * r := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
  have hCr : C * Real.sqrt (t' - t) ≤ C * r := mul_le_mul_of_nonneg_left hsq hC.le
  linarith

/-- **Iterated drift along a worldline segment.** If every step of length `≤ r²` inside
`[t₀, t₁]` drifts by at most `B`, then `d_{W₁}^{g_t}(ν_{x, t₁; t}, δ_x) ≤ k B` for
`t ∈ [t₀, t₁]` with `t₁ - t ≤ k r²` (the `W₁`-monotonicity of conjugate kernels and the
triangle inequality). -/
theorem LimitRow.wassersteinOne_segment_le {Y : ℝ} (Z : LimitRow.{u} E Y) (x : Z.M)
    {t₀ t₁ r B : ℝ} (hB : 0 ≤ B) (h1T : t₁ ≤ Z.T)
    (hstep : ∀ t t' : ℝ, ∀ (h₁ : splittingStart Z.T Z.tolerance 1 ≤ t) (h₂ : t ≤ t')
      (h₃ : t' ≤ Z.T), t₀ ≤ t → t' ≤ t₁ → t' - t ≤ r ^ 2 →
      (riemannianWassersteinOne (Z.S.base.metric t)
        (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ h₃ x)
        (Measure.dirac x).toProbabilityMeasure).toReal ≤ B) :
    ∀ k : ℕ, ∀ t : ℝ, ∀ (h₁ : splittingStart Z.T Z.tolerance 1 ≤ t) (h₂ : t ≤ t₁),
      t₀ ≤ t → t₁ - t ≤ k * r ^ 2 →
      (riemannianWassersteinOne (Z.S.base.metric t)
        (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ h1T x)
        (Measure.dirac x).toProbabilityMeasure).toReal ≤ k * B := by
  intro k
  induction k with
  | zero =>
    intro t h₁ h₂ _ hk
    rw [Nat.cast_zero, zero_mul] at hk
    have hEq : t = t₁ := le_antisymm h₂ (by linarith)
    subst hEq
    have hself : conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ h1T x =
        (Measure.dirac x).toProbabilityMeasure :=
      conjugateKernelProbability_self _ _ _ _ _ _
    rw [hself, riemannianWassersteinOne_dirac_dirac, riemannianEDistOf_self]
    simp
  | succ k ih =>
    intro t h₁ h₂ ht₀ hk
    push_cast at hk ⊢
    have hkB : 0 ≤ (k : ℝ) * B := mul_nonneg (Nat.cast_nonneg k) hB
    by_cases hshort : t₁ - t ≤ r ^ 2
    · have := hstep t t₁ h₁ h₂ h1T ht₀ le_rfl hshort
      linarith
    · replace hshort : r ^ 2 < t₁ - t := not_le.mp hshort
      have htt' : t ≤ t + r ^ 2 := by linarith [sq_nonneg r]
      have ht'1 : t + r ^ 2 ≤ t₁ := by linarith
      have ht'T : t + r ^ 2 ≤ Z.T := ht'1.trans h1T
      have h₁' : splittingStart Z.T Z.tolerance 1 ≤ t + r ^ 2 := h₁.trans htt'
      have hk' : t₁ - (t + r ^ 2) ≤ k * r ^ 2 := by linarith
      have hIH := ih (t + r ^ 2) h₁' ht'1 (ht₀.trans htt') hk'
      have hself : conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁' le_rfl
          ht'T x = (Measure.dirac x).toProbabilityMeasure :=
        conjugateKernelProbability_self _ _ _ _ _ _
      have hmono : (riemannianWassersteinOne (Z.S.base.metric t)
          (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ h1T x)
          (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ htt' ht'T x)).toReal ≤
          (riemannianWassersteinOne (Z.S.base.metric (t + r ^ 2))
          (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁' ht'1 h1T x)
          (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁' le_rfl ht'T
            x)).toReal :=
        Z.heatKernel.conjugateKernelDistance_mono Z.locallySmooth h₁ htt' ht'1 h1T le_rfl ht'T
          (fun q hq => Z.slab_superRicci' q ⟨h₁.trans_lt hq.1, hq.2.trans_le ht'T⟩) x x
      rw [hself] at hmono
      have hstp := hstep t (t + r ^ 2) h₁ htt' ht'T ht₀ ht'1 (by linarith)
      have htri := riemannianWassersteinOne_toReal_triangle (Z.S.base.metric t)
        (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ h₂ h1T x)
        (conjugateKernelProbability Z.S.base.metric Z.K Z.heatKernel h₁ htt' ht'T x)
        (Measure.dirac x).toProbabilityMeasure
      linarith

/-! ## The assembly -/

/-- **The shift transport child over the radius floor along the chart worldlines.** -/
theorem codimTwoTdrrmRowShiftTransport_of_radiusFloor {n : ℕ}
    (hF : CodimTwoTdrrmRowShiftRadiusFloorStatementGen.{u} E n) :
    CodimTwoTdrrmRowShiftTransportStatementGen.{u} E n := by
  intro _ hdim Y X htol φ R C hRC a ha σ hσ L hpt z s has
  obtain ⟨A₀, hA₀⟩ := codimTwoTdrrmRatioTransport (E := E) hdim Y X htol φ R C hRC a
    (by linarith [ha.1]) σ hσ L hpt z
  obtain ⟨r₀, hr₀, hfl⟩ := hF hdim Y X htol φ R C hRC a ha σ hσ L hpt z s has
  obtain ⟨Cd, hCd, hdrift⟩ := LimitRow.exists_wassersteinOne_drift_le.{u} (E := E)
  have hr : 0 < r₀ / 2 := half_pos hr₀
  have hrlt : ENNReal.ofReal (r₀ / 2) < ENNReal.ofReal r₀ :=
    (ENNReal.ofReal_lt_ofReal_iff hr₀).2 (half_lt_self hr₀)
  set B : ℝ := Cd * (r₀ / 2) + 2 * (Real.sqrt (Hn (Module.finrank ℝ E)) * (r₀ / 2))
    with hBdef
  have hB : 0 ≤ B := by positivity
  obtain ⟨k, hk⟩ := exists_nat_ge ((s - a) / (r₀ / 2) ^ 2)
  have hk' : s - a ≤ k * (r₀ / 2) ^ 2 := by
    rwa [div_le_iff₀ (by positivity)] at hk
  refine ⟨A₀ + k * B, ?_⟩
  have hψ : Tendsto (fun i => φ (σ i)) atTop atTop := (hRC.1.comp hσ).tendsto_atTop
  filter_upwards [hA₀, hfl, CodimTwoBadRowGen.eventually_splittingStart_le_sub htol hψ (s + 1)]
    with i hAi hfi hstart h₁ h₂
  set W := X (φ (σ i)) with hW
  have hsa : W.T + -s ≤ W.T + -a := by linarith
  have ha2 : W.T + -a ≤ W.T := by linarith [ha.1]
  have ha2' : W.T + -a < W.T := by linarith [ha.1]
  have ha1 : splittingStart W.T W.tolerance 1 ≤ W.T + -a := h₁.trans hsa
  have hstart' : splittingStart W.T W.tolerance 1 < W.T + -s := by linarith
  -- the drift of the chart point from time `Tᵢ - a` back to `Tᵢ - s`
  have hseg : (riemannianWassersteinOne (W.S.base.metric (W.T + -s))
      (conjugateKernelProbability W.S.base.metric W.K W.toLimitRow.heatKernel h₁ hsa ha2
        (L.chart i z))
      (Measure.dirac (L.chart i z)).toProbabilityMeasure).toReal ≤ k * B :=
    LimitRow.wassersteinOne_segment_le W.toLimitRow (L.chart i z) (t₀ := W.T + -s)
      (r := r₀ / 2) hB ha2
      (fun t t' g₁ g₂ g₃ ht₀ ht₁ hgap => hdrift W.toLimitRow (L.chart i z) hr g₁ g₂ g₃
        (hstart'.trans_le ht₀) (ht₁.trans_lt ha2') hgap
        (hrlt.trans_le (hfi t' ⟨ht₀.trans g₂, ht₁⟩))) k (W.T + -s) h₁ hsa le_rfl
      (by linarith)
  -- `W₁`-monotonicity from `Tᵢ - a` to `Tᵢ - s`
  have hmono : (riemannianWassersteinOne (W.S.base.metric (W.T + -s))
      (conjugateKernelProbability W.S.base.metric W.K W.toLimitRow.heatKernel h₁ h₂ le_rfl W.p)
      (conjugateKernelProbability W.S.base.metric W.K W.toLimitRow.heatKernel h₁ hsa ha2
        (L.chart i z))).toReal ≤
      (riemannianWassersteinOne (W.S.base.metric (W.T + -a))
      (conjugateKernelProbability W.S.base.metric W.K W.toLimitRow.heatKernel ha1 ha2 le_rfl W.p)
      (conjugateKernelProbability W.S.base.metric W.K W.toLimitRow.heatKernel ha1 le_rfl ha2
        (L.chart i z))).toReal :=
    W.toLimitRow.heatKernel.conjugateKernelDistance_mono W.toLimitRow.locallySmooth h₁ hsa ha2
      le_rfl le_rfl ha2 (fun q hq => W.toLimitRow.slab_superRicci' q
        ⟨h₁.trans_lt hq.1, hq.2.trans_le ha2⟩) W.p (L.chart i z)
  have hself : conjugateKernelProbability W.S.base.metric W.K W.toLimitRow.heatKernel h₁ le_rfl
      h₂ (L.chart i z) = (Measure.dirac (L.chart i z)).toProbabilityMeasure :=
    conjugateKernelProbability_self _ _ _ _ _ _
  have hAi' := hAi ha1 ha2
  have htri := riemannianWassersteinOne_toReal_triangle (W.S.base.metric (W.T + -s))
    (conjugateKernelProbability W.S.base.metric W.K W.toLimitRow.heatKernel h₁ h₂ le_rfl W.p)
    (conjugateKernelProbability W.S.base.metric W.K W.toLimitRow.heatKernel h₁ hsa ha2
      (L.chart i z))
    (Measure.dirac (L.chart i z)).toProbabilityMeasure
  rw [hself]
  linarith

end RicciFlow.Bamler.Structure
