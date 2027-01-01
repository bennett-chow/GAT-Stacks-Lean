/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime

/-! # Child 9 of the past flat-limit core: capture of the past balls, split in two

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7143–7146, with Bamler II Theorem 9.31. Units and shifted times as in
`CentredPastFlatLimitAdapterChildren.lean`: row time `zᵢ + 1/2 + σ`; the ball time `zᵢ - 1/8` is
`σ = -5/8`; the enlarged past window `[zᵢ - 3/16, zᵢ - 1/32]` is `σ ∈ [-11/16, -17/32]`.

`centredLimitBallCapture_of_children` proves the frozen `CentredLimitBallCaptureStatement`
(child 9) from two children:

* `CentredLimitCylinderCurvatureSmallStatement` (open, analytic; Theorem 9.31): along the
  subsequence, `|Rm| → 0` uniformly on the cylinder `B_{g(zᵢ - 1/8)}(pᵢ, R) × [zᵢ - 13/64,
  zᵢ - 1/64]` of static worldlines (shifted times `[-45/64, -33/64]`, a compact subset of the
  open flat window `(-3/4, -1/2)`, with margin `1/64` around the enlarged window).
* `CylinderCurvatureRadiusFloorStatement` (generic Ricci flow geometry; **proved** here as
  `cylinderCurvatureRadiusFloor`): `|Rm| ≤ 1` on `B_{g(t - 1/8)}(p, R + 1)` over
  `[t - 13/64, t - 1/64]` gives a universal floor `r_Rm ≥ ρ₀` on `B_{g(t - 1/8)}(p, R)` over the
  enlarged window (distance distortion under `|Ric| ≤ n² |Rm|`).

The smallness clause of child 9 is the first child on the smaller window; the floor clause is the
second child applied to the first at `η = 1`.

No `CentredPastRadiusFloor`, `WindowCurvatureBound`, `Enlarged*`, `CurvatureDecay`, `hCharts`,
`Unif`, Nash-transfer or `ℛ = ℛ*` input is a binder of any statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The children -/

variable (E) in
/-- **Child 9a: `|Rm| → 0` on the past cylinder of static worldlines** (Bamler III lines
7143–7146; Bamler II Theorem 9.31). Same binders as `CentredLimitBallCaptureStatement`. For every
`R` and `η > 0`, eventually along `φ ∘ κ`, `|Rm| ≤ η` at `(x, s)` for every `x` in the
time-`(zᵢ - 1/8)` ball `B(pᵢ, R)` and every `s ∈ [zᵢ - 13/64, zᵢ - 1/64]`.

*Why true (route).* Put `a = -1` (shifted) and take glued maps `ψ_k` along the whole sequence
on `ℛ*` tied to `C` (`limitRowSpacetimeWholeSequence'`, as in Lane A's
`limitRowWorldlineTransport_of_children`). The chart points `c(q', σ)`, `σ ∈ (-3/4, -1/2)`, are
regular (interior chart times), hence in `ℛ*` (`limitRowRegularStar`). Let `K` be the
compact `g_c`-ball `B̄(q, R + 2)` (completeness binder) and `L = c(K × [-23/32, -1/2 - 1/64])`,
compact in `ℛ*`.
(i) *Centre.* `pᵢ` is eventually arbitrarily close to `ψ(c(q, -5/8))` at time `zᵢ - 1/8`
(`limitRowConvergeImageClose`, the converse of 9.31(c)).
(ii) *Capture.* By `slice_metric` (or `joint_metric`) at order `0`, `g_c ≤ 2 ψ^* g` on `K`
uniformly in `σ`, so the `g(T + σ)`-ball of radius `(R + 1)/√2` about `ψ(c(q, σ))` lies in
`ψ(c(K, σ))` (`ball_subset_image_of_metric_lower_on_opens`, as in
`LimitRow.windowRegularChart_ball_capture`).
(iii) *Static worldlines.* By `time_vector` and `joint_metric`, `ψ^* ∂_t → ∂_t`, so the static
worldline of `y = ψ(c(q', -5/8))` stays within `o(1)` in `g(T + σ)` of `ψ(c(q', σ))` for
`σ ∈ [-45/64, -33/64]` (Lane A's `LimitRowImageWorldlineCloseStatement` route, uniform in `q'`
on `K`); with (i), (ii) every `(y, T + σ)` of the cylinder is `ψ` of a point of `L`.
(iv) *Smallness.* `c` is flat on `L`, so by `joint_metric` at order `2` the row curvature at
`ψ(L)` tends to `0` uniformly (`exists_rmNormJet_close` / `eventually_rmNormJet_le` at the flat
two-jet, as in `LimitRowGlueMapsCore.exists_eventually_normSq_rm04_le_chart`).
Size: beyond 400; split at the same binders into (9a-1) the cylinder lies in `ψ(L)` (i–iii) and
(9a-2) `|Rm ∘ ψ| → 0` on compacta of the flat part of `ℛ*` (iv).

*Refute verdict (adversarial).* Not vacuous (static flat rows). Quantifiers: `η`, `R` before
`n`; along `φ ∘ κ` only. Junk values: the times `[zᵢ - 13/64, zᵢ - 1/64]` lie in
`h.regular = [zᵢ - δᵢ⁻¹, zᵢ + 100]` and in the limit-row slab `[zᵢ - δᵢ⁻¹, zᵢ + 1/2]`, so `rm04` is
that of the genuine flow; in shifted time they are `[-45/64, -33/64]`, a compact subset of the
open flat window `(-3/4, -1/2)`, so no closed-end survival is used. The ball is taken at the
time `zᵢ - 1/8` of the convergence binder; points are static worldlines of the closed rows. -/
def CentredLimitCylinderCurvatureSmallStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (c : R.flow.RegularChart) (q : c.Carrier)
      (hq : (-5 / 8 : ℝ) ∈ c.times), c.dim = 4 → Ioo (-3 / 4 : ℝ) (-1 / 2) ⊆ c.times →
    (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ s' ∈ Ioo (-3 / 4 : ℝ) (-1 / 2),
      c.metric s = c.metric s') →
    (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ (q' : c.Carrier) (r : ℝ),
      IsCompact (closure (riemannianBallOf (c.metric s) q' r))) →
    (∀ s ∈ Ioo (-3 / 4 : ℝ) (-1 / 2), ∀ q', metricRm04At (c.metric s) q' = 0) →
    CentredLimitPointsConverge C κ (fun _ => -5 / 8) (fun n => p (φ (κ n)))
      (c.toSpaceTime (q, ⟨-5 / 8, hq⟩)) →
    ∀ Rb η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x : (X (φ (κ n))).data.M,
      riemannianEDistOf ((X (φ (κ n))).data.S.base.metric ((z (φ (κ n))).time - 1 / 8))
        (p (φ (κ n))) x < ENNReal.ofReal Rb →
      ∀ s ∈ Icc ((z (φ (κ n))).time - 1 / 8 - 5 / 64) ((z (φ (κ n))).time - 1 / 8 + 7 / 64),
        Real.sqrt (normSq0S ((X (φ (κ n))).data.S.base.metric s) x 4
          ((X (φ (κ n))).data.S.base.rm04 s x)) ≤ η

variable (E) in
/-- **Child 9b: a universal curvature-radius floor from a curvature bound on a cylinder**
(generic Ricci flow geometry). There is `ρ₀ > 0` such that, for every closed source `X`, if the
times `[t - 13/64, t - 1/64]` are regular and `|Rm| ≤ 1` on `B_{g(t - 1/8)}(p, R + 1)` over
them, then `r_Rm ≥ ρ₀` on `B_{g(t - 1/8)}(p, R)` over the enlarged window
`[t - 3/16, t - 1/32]`. Proved below (`cylinderCurvatureRadiusFloor`). -/
def CylinderCurvatureRadiusFloorStatement : Prop :=
  ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ (X : ClosedUnitRicciSource.{u} E) (p : X.data.M) (t Rb : ℝ),
    Icc (t - 1 / 8 - 5 / 64) (t - 1 / 8 + 7 / 64) ⊆ X.domain.regular →
    (∀ x : X.data.M, riemannianEDistOf (X.data.S.base.metric (t - 1 / 8)) p x <
        ENNReal.ofReal (Rb + 1) →
      ∀ s ∈ Icc (t - 1 / 8 - 5 / 64) (t - 1 / 8 + 7 / 64),
        Real.sqrt (normSq0S (X.data.S.base.metric s) x 4 (X.data.S.base.rm04 s x)) ≤ 1) →
    PastBallRadiusFloor X p t Rb ρ₀

/-! ## Child 9b, proved -/

/-- **Child 9b.** With `K = n²` (`|Ric| ≤ n² |Rm|`) and `Q = e^{2K}`, `ρ₀ = min (1/8) Q^{-1/2}`:
the metrics at times within `1` of `t - 1/8` are `Q`-comparable on the cylinder, so the
`g(s)`-ball of radius `ρ₀` about `x` lies in the `g(t - 1/8)`-ball of radius `1`
(`riemannianEDistOf_ball_subset_of_local_quad_centered`), inside `B(p, R + 1)`; the times within
`ρ₀² ≤ 1/64` of the enlarged window stay in `[t - 13/64, t - 1/64]`; and `|Rm| ≤ 1 ≤ ρ₀⁻²`. -/
theorem cylinderCurvatureRadiusFloor : CylinderCurvatureRadiusFloorStatement.{u} E := by
  set K : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hK
  set Q : ℝ := Real.exp (2 * K) with hQ
  have hK0 : 0 ≤ K := by positivity
  have hQ0 : 0 < Q := Real.exp_pos _
  have hQ1 : 1 ≤ Q := Real.one_le_exp (by positivity)
  have hsQ : 1 ≤ Real.sqrt Q := Real.one_le_sqrt.mpr hQ1
  set ρ₀ : ℝ := min (1 / 8) (1 / Real.sqrt Q) with hρ₀
  have hρ₀pos : 0 < ρ₀ := lt_min (by norm_num) (by positivity)
  have hρ₀8 : ρ₀ ≤ 1 / 8 := min_le_left _ _
  have hρ₀Q : ρ₀ ≤ 1 / Real.sqrt Q := min_le_right _ _
  refine ⟨ρ₀, hρ₀pos, ?_⟩
  intro X p t Rb hreg hRm x hx s hs
  set S := X.data.S with hSdef
  have hS : IsSolutionOn S := X.data.isSolution
  set t₀ : ℝ := t - 1 / 8 with ht₀
  set a : ℝ := t₀ - 5 / 64 with ha
  set b : ℝ := t₀ + 7 / 64 with hb
  have hslab : Icc a b ⊆ X.domain.carrier := hreg.trans X.domain.regular_subset
  have hreg' : Ioo a b ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hRb : 0 < Rb := by
    by_contra hneg
    rw [ENNReal.ofReal_eq_zero.mpr (not_lt.mp hneg)] at hx
    exact ENNReal.not_lt_zero hx
  -- the region of the cylinder and its Ricci bound
  set Ω : Set X.data.M := {q | riemannianEDistOf (S.base.metric t₀) p q < ENNReal.ofReal (Rb + 1)}
    with hΩ
  have hRic : ∀ r ∈ Icc a b, ∀ q ∈ Ω,
      Real.sqrt (normSq0S (S.base.metric r) q 2 (S.ricciAt r q)) ≤ K := by
    intro r hr q hq
    have h3 : Real.sqrt (normSq0S (S.base.metric r) q 2 (S.ricciAt r q)) ≤
        (Module.finrank ℝ E : ℝ) ^ 2 *
          Real.sqrt (normSq0S (S.base.metric r) q 4 (S.base.rm04 r q)) :=
      RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm S.base.metric
        X.domain r q
    have h1 := hRm q hq r hr
    calc _ ≤ _ := h3
      _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = K := by rw [mul_one]
  -- the unit `g(t₀)`-ball about `x` lies in the cylinder region
  have hxΩ : ∀ q, riemannianEDistOf (S.base.metric t₀) x q < ENNReal.ofReal 1 → q ∈ Ω := by
    intro q hq
    change riemannianEDistOf (S.base.metric t₀) p q < ENNReal.ofReal (Rb + 1)
    calc riemannianEDistOf (S.base.metric t₀) p q ≤
          riemannianEDistOf (S.base.metric t₀) p x + riemannianEDistOf (S.base.metric t₀) x q :=
        riemannianEDistOf_triangle _ _ _ _
      _ < ENNReal.ofReal Rb + ENNReal.ofReal 1 := ENNReal.add_lt_add hx hq
      _ = ENNReal.ofReal (Rb + 1) := (ENNReal.ofReal_add hRb.le zero_le_one).symm
  have ht₀I : t₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hsI : s ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hst : |t₀ - s| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  -- `g(t₀) ≤ Q g(s)` on the unit ball, so the `g(s)`-ball of radius `ρ₀` is inside it
  have hlocal : ∀ q, riemannianEDistOf (S.base.metric t₀) x q < ENNReal.ofReal 1 →
      ∀ v : TangentSpace 𝓘(ℝ, E) q,
        (S.base.metric t₀).inner q v v ≤ Q * (S.base.metric s).inner q v v := by
    intro q hq v
    have hc := metric_inner_le_exp_of_local_ricci_norm S hS hslab hreg' hRic ht₀I hsI
      (hxΩ q hq) v
    have hnn : 0 ≤ (S.base.metric s).inner q v v := metric_inner_self_nonneg _ _ _
    have hexp : Real.exp (2 * K * |t₀ - s|) ≤ Q := by
      rw [hQ]
      exact Real.exp_le_exp.mpr (by nlinarith [abs_nonneg (t₀ - s)])
    exact hc.trans (mul_le_mul_of_nonneg_right hexp hnn)
  have hball := riemannianEDistOf_ball_subset_of_local_quad_centered (S.base.metric t₀)
    (S.base.metric s) x hQ0 hlocal
  -- the admissible radius
  have hadm : IsCurvatureRadius S x s ρ₀ := by
    refine ⟨hρ₀pos, fun s' hs' hss' y' hy' => ?_⟩
    have hy'' : riemannianEDistOf (S.base.metric s) x y' <
        ENNReal.ofReal (1 / Real.sqrt Q) :=
      hy'.trans_le (ENNReal.ofReal_le_ofReal hρ₀Q)
    have hyΩ : y' ∈ Ω := hxΩ y' (hball hy'')
    have hρsq : ρ₀ ^ 2 ≤ 1 / 64 := by nlinarith
    have hs'I : s' ∈ Icc a b := by
      rw [abs_le] at hss'
      constructor <;> linarith [hs.1, hs.2, hss'.1, hss'.2]
    have h1 := hRm y' hyΩ s' hs'I
    have h8 : 8 ≤ ρ₀⁻¹ := by
      rw [le_inv_comm₀ (by norm_num) hρ₀pos]
      linarith
    have h64 : (1 : ℝ) ≤ ρ₀⁻¹ ^ 2 := by nlinarith
    exact h1.trans h64
  unfold curvatureRadius DifferentialGeometry.Analysis.Parabolic.parabolicBoundRadius
  exact le_iSup₂ (f := fun r (_ : IsCurvatureRadius S x s r) => ENNReal.ofReal r) ρ₀ hadm

/-! ## The assembly -/

/-- **Child 9 over children 9a and 9b.** The smallness clause is child 9a on the smaller
window; the floor clause is child 9b at the radius `R` applied to child 9a at radius `R + 1`
and `η = 1`. -/
theorem centredLimitBallCapture_of_children
    (hcyl : CentredLimitCylinderCurvatureSmallStatement.{u} E)
    (hfl : CylinderCurvatureRadiusFloorStatement.{u} E) :
    CentredLimitBallCaptureStatement.{u} E := by
  intro _ hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c q hq hcd hct hconst hcpl
    hflat hconv
  refine ⟨fun Rb => ?_, fun Rb η hη => ?_⟩
  · obtain ⟨ρ₀, hρ₀, hρ⟩ := hfl
    refine ⟨ρ₀, hρ₀, ?_⟩
    filter_upwards [hcyl hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c q hq hcd hct
      hconst hcpl hflat hconv (Rb + 1) 1 one_pos] with n hn
    have hst := h.start_add (φ (κ n))
    refine hρ (X (φ (κ n))) (p (φ (κ n))) (z (φ (κ n))).time Rb
      ((Icc_subset_Icc ?_ ?_).trans (h.regular (φ (κ n)))) hn
    · linarith
    · linarith
  · filter_upwards [hcyl hdim A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c q hq hcd hct
      hconst hcpl hflat hconv Rb η hη] with n hn
    intro x hx s hs
    exact hn x hx s ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- **Child 9 over child 9a** (child 9b proved). -/
theorem centredLimitBallCapture_of_cylinder
    (hcyl : CentredLimitCylinderCurvatureSmallStatement.{u} E) :
    CentredLimitBallCaptureStatement.{u} E :=
  centredLimitBallCapture_of_children hcyl cylinderCurvatureRadiusFloor

end RicciFlow.Bamler.Structure
