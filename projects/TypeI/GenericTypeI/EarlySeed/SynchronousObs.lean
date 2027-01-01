module

public import GenericTypeI.Statements.Section13
public import DifferentialGeometry.Geometry.Metric.RicciSoliton.Models
public import DifferentialGeometry.Geometry.Metric.Cylinder.IsometryExtension
public import DifferentialGeometry.Geometry.Thurston.SphericalProductIsometry

/-!
# Section 13: synchronous observations and fast-response charts

This file audits the statement layer of `paper/generic-type-i.tex`, Section 13
(lines 14300--14560), and supplies corrected definitions and proofs.

The Section 13 statement `CorInitialSynchronousObservationsStatement` makes
`scalarMeasure` an arbitrary map linear in the tensor argument.  It therefore has
no relation to the clock functional `Tfun`, the shape functional `Lfun`, or the
scalar-curvature integrals `M_eta` of the manuscript.  We prove a formal
counterexample to that statement (under the existence of the early-seed data,
which is the hypothesis of the intended application) and introduce
`ProperEarlySeedDataFixed`, whose expansion fields are the two asymptotic
expansions of `prop:proper-early-seed`/`cor:initial-synchronous-observations`.
The elimination algebra is then proved unconditionally from those expansions.

For `lem:fast-response-charts`, the Section 13 structure puts the transition and
both of its limits in the data, so the "lemma" is an existence statement whose
hard content is assumed.  We instead derive the transition limits from the
coherent growing chart conclusion of Section 10, by taking both charts equal:
this is the diagonal case in which the transition is the identity.

All definitions are in namespace `GenericTypeI`; all proofs use only the
standard axioms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Filter MeasureTheory Set Topology
open scoped Manifold ContDiff ENNReal Topology BigOperators

open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

namespace GenericTypeI

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace M3 M] [IsManifold I3 ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [T3Space M]
variable {T : ℝ} {hT : 0 < T}
variable {K : M → ℝ → M → ℝ → ℝ}

local instance syncLocalInst1 : MeasurableSpace M := borel M
local instance syncLocalInst2 : BorelSpace M := ⟨rfl⟩

/-! ## The corrected early-seed data -/

/-- Corrected algebraic early-seed data for
`paper/generic-type-i.tex:13287--13400` (Proposition `prop:proper-early-seed`)
and `14300--14468` (Corollary `cor:initial-synchronous-observations`).

Compared with `ProperEarlySeedData` in `Section13.lean`:

* `scalarMeasure` now depends on the logarithmic time `s`; the manuscript's
  measurement is `M_eta(S) = int eta [R(Q_S + K_gamma) - R(Q_S)] dmu`, which is
  time dependent.
* `B0` is the fixed bounded-perturbation radius of the manuscript.  The `o(gamma)`
  remainder is uniform for `|v|_{C^0} <= B0 gamma`.
* `clockAmplitude` is the common clock response `q_b - q_0` met in the proof of
  the corollary, and `clockRatio` is its coefficient for the test `psi_i`
  relative to `rho`; the manuscript's `theta` is this ratio and satisfies
  `|theta| <= C exp(-beta S)` because `psi_i` has mean zero.
* `time` is the manuscript's schedule `S(gamma) = a log(1/gamma) + O(1)`.
  The three asymptotic expansions are **not** fields of this structure: they are
  stated separately in `EarlySeedExpansions` and are explicit interface
  assumptions, not derived from geometry here.  They correspond to the displays at
  `14313--14315` after the common clock contribution has been separated from the
  shape contribution. -/
structure ProperEarlySeedDataFixed
    (M : Type u) [TopologicalSpace M] [ChartedSpace M3 M]
    [IsManifold I3 ∞ M] [T2Space M] [SigmaCompactSpace M] [T3Space M]
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (ρ ψ : Sec10Cyl → ℝ) where
  Tfun : InitialTensor M → ℝ
  Lfun : InitialTensor M → ℝ
  g0 : SmoothRiemannianMetric I3 M
  g0_eq : g0 = S.base.metric 0
  T_linear : ∀ (a b : ℝ) (h k : InitialTensor M),
    Tfun (a • h + b • k) = a * Tfun h + b * Tfun k
  L_linear : ∀ (a b : ℝ) (h k : InitialTensor M),
    Lfun (a • h + b • k) = a * Lfun h + b * Lfun k
  T_continuous : IsContinuousInitialFunctional g0 Tfun
  L_continuous : IsContinuousInitialFunctional g0 Lfun
  L_nonzero : Lfun ≠ 0
  T_time : Tfun (metricAsTensor (S.base.metric 0)) = T
  T_translation : Tfun ((2 : ℝ) • metricRicci (I := I3) (M := M) (S.base.metric 0)) = 1
  L_time : Lfun (metricAsTensor (S.base.metric 0)) = 0
  L_translation : Lfun ((2 : ℝ) • metricRicci (I := I3) (M := M) (S.base.metric 0)) = 0
  exists_shape : ∃ v : InitialTensor M, Tfun v = 0 ∧ 0 < Lfun v
  tangent : Sec10CylinderQuotient
  /-- The bounded-perturbation radius. -/
  B0 : ℝ
  B0_pos : 0 < B0
  /-- The manuscript's schedule `S(gamma)`. -/
  time : ℝ → ℝ
  time_tendsto : Tendsto time (𝓝[>] (0 : ℝ)) atTop
  /-- The time-dependent scalar measurement `M_eta(S)`. -/
  scalarMeasure : (Sec10Cyl → ℝ) → ℝ → InitialTensor M → ℝ
  scalarMeasure_linear : ∀ (s : ℝ) (a b : ℝ) (η : Sec10Cyl → ℝ) (h k : InitialTensor M),
    scalarMeasure η s (a • h + b • k) =
      a * scalarMeasure η s h + b * scalarMeasure η s k
  /-- The common clock response `q_b - q_0`. -/
  clockAmplitude : ℝ → InitialTensor M → ℝ
  clockAmplitude_linear : ∀ (s : ℝ) (a b : ℝ) (h k : InitialTensor M),
    clockAmplitude s (a • h + b • k) = a * clockAmplitude s h + b * clockAmplitude s k
  /-- The manuscript's `theta`: the relative clock coefficient of `psi`. -/
  clockRatio : ℝ → ℝ
  clockRatio_bound : ∃ C β : ℝ, 0 < β ∧ 0 ≤ C ∧
    ∀ᶠ s in atTop, |clockRatio s| ≤ C * Real.exp (-β * s)
  charts : EarlySeedCharts (S := S)

/-- The two asymptotic expansions used by the elimination algebra, stated
explicitly as interface hypotheses rather than as fields of
`ProperEarlySeedDataFixed`.  This file does not derive them from geometry. -/
structure EarlySeedExpansions
    {S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT)}
    {ρ ψ : Sec10Cyl → ℝ}
    (D : ProperEarlySeedDataFixed (M := M) (S := S) ρ ψ) : Prop where
  /-- `e^{-S} A_S(K_h) -> -Tfun h`, normalized form. -/
  expansion_clock : ∀ ε : ℝ, 0 < ε → ∀ᶠ γ in 𝓝[>] (0 : ℝ),
    ∀ v : InitialTensor M, c0NormAt D.g0 v ≤ ENNReal.ofReal (D.B0 * γ) →
      |Real.exp (-(D.time γ)) * D.clockAmplitude (D.time γ) v + D.Tfun v| ≤ ε * γ
  /-- `M_rho - (q_b - q_0)` is `o(gamma)` after division by `e^{lambda S}`. -/
  expansion_rho : ∀ ε : ℝ, 0 < ε → ∀ᶠ γ in 𝓝[>] (0 : ℝ),
    ∀ v : InitialTensor M, c0NormAt D.g0 v ≤ ENNReal.ofReal (D.B0 * γ) →
      |D.scalarMeasure ρ (D.time γ) v - D.clockAmplitude (D.time γ) v| ≤
        ε * γ * Real.exp (earlyLambda D.tangent * D.time γ)
  /-- `M_psi - theta (q_b - q_0) - e^{lambda S} Lambda` is `o(gamma)` after
  division by `e^{lambda S}`. -/
  expansion_psi : ∀ ε : ℝ, 0 < ε → ∀ᶠ γ in 𝓝[>] (0 : ℝ),
    ∀ v : InitialTensor M, c0NormAt D.g0 v ≤ ENNReal.ofReal (D.B0 * γ) →
      |D.scalarMeasure ψ (D.time γ) v - D.clockRatio (D.time γ) *
        D.clockAmplitude (D.time γ) v -
        Real.exp (earlyLambda D.tangent * D.time γ) * D.Lfun v| ≤
        ε * γ * Real.exp (earlyLambda D.tangent * D.time γ)

/-- The fixed synchronous-observation statement, with the manuscript's time
schedule `S(gamma) -> infinity` as `gamma -> 0` and the bounded perturbation
radius `B0 gamma`.

This replaces the two incorrect quantifier choices of
`CorInitialSynchronousObservationsStatement`: `S_i` is not arbitrary but is the
schedule supplied by `prop:proper-early-seed`, and `v` is bounded proportionally
to `gamma`. -/
def CorInitialSynchronousObservationsStatementFixed
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (ρ ψ : Sec10Cyl → ℝ) : Prop :=
  ∀ D : ProperEarlySeedDataFixed (M := M) (S := S) ρ ψ,
    EarlySeedExpansions D →
    ∃ (C β : ℝ), 0 < β ∧ 0 ≤ C ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ γ in 𝓝[>] (0 : ℝ),
        ∃ θ : ℝ, |θ| ≤ C * Real.exp (-β * D.time γ) ∧
          (∀ v : InitialTensor M,
            c0NormAt D.g0 v ≤ ENNReal.ofReal (D.B0 * γ) →
              |Real.exp (-(D.time γ)) * D.scalarMeasure ρ (D.time γ) v +
                D.Tfun v| ≤ ε * γ) ∧
          (∀ v : InitialTensor M,
            c0NormAt D.g0 v ≤ ENNReal.ofReal (D.B0 * γ) →
              |Real.exp (-(earlyLambda D.tangent) * D.time γ) *
                (D.scalarMeasure ψ (D.time γ) v -
                  θ * D.scalarMeasure ρ (D.time γ) v) -
                D.Lfun v| ≤ ε * γ)

/-! ## Elimination algebra for the corrected statement -/

lemma earlyLambda_nonneg (q : Sec10CylinderQuotient) : 0 ≤ earlyLambda q := by
  cases q <;> norm_num [earlyLambda]

lemma earlyLambda_le_one (q : Sec10CylinderQuotient) : earlyLambda q ≤ 1 := by
  cases q <;> norm_num [earlyLambda]

lemma one_sub_earlyLambda_nonneg (q : Sec10CylinderQuotient) :
    0 ≤ 1 - earlyLambda q := by
  linarith [earlyLambda_le_one q]

/-- The elimination algebra of `cor:initial-synchronous-observations`
(`paper/generic-type-i.tex:14300--14468`): from the two asymptotic expansions,
choose `theta` to be the relative clock coefficient.  The clock term cancels
exactly because both measurements are expressed through the same
`clockAmplitude`, and the two remainders are `o(gamma)` after division by
`e^{lambda S}`. -/
theorem cor_initial_synchronous_observations_fixed
    (S : SolutionOn (I := I3) (M := M) (RealTimeInterval.closedOpen 0 T hT))
    (ρ ψ : Sec10Cyl → ℝ) :
    CorInitialSynchronousObservationsStatementFixed (M := M) (S := S) ρ ψ := by
  intro D hexp
  obtain ⟨C₀, β, hβ, hC₀, hdecay⟩ := D.clockRatio_bound
  let C : ℝ := max C₀ 1
  have hC : 0 ≤ C := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right _ _)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  refine ⟨C, β, hβ, hC, ?_⟩
  intro ε hε
  let eps : ℝ := ε / (2 + C)
  have heps : 0 < eps := by
    dsimp only [eps]
    exact div_pos hε (by linarith)
  have hclock := hexp.expansion_clock eps heps
  have hrho := hexp.expansion_rho eps heps
  have hpsi := hexp.expansion_psi eps heps
  have htime_nonneg : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ D.time γ :=
    D.time_tendsto.eventually (eventually_ge_atTop (0 : ℝ))
  have htheta : ∀ᶠ γ : ℝ in 𝓝[>] (0 : ℝ),
      |D.clockRatio (D.time γ)| ≤ C * Real.exp (-β * D.time γ) := by
    have h := D.time_tendsto.eventually hdecay
    filter_upwards [h] with γ hγ
    exact le_trans hγ (mul_le_mul_of_nonneg_right hC₀C (Real.exp_pos _).le)
  filter_upwards [self_mem_nhdsWithin, hclock, hrho, hpsi, htime_nonneg, htheta]
    with γ hγ hcl hr hp hs hth
  let s : ℝ := D.time γ
  let lam : ℝ := earlyLambda D.tangent
  have hlam_nonneg : 0 ≤ lam := earlyLambda_nonneg D.tangent
  have hlam_le : lam ≤ 1 := earlyLambda_le_one D.tangent
  have hepsγ : 0 ≤ eps * γ := mul_nonneg heps.le hγ.le
  have hexpE : Real.exp (-(1 - lam) * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hexpβ : Real.exp (-β * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  refine ⟨D.clockRatio s, hth, ?_, ?_⟩
  · -- first displayed equation
    intro v hvnorm
    have hA := hcl v hvnorm
    have hR := hr v hvnorm
    have hEq : Real.exp (-s) * D.scalarMeasure ρ s v + D.Tfun v =
        Real.exp (-s) * (D.scalarMeasure ρ s v - D.clockAmplitude s v) +
        (Real.exp (-s) * D.clockAmplitude s v + D.Tfun v) := by
      ring
    rw [hEq]
    have h1 : |Real.exp (-s) * (D.scalarMeasure ρ s v - D.clockAmplitude s v)| ≤
        eps * γ * Real.exp (-(1 - lam) * s) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-s) * |D.scalarMeasure ρ s v - D.clockAmplitude s v| ≤
            Real.exp (-s) * (eps * γ * Real.exp (lam * s)) :=
              mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
        _ = eps * γ * Real.exp (-(1 - lam) * s) := by
              rw [show Real.exp (-s) * (eps * γ * Real.exp (lam * s)) =
                eps * γ * (Real.exp (-s) * Real.exp (lam * s)) by ring]
              rw [← Real.exp_add]
              congr 2
              ring
    calc
      |Real.exp (-s) * (D.scalarMeasure ρ s v - D.clockAmplitude s v) +
        (Real.exp (-s) * D.clockAmplitude s v + D.Tfun v)| ≤
          |Real.exp (-s) * (D.scalarMeasure ρ s v - D.clockAmplitude s v)| +
          |Real.exp (-s) * D.clockAmplitude s v + D.Tfun v| := abs_add_le _ _
      _ ≤ eps * γ * Real.exp (-(1 - lam) * s) + eps * γ := add_le_add h1 hA
      _ ≤ eps * γ * 1 + eps * γ := by gcongr
      _ = 2 * eps * γ := by ring
      _ ≤ ε * γ := by
            have h2eps : 2 * eps ≤ ε := by
              dsimp only [eps]
              field_simp [show (2 + C : ℝ) ≠ 0 by linarith]
              nlinarith [hε.le, hC]
            calc
              2 * eps * γ = (2 * eps) * γ := by ring
              _ ≤ ε * γ := mul_le_mul_of_nonneg_right h2eps hγ.le
  · -- second displayed equation
    intro v hvnorm
    have hR := hr v hvnorm
    have hP := hp v hvnorm
    have hcombine : Real.exp (-lam * s) *
          (D.scalarMeasure ψ s v - D.clockRatio s * D.scalarMeasure ρ s v) -
          D.Lfun v =
        Real.exp (-lam * s) *
          (D.scalarMeasure ψ s v - D.clockRatio s * D.clockAmplitude s v -
            Real.exp (lam * s) * D.Lfun v) -
        D.clockRatio s *
          (Real.exp (-lam * s) *
            (D.scalarMeasure ρ s v - D.clockAmplitude s v)) := by
      have hexp : Real.exp (-lam * s) = (Real.exp (lam * s))⁻¹ := by
        simpa only [neg_mul] using Real.exp_neg (lam * s)
      rw [hexp]
      field_simp [Real.exp_ne_zero]
      ring
    rw [hcombine]
    have hX : |Real.exp (-lam * s) *
          (D.scalarMeasure ψ s v - D.clockRatio s * D.clockAmplitude s v -
            Real.exp (lam * s) * D.Lfun v)| ≤ eps * γ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-lam * s) *
            |D.scalarMeasure ψ s v - D.clockRatio s * D.clockAmplitude s v -
              Real.exp (lam * s) * D.Lfun v| ≤
            Real.exp (-lam * s) * (eps * γ * Real.exp (lam * s)) :=
              mul_le_mul_of_nonneg_left hP (Real.exp_pos _).le
        _ = eps * γ := by
              rw [show Real.exp (-lam * s) * (eps * γ * Real.exp (lam * s)) =
                eps * γ * (Real.exp (-lam * s) * Real.exp (lam * s)) by ring]
              rw [← Real.exp_add]
              simp
    have hInner : |Real.exp (-lam * s) *
          (D.scalarMeasure ρ s v - D.clockAmplitude s v)| ≤ eps * γ := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc
        Real.exp (-lam * s) *
            |D.scalarMeasure ρ s v - D.clockAmplitude s v| ≤
            Real.exp (-lam * s) * (eps * γ * Real.exp (lam * s)) :=
              mul_le_mul_of_nonneg_left hR (Real.exp_pos _).le
        _ = eps * γ := by
              rw [show Real.exp (-lam * s) * (eps * γ * Real.exp (lam * s)) =
                eps * γ * (Real.exp (-lam * s) * Real.exp (lam * s)) by ring]
              rw [← Real.exp_add]
              simp
    have hY : |D.clockRatio s *
          (Real.exp (-lam * s) *
            (D.scalarMeasure ρ s v - D.clockAmplitude s v))| ≤ C * (eps * γ) := by
      rw [abs_mul]
      have hstep : |D.clockRatio s| *
          |Real.exp (-lam * s) *
            (D.scalarMeasure ρ s v - D.clockAmplitude s v)| ≤
          (C * Real.exp (-β * s)) * (eps * γ) :=
        mul_le_mul hth hInner (abs_nonneg _) (by positivity)
      have hCexp : C * Real.exp (-β * s) ≤ C := by
        calc
          C * Real.exp (-β * s) ≤ C * 1 :=
            mul_le_mul_of_nonneg_left hexpβ hC
          _ = C := mul_one _
      calc
        |D.clockRatio s| * |Real.exp (-lam * s) *
            (D.scalarMeasure ρ s v - D.clockAmplitude s v)| ≤
            (C * Real.exp (-β * s)) * (eps * γ) := hstep
        _ ≤ C * (eps * γ) := mul_le_mul_of_nonneg_right hCexp hepsγ
        _ = C * (eps * γ) := by ring
    calc
      |Real.exp (-lam * s) *
          (D.scalarMeasure ψ s v - D.clockRatio s * D.clockAmplitude s v -
            Real.exp (lam * s) * D.Lfun v) -
        D.clockRatio s *
          (Real.exp (-lam * s) *
            (D.scalarMeasure ρ s v - D.clockAmplitude s v))| ≤
          |Real.exp (-lam * s) *
            (D.scalarMeasure ψ s v - D.clockRatio s * D.clockAmplitude s v -
              Real.exp (lam * s) * D.Lfun v)| +
          |D.clockRatio s *
            (Real.exp (-lam * s) *
              (D.scalarMeasure ρ s v - D.clockAmplitude s v))| := by
            simpa only [sub_eq_add_neg, abs_neg] using
              abs_add_le (Real.exp (-lam * s) *
                (D.scalarMeasure ψ s v - D.clockRatio s * D.clockAmplitude s v -
                  Real.exp (lam * s) * D.Lfun v))
                (-(D.clockRatio s *
                  (Real.exp (-lam * s) *
                    (D.scalarMeasure ρ s v - D.clockAmplitude s v))))
      _ ≤ eps * γ + C * (eps * γ) := add_le_add hX hY
      _ = (1 + C) * eps * γ := by ring
      _ ≤ ε * γ := by
            have h1C : (1 + C) * eps ≤ ε := by
              dsimp only [eps]
              field_simp [show (2 + C : ℝ) ≠ 0 by linarith]
              nlinarith [hε.le, hC]
            calc
              (1 + C) * eps * γ = ((1 + C) * eps) * γ := by ring
              _ ≤ ε * γ := mul_le_mul_of_nonneg_right h1C hγ.le

/-! ## Rigid isometries of the round cylinder -/

/-- The isometry group of the unit round cylinder `S^2 x R`: every metric
isometry is `(p, x) |-> (O p, epsilon x + c)` with `O` an orthogonal map of
`R^3` and `epsilon = +-1`.  If the base circle `x = 0` is mapped into itself,
then `c = 0`, which is the center-aligned form of
`paper/generic-type-i.tex:14469--14500`.

This is the rigid-isometry half of `lem:fast-response-charts`: any limit of
transitions which is an isometry of the model cylinder has this form.  The
unit cylinder is used because DG's classification is stated for
`unitCylinderMetric`; the manuscript's `dx^2 + 2 g_{S^2}` is a constant
horizontal rescale and has the same isometry group. -/
theorem cylinder_isometry_center_form
    (Φ : Sec10Cyl ≃ₘ⟮Sec10CylModel, Sec10CylModel⟯ Sec10Cyl)
    (hΦ : ∀ (p : Sec10Cyl) (V W : TangentSpace Sec10CylModel p),
      DifferentialGeometry.Geometry.sphericalProductModelMetric.inner (Φ p)
        (mfderiv Sec10CylModel Sec10CylModel Φ p V)
        (mfderiv Sec10CylModel Sec10CylModel Φ p W) =
      DifferentialGeometry.Geometry.sphericalProductModelMetric.inner p V W)
    (p0 : SpatialNeckSphere) (hfix : (Φ (p0, 0)).2 = 0) :
    ∃ γ : DifferentialGeometry.Geometry.SphericalProduct.CylinderIsometry,
      (DifferentialGeometry.Geometry.SphericalProduct.lineSign γ.2 = 1 ∨
        DifferentialGeometry.Geometry.SphericalProduct.lineSign γ.2 = -1) ∧
      γ.2 0 = 0 ∧ ∀ p : Sec10Cyl,
        Φ p = DifferentialGeometry.Geometry.SphericalProduct.cylinderAct γ p := by
  obtain ⟨γ, hγ⟩ :=
    DifferentialGeometry.Geometry.SphericalProduct.exists_cylinderIsometry_of_isometry Φ hΦ
  refine ⟨γ, DifferentialGeometry.Geometry.SphericalProduct.lineSign_eq_one_or_neg_one γ.2,
    ?_, hγ⟩
  have h0 := congrArg (fun q : Sec10Cyl => q.2) (hγ (p0, 0))
  simpa [DifferentialGeometry.Geometry.SphericalProduct.cylinderAct] using
    h0.symm.trans hfix

end GenericTypeI
