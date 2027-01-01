/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionThree.HamiltonIvey.Consequences

/-!
# The negative curvature fraction in Hamilton–Ivey pinching

The logarithmic estimate gives a uniform bound for the ratio of the negative
part of the least eigenvalue to the scalar curvature as the latter tends to
infinity. The eigenvalue may change sign, stay bounded, or tend to minus infinity.
-/
noncomputable section

open Set Filter
open scoped Topology Manifold ContDiff

namespace RicciFlow

/-- A logarithmic pinching estimate makes the negative eigenvalue negligible compared
with large scalar curvature. The argument is uniform in the positive time factor. -/
theorem negativePart_div_tendsto_zero_of_log_pinching {ι : Type*} {l : Filter ι}
    (R ν age : ι → ℝ) {a : ℝ} (ha : 0 < a) (hage : ∀ i, a ≤ age i)
    (hpinch : ∀ i, ν i < 0 → (-ν i) * (Real.log (age i * (-ν i)) - 3) ≤ R i)
    (hR : Tendsto R l atTop) :
    Tendsto (fun i => max 0 (-ν i) / R i) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let B := Real.exp (3 + 1 / δ) / a
  have hB : 0 < B := div_pos (Real.exp_pos _) ha
  filter_upwards [hR.eventually_ge_atTop (max 1 (B / δ))] with i hi
  have hRi : 0 < R i := zero_lt_one.trans_le ((le_max_left ..).trans hi)
  have hBR : B ≤ R i * δ := (div_le_iff₀ hδ).mp ((le_max_right ..).trans hi)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (le_max_left ..) hRi.le)]
  apply lt_of_le_of_lt _ (show δ < ε by dsimp [δ]; linarith)
  apply (div_le_iff₀ hRi).mpr
  rw [max_le_iff]
  refine ⟨mul_nonneg hδ.le hRi.le, ?_⟩
  by_cases hsmall : -ν i ≤ B
  · linarith [hsmall.trans hBR]
  have hneg : ν i < 0 := by linarith [lt_of_not_ge hsmall]
  have hexp : Real.exp (3 + 1 / δ) ≤ age i * (-ν i) := by
    have hmul := (div_lt_iff₀ ha).mp (lt_of_not_ge hsmall)
    calc
      Real.exp (3 + 1 / δ) ≤ (-ν i) * a := hmul.le
      _ ≤ (-ν i) * age i := mul_le_mul_of_nonneg_left (hage i) (neg_nonneg.mpr hneg.le)
      _ = _ := mul_comm ..
  have hlog : 3 + 1 / δ ≤ Real.log (age i * (-ν i)) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  have hdiv : (-ν i) / δ ≤ R i := by
    calc
      (-ν i) / δ = (-ν i) * (1 / δ) := by ring
      _ ≤ (-ν i) * (Real.log (age i * (-ν i)) - 3) :=
        mul_le_mul_of_nonneg_left (by linarith only [hlog]) (neg_nonneg.mpr hneg.le)
      _ ≤ R i := hpinch i hneg
  linarith [(div_le_iff₀ hδ).mp hdiv]

end RicciFlow

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless] [CompactSpace M]

/-- The least eigenvalue in Hamilton's convention, twice the least sectional curvature. -/
def hamiltonLeastEigenvalue {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (t : ℝ) (x : M) : ℝ :=
  2 * leastCurvatureOperatorEigenvalueAt (I := I) (S.base.metric t) x
    ⟨S.base.rm04 t x, metricRm04At_mem_algebraicCurvatureTensorSubmodule
      (I := I) (S.base.metric t) x⟩

/-- The time-dependent Hamilton–Ivey estimate at a specified point and time.
The operator in this convention has trace equal to scalar curvature. -/
theorem hamiltonIvey_at
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t₀ t K : ℝ} (ht : t₀ ≤ t) (hK : 0 < K) (hdim : Module.finrank ℝ E = 3)
    (hslab : Icc t₀ t ⊆ D.carrier) (hreg : Ioo t₀ t ⊆ D.regular)
    (hinit : ∀ x, -K ≤ hamiltonLeastEigenvalue S t₀ x) (x : M)
    (hneg : hamiltonLeastEigenvalue S t x < 0) :
    let X := -hamiltonLeastEigenvalue S t x
    X * (Real.log ((K⁻¹ + t - t₀) * X) - 3) ≤ S.scalar t x := by
  exact hamilton_ivey_pinching_scaled (I := I) S hS (sub_nonneg.mpr ht) hK
    (by simpa only [add_sub_cancel] using hslab)
    (by simpa only [add_sub_cancel] using hreg) hdim hinit
    t ⟨ht, by simp⟩ x hneg

/-- On a closed three-dimensional flow with an initial lower curvature bound, along any
spacetime sequence where scalar curvature tends to infinity the negative part of the
least eigenvalue divided by scalar curvature tends to zero. -/
theorem hamiltonIvey_negative_fraction_tendsto_zero
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t₀ K : ℝ} (hK : 0 < K) (hdim : Module.finrank ℝ E = 3)
    (hinit : ∀ x, -K ≤ hamiltonLeastEigenvalue S t₀ x)
    {ι : Type*} {l : Filter ι} (t : ι → ℝ) (x : ι → M)
    (ht : ∀ i, t₀ ≤ t i) (hslab : ∀ i, Icc t₀ (t i) ⊆ D.carrier)
    (hreg : ∀ i, Ioo t₀ (t i) ⊆ D.regular)
    (hR : Tendsto (fun i => S.scalar (t i) (x i)) l atTop) :
    Tendsto (fun i => max 0 (-hamiltonLeastEigenvalue S (t i) (x i)) /
      S.scalar (t i) (x i)) l (𝓝 0) := by
  apply _root_.RicciFlow.negativePart_div_tendsto_zero_of_log_pinching
    _ _ (fun i => K⁻¹ + t i - t₀) (inv_pos.mpr hK) (fun i => by linarith [ht i]) _ hR
  intro i hneg
  exact hamiltonIvey_at S hS (ht i) hK hdim (hslab i) (hreg i) hinit (x i) hneg

end DifferentialGeometry.PDE.RicciFlow
