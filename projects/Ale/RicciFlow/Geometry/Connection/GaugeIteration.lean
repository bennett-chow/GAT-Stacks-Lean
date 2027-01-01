/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.ParallelFrame
import RicciFlow.Geometry.Connection.GaugeMetricComparison

/-! # Constructing actual geometric gauge sequences

A local correction producer only needs to work within a fixed comparison
envelope around the original metric. The finite numerical gauge budget proves
that every actual iterate stays there. A guarded total recursion provides the
sequence before this induction; the proof then shows that its identity fallback
is never needed. No future geometric convergence or uniform metric comparison
is assumed.

`Good` records the current geometric estimates and `R` retains additional
properties of the actual step, such as its pre-projection residual or symmetry.
This is a construction engine conditional on the local correction producer.
-/

noncomputable section
open Bundle Finset
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [DecidableEq ι]

/-- A local geometric correction rule and a finite scalar budget construct an
actual infinite sequence of gauged parallelisms. The same gauges, connection,
metric, and frame are retained, together with every supplied step property. -/
theorem exists_gauge_sequence_of_local_step
    (P₀ : SmoothOrthonormalParallelism I M ι)
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ 1 / 2)
    {η : ℝ} (hbudget : ∀ n, ∑ i ∈ range n, δ i ≤ η)
    (Good : ℕ → SmoothOrthonormalParallelism I M ι → Prop)
    (R : (n : ℕ) → (P : SmoothOrthonormalParallelism I M ι) →
      (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x) →
      ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) → Prop)
    (hzero : Good 0 P₀)
    (hstep : ∀ n (P : SmoothOrthonormalParallelism I M ι),
      (∀ x v, P₀.metric.inner x v v ≤ Real.exp (4 * η) * P.metric.inner x v v ∧
        P.metric.inner x v v ≤ Real.exp (4 * η) * P₀.metric.inner x v v) →
      Good n P →
      ∃ φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
      ∃ hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))),
        (∀ x v, Real.sqrt (P.metric.inner x (φ x v - v) (φ x v - v)) ≤
          δ n * Real.sqrt (P.metric.inner x v v)) ∧
        Good (n + 1) (P.gauge φ hφ) ∧ R n P φ hφ) :
    ∃ P : ℕ → SmoothOrthonormalParallelism I M ι,
    ∃ φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
    ∃ hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))),
      P 0 = P₀ ∧ ∀ n,
        P (n + 1) = (P n).gauge (φ n) (hφ n) ∧
        (∀ x v, Real.sqrt ((P n).metric.inner x (φ n x v - v) (φ n x v - v)) ≤
          δ n * Real.sqrt ((P n).metric.inner x v v)) ∧
        Good n (P n) ∧ R n (P n) (φ n) (hφ n) ∧
        ∀ x v, P₀.metric.inner x v v ≤ Real.exp (4 * η) * (P n).metric.inner x v v ∧
          (P n).metric.inner x v v ≤ Real.exp (4 * η) * P₀.metric.inner x v v := by
  classical
  let C (P : SmoothOrthonormalParallelism I M ι) : Prop :=
    ∀ x v, P₀.metric.inner x v v ≤ Real.exp (4 * η) * P.metric.inner x v v ∧
      P.metric.inner x v v ≤ Real.exp (4 * η) * P₀.metric.inner x v v
  have hex (n : ℕ) (P : SmoothOrthonormalParallelism I M ι) :
      ∃ φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
      ∃ hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))),
        (∀ x v, Real.sqrt (P.metric.inner x (φ x v - v) (φ x v - v)) ≤
          δ n * Real.sqrt (P.metric.inner x v v)) ∧
        (C P → Good n P → Good (n + 1) (P.gauge φ hφ) ∧ R n P φ hφ) := by
    by_cases h : C P ∧ Good n P
    · obtain ⟨φ, hφ, hsmall, hg, hr⟩ := hstep n P h.1 h.2
      exact ⟨φ, hφ, hsmall, fun _ _ => ⟨hg, hr⟩⟩
    · let φ (x : M) : TangentSpace I x ≃L[ℝ] TangentSpace I x :=
        ContinuousLinearEquiv.refl ℝ _
      have hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
          (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
            (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))) :=
        contMDiff_id.clm_bundle_id
      refine ⟨φ, hφ, ?_, fun hC hG => (h ⟨hC, hG⟩).elim⟩
      intro x v
      simpa only [φ, ContinuousLinearEquiv.refl_apply, sub_self, map_zero, Real.sqrt_zero]
        using mul_nonneg (hδ0 n) (Real.sqrt_nonneg (P.metric.inner x v v))
  let ψ (n : ℕ) (P : SmoothOrthonormalParallelism I M ι) := (hex n P).choose
  let hψ (n : ℕ) (P : SmoothOrthonormalParallelism I M ι) := (hex n P).choose_spec.choose
  let P : ℕ → SmoothOrthonormalParallelism I M ι :=
    Nat.rec P₀ (fun n Q => Q.gauge (ψ n Q) (hψ n Q))
  let φ := fun n => ψ n (P n)
  let hφ := fun n => hψ n (P n)
  have hp0 : P 0 = P₀ := rfl
  have hpstep (n : ℕ) : P (n + 1) = (P n).gauge (φ n) (hφ n) := rfl
  have hs (n : ℕ) (x : M) (v : TangentSpace I x) :
      Real.sqrt ((P n).metric.inner x (φ n x v - v) (φ n x v - v)) ≤
        δ n * Real.sqrt ((P n).metric.inner x v v) :=
    (hex n (P n)).choose_spec.choose_spec.1 x v
  have hc (n : ℕ) : C (P n) :=
    SmoothRiemannianMetric.gaugeMetric_sequence_comparison_of_sum_le
      (fun n => (P n).metric) φ hφ (fun _ => rfl) δ hδ0 hδ hs (hbudget n)
  have hg (n : ℕ) : Good n (P n) := by
    induction n with
    | zero => exact hzero
    | succ n ih =>
      exact ((hex n (P n)).choose_spec.choose_spec.2 (hc n) ih).1
  refine ⟨P, φ, hφ, hp0, fun n => ⟨hpstep n, hs n, hg n, ?_, hc n⟩⟩
  exact ((hex n (P n)).choose_spec.choose_spec.2 (hc n) (hg n)).2

end DifferentialGeometry
