/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeIteration
import RicciFlow.Geometry.Connection.ParallelFrameScalarStep
import RicciFlow.Geometry.Hodge.FrameProjectedPairing
import RicciFlow.Analysis.SpecificLimits.GaugeEnvelope

/-! # Constructing geometric iteration from actual stationary correctors

The numerical envelopes are constructed first. The guarded geometric recursion
then selects actual stationary scalar correctors, retaining their gauge identity
and the genuine pre-projection residual. Only a local pointwise corrector
producer in a fixed metric envelope remains an input. Neither a future sequence
nor its convergence, uniform metric comparison, or symmetry is assumed.
-/

noncomputable section
open Bundle Finset ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry
open Geometry.Hodge.Frame
open DifferentialForm (normalizedMetric toFormL2)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform local production of the genuine stationary scalar correction
constructs actual infinite geometric gauges with summable increments and
pre-projection residuals. This construction engine does not assert the still
separate pointwise analytic producer. -/
theorem exists_gauge_sequence_of_stationary_correctors
    (P₀ : SmoothOrthonormalParallelism I M ι)
    {Kσ Kρ t₀ u₀ η : ℝ} (hKσ : 0 ≤ Kσ) (hKρ : 0 ≤ Kρ)
    (ht₀ : 0 ≤ t₀) (hu₀ : 0 ≤ u₀) (hut : u₀ ≤ 2 * t₀)
    (hsmall : 4 * (48 * (Kσ + Kρ)) * t₀ ≤ Real.log 2)
    (hbudget : 4 * (48 * (Kσ + Kρ)) * t₀ ≤ η)
    (hT₀ : ∀ x, orderedTorsionNorm P₀.metric P₀.connection P₀.frame x ≤ t₀)
    (hQ₀ : ∀ x, orderedBilinearNorm (P₀.metric.inner x) (fun i => P₀.frame i x)
      (P₀.connection.torsion x - frameTensorMeanProjection P₀.metric P₀.frame P₀.isFrame
        P₀.orthonormal (frameTorsionForm P₀.metric P₀.frame) x) ≤ u₀)
    (hcorrect : ∀ (P : SmoothOrthonormalParallelism I M ι) (t u : ℝ),
      (∀ x v, P₀.metric.inner x v v ≤ Real.exp (4 * η) * P.metric.inner x v v ∧
        P.metric.inner x v v ≤ Real.exp (4 * η) * P₀.metric.inner x v v) →
      0 ≤ t → t ≤ 2 * t₀ → 0 ≤ u → u ≤ 2 * t →
      (∀ x, orderedTorsionNorm P.metric P.connection P.frame x ≤ t) →
      (∀ x, orderedBilinearNorm (P.metric.inner x) (fun i => P.frame i x)
        (P.connection.torsion x - frameTensorMeanProjection P.metric P.frame P.isFrame
          P.orthonormal (frameTorsionForm P.metric P.frame) x) ≤ u) →
      ∃ α : ι → smoothMeanZeroFrameForms P.metric P.frame P.isFrame P.orthonormal 1,
        (∀ i (β : smoothMeanZeroFrameForms P.metric P.frame P.isFrame P.orthonormal 1),
          frameProjectedPairing P.metric P.frame P.isFrame P.orthonormal 0
            (coefficientRepresenter P.metric P.frame 1 (fun _ => i) + (α i).val) β.val = 0) ∧
        (∀ x, Real.sqrt (∑ a, (normalizedMetric P.metric 1).inner x
          ((α a).val x) ((α a).val x)) ≤ Kσ * u) ∧
        ∀ x,
          let ρ := fun a =>
            frameMeanComplement P.metric P.frame P.isFrame P.orthonormal 2
              (DifferentialForm.exteriorDerivative
                (coefficientRepresenter P.metric P.frame 1 (fun _ => a) + (α a).val)) +
            frameMeanProjection P.metric P.frame P.isFrame P.orthonormal 2
              (toFormL2 P.metric 2 (DifferentialForm.exteriorDerivative (α a).val))
          Real.sqrt (2 * ∑ a, (normalizedMetric P.metric 2).inner x (ρ a x) (ρ a x)) ≤
            Kρ * t * u) :
    ∃ t u : ℕ → ℝ,
    ∃ P : ℕ → SmoothOrthonormalParallelism I M ι,
    ∃ φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x,
    ∃ hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))),
      t 0 = t₀ ∧ u 0 = u₀ ∧ P 0 = P₀ ∧
      Summable u ∧ Summable (fun n => (48 * (Kσ + Kρ)) * u n) ∧
      (∑' n, (48 * (Kσ + Kρ)) * u n) ≤ η ∧
      Summable (fun n => t n * u n) ∧
      ∀ n,
        0 ≤ t n ∧ t n ≤ 2 * t₀ ∧ 0 ≤ u n ∧ u n ≤ (1 / 2 : ℝ) ^ n * u₀ ∧
        P (n + 1) = (P n).gauge (φ n) (hφ n) ∧
        (∀ x v, Real.sqrt ((P n).metric.inner x (φ n x v - v) (φ n x v - v)) ≤
          ((48 * (Kσ + Kρ)) * u n) * Real.sqrt ((P n).metric.inner x v v)) ∧
        (∀ x, orderedTorsionNorm (P n).metric (P n).connection (P n).frame x ≤ t n) ∧
        (∀ x, orderedBilinearNorm ((P n).metric.inner x) (fun i => (P n).frame i x)
          ((P n).connection.torsion x - frameTensorMeanProjection (P n).metric (P n).frame
            (P n).isFrame (P n).orthonormal (frameTorsionForm (P n).metric (P n).frame) x) ≤
              u n) ∧
        (∀ x v, P₀.metric.inner x v v ≤ Real.exp (4 * η) * (P n).metric.inner x v v ∧
          (P n).metric.inner x v v ≤ Real.exp (4 * η) * P₀.metric.inner x v v) ∧
        (∃ α : ι → smoothMeanZeroFrameForms (P n).metric (P n).frame
            (P n).isFrame (P n).orthonormal 1,
          (∀ i (β : smoothMeanZeroFrameForms (P n).metric (P n).frame
              (P n).isFrame (P n).orthonormal 1),
            frameProjectedPairing (P n).metric (P n).frame (P n).isFrame (P n).orthonormal 0
              (coefficientRepresenter (P n).metric (P n).frame 1 (fun _ => i) + (α i).val)
                β.val = 0) ∧
          ∀ x, (φ n x).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ +
            frameEndomorphism (P n).frame (fun i => (α i).val) x) ∧
        ∀ x, orderedBilinearNorm ((P (n + 1)).metric.inner x)
          (fun i => (P (n + 1)).frame i x)
          ((P (n + 1)).connection.torsion x -
            (frameTensorMeanProjection (P n).metric (P n).frame (P n).isFrame
              (P n).orthonormal (frameTorsionForm (P n).metric (P n).frame)).gaugeBilinear
                (φ n) (hφ n) x) ≤ 24 * (Kσ + Kρ) * t n * u n := by
  classical
  let K := 48 * (Kσ + Kρ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hσK : Kσ ≤ K := by dsimp [K]; linarith
  have hρK : 24 * (Kσ + Kρ) ≤ K := by dsimp [K]; linarith
  obtain ⟨t, u, htzero, huzero, hrec, hb, hsu, _, hsδ, hδsum, hstu⟩ :=
    Real.exists_gauge_recurrence_envelope hK ht₀ hu₀ hut hsmall hbudget
  let Good (n : ℕ) (P : SmoothOrthonormalParallelism I M ι) : Prop :=
    (∀ x, orderedTorsionNorm P.metric P.connection P.frame x ≤ t n) ∧
    ∀ x, orderedBilinearNorm (P.metric.inner x) (fun i => P.frame i x)
      (P.connection.torsion x - frameTensorMeanProjection P.metric P.frame P.isFrame
        P.orthonormal (frameTorsionForm P.metric P.frame) x) ≤ u n
  let R := fun (n : ℕ) (P : SmoothOrthonormalParallelism I M ι)
      (φ : ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
      (hφ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun x => (⟨x, (φ x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x)))) =>
    (∃ α : ι → smoothMeanZeroFrameForms P.metric P.frame P.isFrame P.orthonormal 1,
      (∀ i (β : smoothMeanZeroFrameForms P.metric P.frame P.isFrame P.orthonormal 1),
        frameProjectedPairing P.metric P.frame P.isFrame P.orthonormal 0
          (coefficientRepresenter P.metric P.frame 1 (fun _ => i) + (α i).val) β.val = 0) ∧
      ∀ x, (φ x).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ +
        frameEndomorphism P.frame (fun i => (α i).val) x) ∧
    ∀ x, orderedBilinearNorm ((P.gauge φ hφ).metric.inner x)
      (fun i => (P.gauge φ hφ).frame i x)
      ((P.gauge φ hφ).connection.torsion x -
        (frameTensorMeanProjection P.metric P.frame P.isFrame P.orthonormal
          (frameTorsionForm P.metric P.frame)).gaugeBilinear φ hφ x) ≤
        24 * (Kσ + Kρ) * t n * u n
  have hzero : Good 0 P₀ := by
    dsimp [Good]
    rw [htzero, huzero]
    exact ⟨hT₀, hQ₀⟩
  obtain ⟨P, φ, hφ, hpzero, hp⟩ := exists_gauge_sequence_of_local_step P₀
    (fun n => K * u n) (fun n => mul_nonneg hK (hb n).2.1)
    (fun n => (hb n).2.2.2.2.2.2.1.le)
    (fun n => (hb n).2.2.2.2.2.2.2) Good R hzero (by
      intro n P hcmp hg
      have ht : 0 ≤ t n := (hb n).1
      have hu : 0 ≤ u n := (hb n).2.1
      obtain ⟨α, hα, ha, hr⟩ := hcorrect P (t n) (u n) hcmp ht
        (hb n).2.2.2.1 hu (hb n).2.2.2.2.2.1 hg.1 hg.2
      have hσsmall : Kσ * u n ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_right hσK hu).trans (hb n).2.2.2.2.2.2.1.le
      obtain ⟨φ, hφ, hφσ, hsize, hfinal⟩ := P.exists_gauge_step_of_scalar_corrector
        (fun i => (α i).val) ht hu hKσ hKρ hσsmall
        (hb n).2.2.2.2.2.1 hg.1 hg.2 ha hr
      refine ⟨φ, hφ, ?_, ?_, ⟨⟨α, hα, hφσ⟩, fun x => (hfinal x).2.2⟩⟩
      · intro x v
        exact (hsize x v).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hσK hu) (Real.sqrt_nonneg _))
      · constructor
        · intro x
          apply (hfinal x).1.trans
          rw [(hrec n).1]
          exact mul_le_mul_of_nonneg_right
            (add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hρK hu)) ht
        · intro x
          simpa only [(hrec n).2] using (hfinal x).2.1)
  refine ⟨t, u, P, φ, hφ, htzero, huzero, hpzero, hsu, hsδ, hδsum, hstu, ?_⟩
  intro n
  obtain ⟨hnext, hsize, hg, hr, hcmp⟩ := hp n
  refine ⟨(hb n).1, (hb n).2.2.2.1, (hb n).2.1, (hb n).2.2.2.2.1,
    hnext, hsize, hg.1, hg.2, hcmp, hr.1, ?_⟩
  rw [hnext]
  exact hr.2

end DifferentialGeometry
