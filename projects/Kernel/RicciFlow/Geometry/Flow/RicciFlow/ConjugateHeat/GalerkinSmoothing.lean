/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.DifferentialInequality.TimeWeightedEnergy
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Galerkin.Subsequence
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Critical.Span
import DifferentialGeometry.Analysis.Spectral.Intrinsic.Garding.MetricLaplacianDifference.FiniteSpan
import DifferentialGeometry.Analysis.Spectral.Intrinsic.HeatSemigroup.Galerkin.Energy

/-!
# Quantitative smoothing for conjugate-heat Galerkin limits

The compact regular slab supplies actual finite spectral perturbation estimates.
A time-weighted energy hierarchy retains their positive dissipation and passes
to the existing strongly convergent Galerkin subsequence. Constants are uniform
in smooth initial data and finite cutoffs for each fixed terminal time and duration.
No kernel, negative-order evolution or uniformity in terminal time is asserted.
-/

set_option autoImplicit false
noncomputable section
open Set
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral (tensorHsSmoothRepr scalarSmul)
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.L2

namespace DifferentialGeometry.PDE.RicciFlow.Entropy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

/-- A finite spectral identity transfers the public geometric critical
pairing estimate to the actual Galerkin perturbation. Only public declarations
are used; the upstream private Galerkin closure lemma is not imported by name. -/
private theorem finite_pairing_from_critical_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (T : D.RegularTime) (t C : ℝ) (k : ℕ)
    (hcore : ∀ v : ScalarH2Core (I := I) (M := M) (S.family.metric (T : ℝ)),
      tensorHsZeroEquivL2
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            (S.family.metric (T : ℝ)) 0 0)
          (lapDiffA20 S.family.metric T t v.1) =
        lapDiffCore (S.family.metric (T : ℝ)) (S.family.metric ((T : ℝ) - t)) v)
    (F : Finset (TensorEigenIdx (I := I) (M := M) (S.family.metric (T : ℝ)) 0 0))
    (c : TensorEigenIdx (I := I) (M := M) (S.family.metric (T : ℝ)) 0 0 → ℝ)
    (hcrit : ∀ (v : TensorHs (I := I) (M := M) (S.family.metric (T : ℝ)) 0 0 0)
      (hv : (Function.support v.coeff).Finite), hv.toFinset ⊆ F →
      2 * ∑ i ∈ F, tensorSobolevWeight i (k : ℝ) *
        (v.coeff i * tensorL2Coeff
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            (S.family.metric (T : ℝ)) 0 0)
          (SmoothCcTensor.toL2
            (scalarLapDiffCc (S.family.metric (T : ℝ))
              (S.family.metric ((T : ℝ) - t)) (tensorHsSmoothRepr v hv) +
            scalarSmul (S.family.metric (T : ℝ)) 0 0
              (conjCoeff S ((T : ℝ) - t)) (tensorHsSmoothRepr v hv))) i) ≤
        ((23 : ℝ) / 12) *
          (∑ i ∈ F, tensorSobolevWeight i ((k + 1 : ℕ) : ℝ) * (v.coeff i) ^ 2) +
        C * ∑ i ∈ F, tensorSobolevWeight i (k : ℝ) * (v.coeff i) ^ 2) :
    2 * ∑ i ∈ F, tensorSobolevWeight i (k : ℝ) *
      (c i * (scalarGalerkinPert S T t
        (scalarGalerkinVec (S.family.metric (T : ℝ)) F c 2)).coeff i) ≤
      ((23 : ℝ) / 12) *
        (∑ i ∈ F, tensorSobolevWeight i ((k : ℝ) + 1) * (c i) ^ 2) +
      C * ∑ i ∈ F, tensorSobolevWeight i (k : ℝ) * (c i) ^ 2 := by
  classical
  let q := S.family.metric (T : ℝ)
  let v := scalarGalerkinVec q F c 0
  let hv := scalarGalerkinVec_finite q F c 0
  have hsub : hv.toFinset ⊆ F := fun i hi =>
    scalarGalerkinVec_support q F c 0 (hv.mem_toFinset.mp hi)
  have hc := hcrit v hv hsub
  have hforce := galerkinPert_fin_of S T t hcore F c
  have hcoeff (i) (hi : i ∈ F) : v.coeff i = c i := by
    exact (scalarGalerkinVec_coeff q F c 0 i).trans (ite_eq_left hi)
  have hleft :
      (∑ i ∈ F, tensorSobolevWeight i (k : ℝ) *
        (c i * (scalarGalerkinPert S T t (scalarGalerkinVec q F c 2)).coeff i)) =
      ∑ i ∈ F, tensorSobolevWeight i (k : ℝ) *
        (v.coeff i * tensorL2Coeff
          (tensorResolventL2_isCompactOperator (I := I) (M := M) q 0 0)
          (SmoothCcTensor.toL2
            (scalarLapDiffCc q (S.family.metric ((T : ℝ) - t)) (tensorHsSmoothRepr v hv) +
            scalarSmul q 0 0 (conjCoeff S ((T : ℝ) - t)) (tensorHsSmoothRepr v hv))) i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcoeff i hi, hforce i]
  have heq (a : ℝ) : (∑ i ∈ F, tensorSobolevWeight i a * (v.coeff i) ^ 2) =
      ∑ i ∈ F, tensorSobolevWeight i a * (c i) ^ 2 := by
    exact Finset.sum_congr rfl (fun i hi => by rw [hcoeff i hi])
  rw [← hleft, heq, heq] at hc
  simpa only [Nat.cast_add, Nat.cast_one] using hc

/-- The public compact-slab critical and core producers supply the actual
finite Galerkin pairing bound, uniformly in all finite cutoffs and coefficients.
The constants are chosen after terminal time and duration. -/
theorem galerkin_pairing_span
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {a b : ℝ} (hab : Icc a b ⊆ D.regular) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 ∧
      ∀ T : D.RegularTime, (T : ℝ) ∈ Icc a b →
        ∀ duration : ℝ, 0 < duration → duration ≤ rho → a ≤ (T : ℝ) - duration →
          ∃ Cmid : ℕ → ℝ, (∀ k, 0 ≤ Cmid k) ∧
            ∀ (k : ℕ) t, t ∈ Icc 0 duration →
              ∀ (F : Finset (TensorEigenIdx (I := I) (M := M)
                (S.family.metric (T : ℝ)) 0 0))
                (c : TensorEigenIdx (I := I) (M := M)
                  (S.family.metric (T : ℝ)) 0 0 → ℝ),
                2 * ∑ i ∈ F, tensorSobolevWeight i (k : ℝ) *
                  (c i * (scalarGalerkinPert S T t
                    (scalarGalerkinVec (S.family.metric (T : ℝ)) F c 2)).coeff i) ≤
                  ((23 : ℝ) / 12) *
                    (∑ i ∈ F, tensorSobolevWeight i ((k : ℝ) + 1) * (c i) ^ 2) +
                  Cmid k * ∑ i ∈ F, tensorSobolevWeight i (k : ℝ) * (c i) ^ 2 := by
  obtain ⟨rho1, h1, h1one, hcritical⟩ := scalar_crit_span S hS hab
  obtain ⟨rho2, h2, _, hoperator⟩ := lapA20_span S.family.metric hS.smoothMetric hab
  refine ⟨min rho1 rho2, lt_min h1 h2, (min_le_left _ _).trans h1one, ?_⟩
  intro T hT duration hd hdr ha
  obtain ⟨_, Cmid, hCmid, hcrit⟩ :=
    hcritical T hT duration hd (hdr.trans (min_le_left _ _)) ha
  obtain ⟨_, _, _, _, hcore⟩ :=
    hoperator T hT duration hd (hdr.trans (min_le_right _ _)) ha
  refine ⟨Cmid, hCmid, ?_⟩
  intro k t ht F c
  exact finite_pairing_from_critical_bound S T t (Cmid k) k (hcore t ht) F c
    (fun v hv hsub => hcrit k t ht F v hv hsub)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
private theorem finite_energy_smoothing
    {g : SmoothRiemannianMetric I M} {r s : ℕ}
    (F : Finset (TensorEigenIdx (I := I) (M := M) g r s))
    (U A : ℝ → TensorEigenIdx (I := I) (M := M) g r s → ℝ)
    (m : ℕ) {T C : ℝ}
    (hcont : ∀ i ∈ F, ContinuousOn (fun t => U t i) (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, ∀ i ∈ F,
      HasDerivWithinAt (fun q => U q i)
        (-TensorEigenIdx.lambda i * U t i + A t i) (Ici t) t)
    (hpair : ∀ j ≤ m, ∀ t ∈ Ioo 0 T,
      2 * ∑ i ∈ F, tensorSobolevWeight i (j : ℝ) * (U t i * A t i) ≤
        ((23 : ℝ) / 12) * galerkinEnergy F U ((j : ℝ) + 1) t +
          C * galerkinEnergy F U (j : ℝ) t)
    {t : ℝ} (ht : 0 < t) (htT : t ≤ T) :
    galerkinEnergy F U (m : ℝ) t ≤
      (m.factorial : ℝ) / (t / 12) ^ m * Real.exp ((C + 2) * t) *
        galerkinEnergy F U 0 0 := by
  let En : ℕ → ℝ → ℝ := fun j q => galerkinEnergy F U (j : ℝ) q
  let En' : ℕ → ℝ → ℝ := fun j q =>
    -2 * galerkinEnergy F U ((j : ℝ) + 1) q +
      2 * galerkinEnergy F U (j : ℝ) q +
      2 * ∑ i ∈ F, tensorSobolevWeight i (j : ℝ) * (U q i * A q i)
  have hEn (j : ℕ) (q : ℝ) (hq : q ∈ Ioo 0 T) :
      HasDerivWithinAt (En j) (En' j q) (Ici q) q :=
    galerkinEnergy_hasDerivWithinAt_ode F U A (j : ℝ) (hderiv q hq)
  have h := DifferentialInequality.energy_hierarchy_smoothing_bound
    (T := T) (c := (1 : ℝ) / 12) (C := C + 2) m (by norm_num)
    (E := En) (E' := En')
    (fun j _ => galerkinEnergy_continuousOn F U (j : ℝ) hcont)
    (fun j _ q _ => galerkinEnergy_nonneg F U (j : ℝ) q)
    (fun j _ q hq => hEn j q hq)
    (fun j hj q hq => by
      have hp := hpair j hj q hq
      dsimp only [En, En']
      push_cast
      nlinarith)
    ht htT
  simpa only [En, Nat.cast_zero, one_div_mul_eq_div] using h

/-- Higher energies of every actual smooth-data conjugate Galerkin limit are
bounded using the initial H0 norm alone. The radius is uniform over admissible
terminal times and durations; the growth constants are chosen after those two
parameters, before initial data and any Galerkin choices. The final elapsed
time is included. This statement does not construct an H0-data completion. -/
theorem galerkinLimHs_smoothing_span
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) {a b : ℝ} (hab : Icc a b ⊆ D.regular) :
    ∃ rho : ℝ, 0 < rho ∧ rho ≤ 1 ∧
      ∀ T : D.RegularTime, (T : ℝ) ∈ Icc a b →
        ∀ duration : ℝ, 0 < duration → duration ≤ rho → a ≤ (T : ℝ) - duration →
          ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧
            ∀ (u0 : SmoothCcTensor (S.family.metric (T : ℝ)) 0 0)
              (V : ℕ → ℝ → TensorEigenIdx (I := I) (M := M)
                (S.family.metric (T : ℝ)) 0 0 → ℝ)
              (phi : ℕ → ℕ)
              (ulim : ℝ → TensorEigenIdx (I := I) (M := M)
                (S.family.metric (T : ℝ)) 0 0 → ℝ)
              (hlim : IsConjGalerkinSubseq S T duration u0 V phi ulim)
              (m : ℕ) (t : ℝ) (ht : 0 < t) (htT : t ≤ duration),
              ‖galerkinLimHs hlim m t ⟨ht.le, htT⟩‖ ^ 2 ≤
                (m.factorial : ℝ) / (t / 12) ^ m * Real.exp (C m * t) *
                  ‖ccTensorToHs (I := I) (M := M)
                    (S.family.metric (T : ℝ)) 0 0 u0‖ ^ 2 := by
  obtain ⟨rho, hrho, hrhoone, hpairing⟩ := galerkin_pairing_span S hS hab
  refine ⟨rho, hrho, hrhoone, ?_⟩
  intro T hT duration hd hdr ha
  obtain ⟨Cmid, hCmid, hpair⟩ := hpairing T hT duration hd hdr ha
  let growth : ℕ → ℝ := fun m =>
    (Finset.range (m + 1)).sup' (by simp) Cmid
  have hmajor (m j : ℕ) (hj : j ≤ m) : Cmid j ≤ growth m := by
    exact Finset.le_sup' Cmid (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  let C : ℕ → ℝ := fun m => growth m + 2
  have hC (m : ℕ) : 0 ≤ C m := by
    have h0 := (hCmid 0).trans (hmajor m 0 (Nat.zero_le m))
    dsimp only [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro u0 V phi ulim hlim m t ht htT
  let q := S.family.metric (T : ℝ)
  let F := eigenFinset (I := I) (M := M) q 0 0
  let A := fun N r => (scalarGalerkinPert S T r
    (scalarGalerkinVec q (F N) (V N r) 2)).coeff
  have hfinite (N : ℕ) : galerkinEnergy (F N) (V N) (m : ℝ) t ≤
      (m.factorial : ℝ) / (t / 12) ^ m * Real.exp (C m * t) *
        ‖ccTensorToHs (I := I) (M := M) q 0 0 u0‖ ^ 2 := by
    have hbound := finite_energy_smoothing (F N) (V N) (A N) m
      (C := growth m) (hlim.cont N)
      (fun r hr i hi => hlim.deriv N r ⟨hr.1.le, hr.2⟩ i hi)
      (fun j hj r hr => by
        have hp := hpair j r ⟨hr.1.le, hr.2.le⟩ (F N) (V N r)
        have hg := mul_le_mul_of_nonneg_right (hmajor m j hj)
          (galerkinEnergy_nonneg (F N) (V N) (j : ℝ) r)
        change 2 * ∑ i ∈ F N, tensorSobolevWeight i (j : ℝ) *
            (V N r i * A N r i) ≤
          ((23 : ℝ) / 12) * galerkinEnergy (F N) (V N) ((j : ℝ) + 1) r +
            growth m * galerkinEnergy (F N) (V N) (j : ℝ) r
        exact hp.trans (add_le_add le_rfl hg)) ht htT
    have hinit : galerkinEnergy (F N) (V N) 0 0 ≤
        ‖ccTensorToHs (I := I) (M := M) q 0 0 u0‖ ^ 2 := by
      rw [galerkinEnergy]
      calc
        ∑ i ∈ F N, tensorSobolevWeight i 0 * (V N 0 i) ^ 2 =
            ∑ i ∈ F N, tensorSobolevWeight i 0 *
              (tensorL2Coeff (tensorResolventL2_isCompactOperator (I := I) (M := M)
                q 0 0) (SmoothCcTensor.toL2 u0) i) ^ 2 := by
          exact Finset.sum_congr rfl (fun i hi => by rw [hlim.initial N i hi])
        _ ≤ ‖ccTensorToHs (I := I) (M := M) q 0 0 u0‖ ^ 2 :=
          cc_partial_le_norm q 0 0 u0 (F N)
    exact hbound.trans (mul_le_mul_of_nonneg_left hinit (by positivity))
  have hconv := ((galerkinLim_tendsto hlim m t ⟨ht.le, htT⟩).norm).pow 2
  apply le_of_tendsto hconv
  filter_upwards [] with n
  rw [galerkinVec_norm_sq]
  exact hfinite (phi n)

end DifferentialGeometry.PDE.RicciFlow.Entropy
