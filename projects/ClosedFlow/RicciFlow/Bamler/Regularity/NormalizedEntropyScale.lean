/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.ExpandingEntropyNashLimit
import RicciFlow.Geometry.Compactness.Pointed.ParabolicSource
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling
import RicciFlow.Bamler.Entropy.NashScaling
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# A uniform small entropy scale in a fixed manifold model

The scale is chosen before the actual compact connected source manifold,
flow, original time domain, pole and full kernel. A counterexample sequence
is rescaled on its exact original domains into expanding ordinary cylinders.
The actual original-reference entropy limit contradicts the bad values at
one fixed scale. No limiting object or convergence premise is supplied.

This is the normalized quantifier step toward Bamler I Theorem 10.4,
arXiv:2008.07093v3. The model and manifold universe are fixed. Continuity
of the choice, dimensional modeling and physical scaling are separate.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology ENNReal

universe u uE uH

namespace RicciFlow.Bamler.Regularity

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedRiemannianManifold.t2TangentBundle

/-- For each positive tolerance and finite entropy lower bound, one scale
in `(0,1]` works for every actual compact connected source in the fixed
model. The unit cylinder uses the original terminal open ball and both
closed time faces. Both entropies use the identical original full kernel.
No order-connectivity or extra regular-set hypothesis is imposed. -/
theorem exists_normalized_entropy_small_scale (ε Y : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uH} I D)
        [CompactSpace F.M] [ConnectedSpace F.M],
        RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier →
        Icc (-1 : ℝ) 0 ⊆ D.carrier →
        ∀ K : KernelFunction F.M,
          IsEvolvingHeatKernelOn F.S.base.metric D.carrier K →
          (∀ t ∈ Icc (-1 : ℝ) 0,
            ∀ y ∈ riemannianBallOf (F.S.base.metric 0) F.basepoint 1,
              curvDerivNorm 0 (F.S.base.metric t) y ≤ 1) →
          -Y ≤ pointedNashEntropy F.S.base.metric K (-1) 0 F.basepoint →
          -ε ≤ pointedNashEntropy F.S.base.metric K (-δ) 0 F.basepoint := by
  classical
  by_contra h
  push Not at h
  let R : ℕ → ℝ := fun i => (i : ℝ) + 2
  let c : ℕ → ℝ := fun i => R i ^ 2
  have hR (i : ℕ) : 0 < R i := by dsimp only [R]; positivity
  have hc (i : ℕ) : 0 < c i := sq_pos_of_pos (hR i)
  have hcone (i : ℕ) : 1 ≤ c i := by
    dsimp only [c, R]
    nlinarith [Nat.cast_nonneg (α := ℝ) i]
  have hδ (i : ℕ) : 0 < (c i)⁻¹ := inv_pos.mpr (hc i)
  have hδone (i : ℕ) : (c i)⁻¹ ≤ 1 := (inv_le_one₀ (hc i)).mpr (hcone i)
  have hcounter (i : ℕ) := h ((c i)⁻¹) (hδ i) (hδone i)
  choose D F hcompact hconnected hflow hwindow K hK hRm hN hbad using hcounter
  let : ∀ i, CompactSpace (F i).M := hcompact
  let : ∀ i, ConnectedSpace (F i).M := hconnected
  have hzero (i : ℕ) : (0 : ℝ) ∈ (D i).carrier :=
    hwindow i ⟨by norm_num, le_rfl⟩
  let Dhat : ℕ → RealTimeInterval := fun i =>
    parabolicInterval (D i) 0 (c i) (hzero i)
  let Fhat : ∀ i, PointedFlowData.{u, uE, uH} I (Dhat i) := fun i =>
    (F i).parabolicAt (F i).basepoint 0 (c i) (hc i) (hzero i)
  let : ∀ i, CompactSpace (Fhat i).M := fun i =>
    inferInstanceAs (CompactSpace (F i).M)
  let : ∀ i, ConnectedSpace (Fhat i).M := fun i =>
    inferInstanceAs (ConnectedSpace (F i).M)
  let Khat : ∀ i, KernelFunction (Fhat i).M := fun i =>
    rescaledKernel (Module.finrank ℝ E) (K i) (c i) 0
  have hflowhat (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (Fhat i).S.base.metric (Dhat i).carrier :=
    (F i).parabolicAt_isRicciFlowOn (F i).basepoint (hflow i)
      0 (c i) (hc i) (hzero i)
  have hKhat (i : ℕ) :
      IsEvolvingHeatKernelOn (Fhat i).S.base.metric (Dhat i).carrier (Khat i) :=
    (hK i).parabolic_rescale (hflow i).metric_local_extension (c i) (hc i) 0
  have hwindowhat (i : ℕ) : Icc (-(R i ^ 2)) 0 ⊆ (Dhat i).carrier := by
    change Icc (-(c i)) 0 ⊆ (Dhat i).carrier
    apply parabolicInterval_Icc_subset_carrier 0 (c i) (hc i) (hzero i)
    simpa only [neg_div, div_self (hc i).ne', zero_div, zero_add] using hwindow i
  have hscale (i : ℕ) {s : ℝ} (hs : -1 ≤ s) (hs0 : s < 0) :
      pointedNashEntropy (Fhat i).S.base.metric (Khat i) (c i * s) 0
        (Fhat i).basepoint =
      pointedNashEntropy (F i).S.base.metric (K i) s 0 (F i).basepoint := by
    simpa only [sub_zero, mul_zero] using! pointedNashEntropy_parabolic_rescale
      (hK i (-1) 0 (by norm_num) (hwindow i)) hs hs0 le_rfl
      (c i) (hc i) 0 (F i).basepoint
  have hNhat (i : ℕ) :
      -Y ≤ pointedNashEntropy (Fhat i).S.base.metric (Khat i)
        (-(R i ^ 2)) 0 (Fhat i).basepoint := by
    have heq := hscale i (s := -1) le_rfl (by norm_num)
    simp only [mul_neg, mul_one] at heq
    exact heq.symm ▸ hN i
  have hbadhat (i : ℕ) :
      pointedNashEntropy (Fhat i).S.base.metric (Khat i)
        (-1) 0 (Fhat i).basepoint < -ε := by
    have heq := hscale i (s := -(c i)⁻¹) (neg_le_neg (hδone i))
      (neg_lt_zero.mpr (hδ i))
    rw [mul_neg, mul_inv_cancel₀ (hc i).ne'] at heq
    exact heq.symm ▸ hbad i
  have hRmhat (i : ℕ) : ∀ t ∈ Icc (-(R i ^ 2)) 0,
      ∀ y ∈ riemannianBallOf ((Fhat i).S.base.metric 0) (Fhat i).basepoint (R i),
        curvDerivNorm 0 ((Fhat i).S.base.metric t) y ≤ (R i)⁻¹ ^ 2 := by
    change ∀ t ∈ Icc (-(R i ^ 2)) 0,
      ∀ y ∈ riemannianBallOf
        (scaleMetric (c i) (hc i) ((F i).S.base.metric (0 + 0 / c i)))
        (F i).basepoint (R i),
        curvDerivNorm 0
          (scaleMetric (c i) (hc i) ((F i).S.base.metric (0 + t / c i))) y ≤
          (R i)⁻¹ ^ 2
    simp only [zero_div, zero_add]
    intro t ht y hy
    have htime : t / c i ∈ Icc (-1 : ℝ) 0 := by
      constructor
      · apply (le_div_iff₀ (hc i)).mpr
        simpa only [neg_mul, one_mul] using ht.1
      · exact div_nonpos_of_nonpos_of_nonneg ht.2 (hc i).le
    have hsqrt : Real.sqrt (c i) = R i := Real.sqrt_sq (hR i).le
    have hball :
        riemannianBallOf (scaleMetric (c i) (hc i) ((F i).S.base.metric 0))
          (F i).basepoint (R i) =
        riemannianBallOf ((F i).S.base.metric 0) (F i).basepoint 1 := by
      simpa only [hsqrt, mul_one] using
        riemannianBallOf_scaleMetric (c i) (hc i)
          ((F i).S.base.metric 0) (F i).basepoint 1
    have hold := hRm i (t / c i) htime y (hball ▸ hy)
    rw [curvDerivNorm_scaleMetric]
    simp only [pow_zero, mul_one]
    calc
      _ ≤ 1 / c i := div_le_div_of_nonneg_right hold (hc i).le
      _ = (R i)⁻¹ ^ 2 := by simp only [c, one_div, inv_pow]
  let X : PointedRiemannianSeq.{u, uE, uH} I :=
    { obj := fun i => (Fhat i).atTime 0 }
  let : ∀ i, CompactSpace (X.obj i).M := fun i =>
    inferInstanceAs (CompactSpace (Fhat i).M)
  let : ∀ i, ConnectedSpace (X.obj i).M := fun i =>
    inferInstanceAs (ConnectedSpace (Fhat i).M)
  have hRinf : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
  obtain ⟨ν, _, hlimit⟩ :=
    exists_subsequence_nashEntropy_tendsto_zero_of_expanding_entropy (X := X)
      (fun i => (Fhat i).S.base.metric) (fun i => (Dhat i).carrier)
      hflowhat (fun _ => rfl) Khat hKhat hR hRinf
      (Eventually.of_forall hwindowhat) (Eventually.of_forall hNhat)
      (Eventually.of_forall hRmhat) 2 (by norm_num)
  have hnear := (hlimit 1 (by norm_num)).eventually (lt_mem_nhds (neg_lt_zero.mpr hε))
  obtain ⟨i, hi⟩ := hnear.exists
  exact (not_lt_of_ge (hbadhat (ν i)).le) hi

end RicciFlow.Bamler.Regularity
