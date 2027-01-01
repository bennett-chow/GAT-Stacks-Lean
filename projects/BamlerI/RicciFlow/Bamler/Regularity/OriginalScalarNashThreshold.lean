/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.OriginalNashConvergence
import RicciFlow.Geometry.Compactness.Pointed.ParabolicSource
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Original-reference terminal entropy with controlled original scalar curvature

These conditional theorems retain an explicit scalar lower bound at the
ORIGINAL reference. They do not assert that Bamler I's source hypotheses
produce that bound. The positive threshold precedes all geometry and scales;
the same original canonical kernel is used through the closed terminal face.
No source correction or full original Theorem 10.3 closure is inferred.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology ENNReal

namespace RicciFlow.Bamler.Regularity
universe u uE
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- A normalized terminal threshold with a fixed lower scalar bound at the
ORIGINAL reference -1. The additional bound precedes the choice of delta. -/
theorem exists_normalized_original_nash_threshold_of_scalar_lower_bound
    (κ ε : ℝ) (_ : 0 ≤ κ) (hε : 0 < ε) (hεone : ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
        [CompactSpace F.M] [ConnectedSpace F.M]
        (hinterval : OrdConnected D.carrier),
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
          let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
          Icc (-1 : ℝ) 0 ⊆ D.carrier →
          (∀ y, -κ ≤ metricScalarAt (F.S.base.metric (-1)) y) →
          -δ ≤ pointedNashEntropy F.S.base.metric K (-1) 0 F.basepoint →
          ∀ v ∈ Icc (-(1-ε)) 0 ∩ D.carrier,
            ∀ x ∈ riemannianClosedBallOf (F.S.base.metric 0) F.basepoint ε⁻¹,
              -ε ≤ pointedNashEntropy F.S.base.metric K (-1) v x := by
  classical
  by_contra h
  dsimp only at h
  push Not at h
  have hcounter (i : ℕ) := h (1 / ((i : ℝ) + 1)) (by positivity)
  choose D F hcompact hconn hinterval hflow hwindow hscalar hN v hv x hx hbad
    using hcounter
  let : ∀ i, CompactSpace (F i).M := hcompact
  let : ∀ i, ConnectedSpace (F i).M := hconn
  let K : ∀ i, KernelFunction (F i).M := fun i =>
    intervalHeatKernel (F i).S.base.metric (hinterval i) (hflow i).metric_local_extension
  have hnonpos (i : ℕ) :
      pointedNashEntropy (F i).S.base.metric (K i) (-1) 0 (F i).basepoint ≤ 0 := by
    have hKi := isEvolvingHeatKernelOn_intervalHeatKernel (F i).S.base.metric
      (hinterval i) (hflow i).metric_local_extension
    have hh := homogeneousNashEvolution_mem_Icc_on (hflow i) hKi
      (show (-1 : ℝ) < (-1 + 0) / 2 by norm_num)
      (show ((-1 : ℝ) + 0) / 2 < 0 by norm_num) (hwindow i) (F i).basepoint
    exact neg_nonneg.mp (hh.1.trans hh.2)
  have hsmall : Tendsto (fun i : ℕ => 1 / ((i : ℝ) + 1)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have hNlim : Tendsto (fun i =>
      pointedNashEntropy (F i).S.base.metric (K i) (-1) 0 (F i).basepoint)
      atTop (𝓝 0) := by
    have hh := squeeze_zero (fun i => neg_nonneg.mpr (hnonpos i))
      (fun i => by
        have hi : -(1 / ((i : ℝ)+1)) ≤
            pointedNashEntropy (F i).S.base.metric (K i) (-1) 0 (F i).basepoint := hN i
        linarith only [hi])
      hsmall
    simpa only [neg_neg, neg_zero] using hh.neg
  let J := RealTimeInterval.closed (-1) 0 (by norm_num)
  let X : PointedRiemannianSeq.{u, uE, uE} 𝓘(ℝ, E) :=
    { obj := fun i => (F i).atTime 0 }
  let S : ∀ i, SolutionOn (I := 𝓘(ℝ, E)) (M := (X.obj i).M) J :=
    fun i => (F i).S.timeRestrict J
  let : ∀ i, CompactSpace (X.obj i).M := fun i => hcompact i
  let : ∀ i, ConnectedSpace (X.obj i).M := fun i => hconn i
  have hflowPast (i : ℕ) : RicciFlow.Geometry.Flow.IsRicciFlowOn
      (S i).base.metric J.carrier := (hflow i).mono (hwindow i)
  let Kpast : ∀ i, KernelFunction (X.obj i).M := fun i =>
    intervalHeatKernel (S i).base.metric ordConnected_Icc (hflowPast i).metric_local_extension
  have hNeq (i : ℕ) (v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 0)
      (hgap : -1 < v) (x : (F i).M) :
      pointedNashEntropy (S i).base.metric (Kpast i) (-1) v x =
        pointedNashEntropy (F i).S.base.metric (K i) (-1) v x := by
    have hpair (y : (F i).M) : Kpast i x v y (-1) = K i x v y (-1) := by
      have hh := intervalHeatKernel_eq_on_restrict (F i).S.base.metric
        (hinterval i) ordConnected_Icc (hflow i).metric_local_extension (hwindow i)
        (x := ((v, x), (-1, y)))
        (show ((v, x), (-1, y)) ∈ kernelDomainOn (F i).M (Icc (-1 : ℝ) 0) from
          ⟨⟨le_rfl, by norm_num⟩, hv, hgap⟩)
      exact hh.symm
    change pointedNashEntropy (F i).S.base.metric (Kpast i) (-1) v x = _
    simp only [pointedNashEntropy, hpair]
  have hNpast : Tendsto (fun i =>
      pointedNashEntropy (S i).base.metric (Kpast i) (-1) 0 (X.obj i).basepoint)
      atTop (𝓝 0) := by
    have heq : (fun i =>
        pointedNashEntropy (S i).base.metric (Kpast i) (-1) 0 (X.obj i).basepoint) =
        (fun i => pointedNashEntropy (F i).S.base.metric (K i) (-1) 0 (F i).basepoint) := by
      funext i
      exact hNeq i 0 (by norm_num) (by norm_num) (F i).basepoint
    rw [heq]
    exact hNlim
  have hpast := eventually_original_nash_small_on_closed_cylinder_of_scalar_lower_bound
    (-κ) X S (fun _ => inferInstance) (fun _ => inferInstance) ordConnected_Icc
    (by change interior (Icc (-1 : ℝ) 0) ⊆ Ioo (-1 : ℝ) 0; rw [interior_Icc])
    hflowPast (by norm_num : (-1 : ℝ) < 0) (fun _ h => h) (fun _ => rfl)
    (fun i y => hscalar i y) hNpast
    ε⁻¹ (-(1-ε)) (by positivity) (by linarith) (by linarith) ε hε
  obtain ⟨i, hi⟩ := hpast.exists
  have hvi : -1 < v i := by linarith [(hv i).1.1]
  have hh := hi (v i) (hv i).1 (x i) (hx i)
  change |pointedNashEntropy (S i).base.metric (Kpast i) (-1) (v i) (x i)| < ε at hh
  rw [hNeq i (v i) ⟨hvi.le, by linarith [(hv i).1.2]⟩ hvi (x i)] at hh
  exact (not_lt_of_ge (abs_lt.mp hh).1.le) (hbad i)

/-- The original-reference terminal entropy threshold at physical scale r.
The original scalar hypothesis is dimensionless after multiplication by r²;
it is an explicit additional assumption, not a consequence of Nash smallness. -/
theorem exists_original_nash_threshold_of_scalar_lower_bound
    (κ ε : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hεone : ε ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
        [CompactSpace F.M] [ConnectedSpace F.M]
        (hinterval : OrdConnected D.carrier),
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
          let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
          ∀ (p : F.M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            (∀ y, -κ * (r ^ 2)⁻¹ ≤ metricScalarAt (F.S.base.metric (t-r^2)) y) →
            -δ ≤ pointedNashEntropy F.S.base.metric K (t - r ^ 2) t p →
            ∀ v ∈ Icc (t - (1-ε) * r ^ 2) t ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p (ε⁻¹ * r),
                -ε ≤ pointedNashEntropy F.S.base.metric K (t - r ^ 2) v x := by
  obtain ⟨δ, hδ, hnormalized⟩ :=
    exists_normalized_original_nash_threshold_of_scalar_lower_bound.{u, uE}
      (E := E) κ ε hκ hε hεone
  refine ⟨δ, hδ, ?_⟩
  intro D F _ _ hinterval hflow K p t r hr hwindow hscalar hN
  let c := (r ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hr)
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have ht : t ∈ D.carrier := hwindow ⟨hgap.le, le_rfl⟩
  let Dhat := parabolicInterval D t c ht
  let Fhat := F.parabolicAt p t c hc ht
  let : CompactSpace Fhat.M := inferInstanceAs (CompactSpace F.M)
  let : ConnectedSpace Fhat.M := inferInstanceAs (ConnectedSpace F.M)
  let Khat := rescaledKernel (Module.finrank ℝ E) K c t
  have hintervalhat : OrdConnected Dhat.carrier :=
    parabolicInterval_ordConnected hinterval t c hc ht
  have hflowhat : RicciFlow.Geometry.Flow.IsRicciFlowOn
      Fhat.S.base.metric Dhat.carrier :=
    F.parabolicAt_isRicciFlowOn p hflow t c hc ht
  let Kcanonical := intervalHeatKernel Fhat.S.base.metric hintervalhat
    hflowhat.metric_local_extension
  have hK : IsEvolvingHeatKernelOn F.S.base.metric D.carrier K :=
    isEvolvingHeatKernelOn_intervalHeatKernel F.S.base.metric hinterval
      hflow.metric_local_extension
  have hKhat : IsEvolvingHeatKernelOn Fhat.S.base.metric Dhat.carrier Khat :=
    hK.parabolic_rescale hflow.metric_local_extension c hc t
  have hKcanonical : IsEvolvingHeatKernelOn Fhat.S.base.metric Dhat.carrier Kcanonical :=
    isEvolvingHeatKernelOn_intervalHeatKernel Fhat.S.base.metric hintervalhat
      hflowhat.metric_local_extension
  have hwindowhat : Icc (-1 : ℝ) 0 ⊆ Dhat.carrier := by
    apply parabolicInterval_Icc_subset_carrier t c hc ht
    simpa only [c, div_inv_eq_mul, neg_one_mul, zero_mul, add_zero, sub_eq_add_neg]
      using hwindow
  have hscaled : c * ((t - r ^ 2) - t) = -1 := by
    dsimp only [c]
    field_simp [hr.ne']
    ring
  have hpair (v : ℝ) (hv : v ∈ Dhat.carrier) (hvgap : -1 < v)
      (x y : Fhat.M) : Kcanonical x v y (-1) = Khat x v y (-1) := by
    exact hKhat.unique hKcanonical hintervalhat
      (show ((v, x), (-1, y)) ∈ kernelDomainOn Fhat.M Dhat.carrier from
        ⟨hwindowhat ⟨le_rfl, by norm_num⟩, hv, hvgap⟩)
  have hentropy (v : ℝ) (hv : t - r ^ 2 < v) (hvt : v ≤ t) (x : F.M) :
      pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) (c * (v-t)) x =
        pointedNashEntropy F.S.base.metric K (t - r ^ 2) v x := by
    have hvhat : c * (v-t) ∈ Dhat.carrier := by
      change t + (c * (v-t)) / c ∈ D.carrier
      rw [mul_div_cancel_left₀ _ hc.ne']
      have hback : t + (v-t) = v := by ring
      rw [hback]
      exact hwindow ⟨hv.le, hvt⟩
    have hvgap : -1 < c * (v-t) := by
      rw [← hscaled]
      exact mul_lt_mul_of_pos_left (sub_lt_sub_right hv t) hc
    have hsame :
        pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) (c * (v-t)) x =
          pointedNashEntropy Fhat.S.base.metric Khat (-1) (c * (v-t)) x := by
      have hpoint (y : Fhat.M) : Kcanonical x (c * (v-t)) y (-1) =
          Khat x (c * (v-t)) y (-1) := hpair _ hvhat hvgap x y
      simp only [pointedNashEntropy, hpoint]
    rw [hsame]
    simpa only [hscaled] using!
      pointedNashEntropy_parabolic_rescale (hK (t - r ^ 2) t hgap hwindow)
        le_rfl hv hvt c hc t x
  have hentropy_base :
      pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) 0 Fhat.basepoint =
        pointedNashEntropy F.S.base.metric K (t - r ^ 2) t p := by
    change pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) 0 p = _
    simpa only [sub_self, mul_zero] using hentropy t hgap le_rfl p
  have htime : t + (-1) / c = t-r^2 := by
    dsimp only [c]
    simp only [div_inv_eq_mul, neg_one_mul, sub_eq_add_neg]
  have hscalarhat (y : F.M) : -κ ≤ metricScalarAt (Fhat.S.base.metric (-1)) y := by
    change -κ ≤ metricScalarAt (scaleMetric c hc (F.S.base.metric (t + (-1) / c))) y
    rw [htime, metricScalarAt_scaleMetric]
    have hh := mul_le_mul_of_nonneg_left (hscalar y) (inv_nonneg.mpr hc.le)
    have hid : c⁻¹ * (-κ * (r ^ 2)⁻¹) = -κ := by
      dsimp only [c]
      field_simp [hr.ne']
    rw [hid] at hh
    exact hh
  have hbound := hnormalized Dhat Fhat hintervalhat hflowhat hwindowhat hscalarhat
    (hentropy_base.symm ▸ hN)
  have hsqrt : Real.sqrt c = r⁻¹ := by
    dsimp only [c]
    rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have hball : riemannianClosedBallOf (Fhat.S.base.metric 0) Fhat.basepoint ε⁻¹ =
      riemannianClosedBallOf (F.S.base.metric t) p (ε⁻¹ * r) := by
    have hrad : Real.sqrt c * (ε⁻¹ * r) = ε⁻¹ := by
      rw [hsqrt]
      field_simp [hr.ne']
    change riemannianClosedBallOf (scaleMetric c hc (F.S.base.metric (t + 0 / c)))
      p ε⁻¹ = _
    simpa only [zero_div, add_zero, hrad] using
      riemannianClosedBallOf_scaleMetric c hc (F.S.base.metric t) p (ε⁻¹ * r)
  intro v hv x hx
  let vhat := c * (v-t)
  have hback : t + vhat / c = v := by
    dsimp only [vhat]
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hvhat : vhat ∈ Icc (-(1-ε)) 0 ∩ Dhat.carrier := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hh := mul_le_mul_of_nonneg_left hv.1.1 hc.le
      have hid : c * (t - (1-ε) * r ^ 2) = c * t - (1-ε) := by
        dsimp only [c]
        field_simp [hr.ne']
      rw [hid] at hh
      dsimp only [vhat]
      nlinarith only [hh]
    · exact mul_nonpos_of_nonneg_of_nonpos hc.le (sub_nonpos.mpr hv.1.2)
    · change t + vhat / c ∈ D.carrier
      simpa only [hback] using hv.2
  have hsv : t - r ^ 2 < v := by
    nlinarith only [hv.1.1, mul_pos hε (sq_pos_of_pos hr)]
  have hh := hbound vhat hvhat x (hball.symm ▸ hx)
  change -ε ≤ pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) (c * (v-t)) x at hh
  rw [hentropy v hsv hv.1.2 x] at hh
  exact hh

/-- A dimension-dependent terminal entropy threshold for raw positive-
dimensional Ricci geometry with an explicit original-slice scalar bound.
The single original-domain canonical kernel precedes all target pairs. -/
theorem exists_canonical_original_nash_threshold_of_scalar_lower_bound
    (n : ℕ) (hn : 0 < n) (κ ε : ℝ)
    (hκ : 0 ≤ κ) (hε : 0 < ε) (hεone : ε ≤ 1) :
    letI : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
      ⟨by simpa using (show n ≠ 0 by omega)⟩
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
        [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (D : RealTimeInterval)
        (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D)
        (hinterval : OrdConnected D.carrier),
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier),
          let K := intervalHeatKernel S.base.metric hinterval hflow.metric_local_extension
          ∀ (p : M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            (∀ y, -κ * (r ^ 2)⁻¹ ≤ metricScalarAt (S.base.metric (t-r^2)) y) →
            -δ ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t p →
            ∀ v ∈ Icc (t - (1-ε) * r ^ 2) t ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p (ε⁻¹ * r),
                -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) v x := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (show n ≠ 0 by omega)⟩
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_original_nash_threshold_of_scalar_lower_bound.{u, 0}
      (E := EuclideanSpace ℝ (Fin n)) κ ε hκ hε hεone
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ D S hinterval hflow K p t r hr hwindow hscalar hN
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hgap hwindow
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D :=
    { M := M, basepoint := p, S := S, isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  exact hbound D F hinterval hflow p t r hr hwindow hscalar hN

end RicciFlow.Bamler.Regularity
