/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.PreterminalNashConvergence
import RicciFlow.Geometry.Compactness.Pointed.ParabolicSource
import RicciFlow.Analysis.Heat.Evolving.IntervalKernelScaling
import RicciFlow.Bamler.Entropy.NashScaling
import RicciFlow.Geometry.Flow.RicciFlow.IntervalSolution
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Quantitative original-reference entropy on buffered preterminal cylinders

For dimension at least two, a positive basepoint entropy threshold controls
original-reference Nash entropy on a closed terminal spatial ball and a closed
time window strictly between the original reference and terminal time. The
threshold precedes all geometry, poles and scales. Both buffers are fixed
before the threshold is chosen; no terminal limit or corrected source contract
is inferred. This is a buffered partial conclusion of Bamler I Theorem 10.3.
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

/-- A normalized threshold with fixed positive initial and terminal buffers.
The same original full kernel and reference -1 occur at all targets. -/
theorem exists_normalized_original_preterminal_nash_threshold
    (hn : 2 ≤ Module.finrank ℝ E) (A θ b ε : ℝ)
    (hA : 0 ≤ A) (hθ : 0 < θ) (hθb : θ ≤ b) (hb : b < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
        [CompactSpace F.M] [ConnectedSpace F.M]
        (hinterval : OrdConnected D.carrier),
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
          let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
          Icc (-1 : ℝ) 0 ⊆ D.carrier →
          -δ ≤ pointedNashEntropy F.S.base.metric K (-1) 0 F.basepoint →
          ∀ v ∈ Icc (-(1-θ)) (-(1-b)) ∩ D.carrier,
            ∀ x ∈ riemannianClosedBallOf (F.S.base.metric 0) F.basepoint A,
              -ε ≤ pointedNashEntropy F.S.base.metric K (-1) v x := by
  classical
  by_contra h
  dsimp only at h
  push Not at h
  have hcounter (i : ℕ) := h (1 / ((i : ℝ) + 1)) (by positivity)
  choose D F hcompact hconn hinterval hflow hwindow hN v hv x hx hbad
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
  have hpast := eventually_original_nash_small_on_preterminal_cylinder
    hn X S (fun _ => inferInstance) (fun _ => inferInstance) ordConnected_Icc
    (by change interior (Icc (-1 : ℝ) 0) ⊆ Ioo (-1 : ℝ) 0; rw [interior_Icc])
    hflowPast (by norm_num : (-1 : ℝ) < 0) (fun _ h => h) (fun _ => rfl) hNpast
    A (-(1-θ)) (-(1-b)) hA (by linarith) (by linarith) (by linarith) ε hε
  obtain ⟨i, hi⟩ := hpast.exists
  have hvi : -1 < v i := by linarith [(hv i).1.1]
  have hh := hi (v i) (hv i).1 (x i) (hx i)
  change |pointedNashEntropy (S i).base.metric (Kpast i) (-1) (v i) (x i)| < ε at hh
  rw [hNeq i (v i) ⟨hvi.le, by linarith [(hv i).1.2]⟩ hvi (x i)] at hh
  exact (not_lt_of_ge (abs_lt.mp hh).1.le) (hbad i)

/-- A physical threshold chosen before every geometry, pole, terminal time
and positive scale. Entropy is invariant under the actual parabolic scaling;
the original reference is t-r² and both target time faces remain included. -/
theorem exists_original_preterminal_nash_threshold
    (hn : 2 ≤ Module.finrank ℝ E) (A θ b ε : ℝ)
    (hA : 0 ≤ A) (hθ : 0 < θ) (hθb : θ ≤ b) (hb : b < 1) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uE} 𝓘(ℝ, E) D)
        [CompactSpace F.M] [ConnectedSpace F.M]
        (hinterval : OrdConnected D.carrier),
        ∀ (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier),
          let K := intervalHeatKernel F.S.base.metric hinterval hflow.metric_local_extension
          ∀ (p : F.M) (t r : ℝ), 0 < r →
            Icc (t - r ^ 2) t ⊆ D.carrier →
            -δ ≤ pointedNashEntropy F.S.base.metric K (t - r ^ 2) t p →
            ∀ v ∈ Icc (t - (1-θ) * r ^ 2) (t - (1-b) * r ^ 2) ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (F.S.base.metric t) p (A * r),
                -ε ≤ pointedNashEntropy F.S.base.metric K (t - r ^ 2) v x := by
  obtain ⟨δ, hδ, hnormalized⟩ :=
    exists_normalized_original_preterminal_nash_threshold.{u, uE}
      (E := E) hn A θ b ε hA hθ hθb hb hε
  refine ⟨δ, hδ, ?_⟩
  intro D F _ _ hinterval hflow K p t r hr hwindow hN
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
  have hbound := hnormalized Dhat Fhat hintervalhat hflowhat hwindowhat
    (hentropy_base.symm ▸ hN)
  have hsqrt : Real.sqrt c = r⁻¹ := by
    dsimp only [c]
    rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have hball : riemannianClosedBallOf (Fhat.S.base.metric 0) Fhat.basepoint A =
      riemannianClosedBallOf (F.S.base.metric t) p (A * r) := by
    have hrad : Real.sqrt c * (A * r) = A := by
      rw [hsqrt]
      field_simp [hr.ne']
    change riemannianClosedBallOf (scaleMetric c hc (F.S.base.metric (t + 0 / c)))
      p A = _
    simpa only [zero_div, add_zero, hrad] using
      riemannianClosedBallOf_scaleMetric c hc (F.S.base.metric t) p (A * r)
  intro v hv x hx
  let vhat := c * (v-t)
  have hback : t + vhat / c = v := by
    dsimp only [vhat]
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hvhat : vhat ∈ Icc (-(1-θ)) (-(1-b)) ∩ Dhat.carrier := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hh := mul_le_mul_of_nonneg_left hv.1.1 hc.le
      have hid : c * (t - (1-θ) * r ^ 2) = c * t - (1-θ) := by
        dsimp only [c]
        field_simp [hr.ne']
      rw [hid] at hh
      dsimp only [vhat]
      nlinarith only [hh]
    · have hh := mul_le_mul_of_nonneg_left hv.1.2 hc.le
      have hid : c * (t - (1-b) * r ^ 2) = c * t - (1-b) := by
        dsimp only [c]
        field_simp [hr.ne']
      rw [hid] at hh
      dsimp only [vhat]
      nlinarith only [hh]
    · change t + vhat / c ∈ D.carrier
      simpa only [hback] using hv.2
  have hsv : t - r ^ 2 < v := by
    nlinarith only [hv.1.1, mul_pos hθ (sq_pos_of_pos hr)]
  have hh := hbound vhat hvhat x (hball.symm ▸ hx)
  change -ε ≤ pointedNashEntropy Fhat.S.base.metric Kcanonical (-1) (c * (v-t)) x at hh
  have hvt : v ≤ t := by nlinarith [hv.1.2, mul_nonneg (sub_nonneg.mpr hb.le) (sq_nonneg r)]
  rw [hentropy v hsv hvt x] at hh
  exact hh

/-- The dimensional threshold for raw compact connected n-dimensional
sources, n>=2. Actual Ricci geometry produces the solution contract and the
single original-domain canonical kernel before every target pole and scale. -/
theorem exists_canonical_original_preterminal_nash_threshold
    (n : ℕ) (hn : 2 ≤ n) (A θ b ε : ℝ)
    (hA : 0 ≤ A) (hθ : 0 < θ) (hθb : θ ≤ b) (hb : b < 1) (hε : 0 < ε) :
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
            -δ ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) t p →
            ∀ v ∈ Icc (t - (1-θ) * r ^ 2) (t - (1-b) * r ^ 2) ∩ D.carrier,
              ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p (A * r),
                -ε ≤ pointedNashEntropy S.base.metric K (t - r ^ 2) v x := by
  let : NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨by simpa using (show n ≠ 0 by omega)⟩
  obtain ⟨δ, hδ, hbound⟩ :=
    exists_original_preterminal_nash_threshold.{u, 0}
      (E := EuclideanSpace ℝ (Fin n)) (by simpa using hn) A θ b ε hA hθ hθb hb hε
  refine ⟨δ, hδ, ?_⟩
  intro M _ _ _ _ _ _ D S hinterval hflow K p t r hr hwindow hN
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have hS : IsSolutionOn S := hflow.isSolutionOn_of_ordConnected hinterval hgap hwindow
  let F : PointedFlowData.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) D :=
    { M := M, basepoint := p, S := S, isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  exact hbound D F hinterval hflow p t r hr hwindow hN

end RicciFlow.Bamler.Regularity
