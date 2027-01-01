/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.CurrentBallKernelLocation
import RicciFlow.Bamler.Transport.IntervalContainment
import RicciFlow.Analysis.Heat.Evolving.TransportContinuity
import RicciFlow.Analysis.Heat.Evolving.WassersteinInterval
import RicciFlow.Geometry.Metric.WassersteinMoments
import Mathlib.Topology.Order.IntermediateValue

/-!
# Original super-Ricci comparison under the transport-neighborhood Ricci cap

The current-ball cutoff bounds worldline transport without a fixed-terminal
ball assumption. A first crossing on each admitted finite time segment gives
Bamler's Corollary9.6(a), transport-curvature-cap alternative, on the ORIGINAL
time domain with the SAME kernel and source measure. Both time directions,
all admitted faces and singleton intervals are included.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology ContDiff

universe u v w
namespace RicciFlow.Bamler.Transport

/-- One continuous threshold chosen before all geometry, poles and scales. -/
def transportCapComparisonThreshold (n : ℕ) (α A k Tm Tp : ℝ) : ℝ :=
  A + currentBallKernelLocationConstant n α k (1 + Tm + Tp) + α + 2

/-- The SAME numerical threshold is jointly continuous on positive spatial ratios. -/
theorem continuousOn_transportCapComparisonThreshold (n : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      transportCapComparisonThreshold n p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      {p | 0 < p.1} := by
  have hC := (continuousOn_currentBallKernelLocationConstant n).comp
    (f := fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      (p.1, p.2.2.1, 1 + p.2.2.2.1 + p.2.2.2.2))
    (by fun_prop) (fun p hp => hp)
  exact ((continuous_snd.fst.continuousOn.add hC).add
    continuous_fst.continuousOn).add continuousOn_const

private theorem threshold_one_lt (n : ℕ) {α A k Tm Tp : ℝ}
    (hα : 0 < α) (hαA : α ≤ A) :
    1 < transportCapComparisonThreshold n α A k Tm Tp := by
  have hC := currentBallKernelLocationConstant_pos n (k := k) (U := 1+Tm+Tp) hα
  unfold transportCapComparisonThreshold
  linarith

private theorem exists_first_crossing_unit {f : ℝ → ℝ} {L : ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (h0 : f 0 < L) (h1 : L ≤ f 1) :
    ∃ θ ∈ Icc (0 : ℝ) 1, f θ = L ∧ ∀ z ∈ Icc 0 θ, f z ≤ L := by
  have hne : (Icc (0 : ℝ) 1 ∩ f ⁻¹' {L}).Nonempty := by
    obtain ⟨z, hz, hzf⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
      hf (show L ∈ Icc (f 0) (f 1) from ⟨h0.le,h1⟩)
    exact ⟨z,hz,hzf⟩
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ∩ f ⁻¹' {L}) :=
    isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨θ, hθ, hleast⟩ := hcompact.exists_isLeast hne
  refine ⟨θ,hθ.1,hθ.2,?_⟩
  intro z hz
  by_contra hnot
  have hzL : L < f z := lt_of_not_ge hnot
  obtain ⟨y, hy, hyf⟩ := intermediate_value_Icc hz.1
    (hf.mono (Icc_subset_Icc le_rfl (hz.2.trans hθ.1.2)))
    (show L ∈ Icc (f 0) (f z) from ⟨h0.le,hzL.le⟩)
  have hθy : θ ≤ y := hleast ⟨⟨hy.1,hy.2.trans (hz.2.trans hθ.1.2)⟩,hyf⟩
  have he : z = θ := le_antisymm hz.2 (hθy.trans hy.2)
  rw [he,hθ.2] at hzL
  exact (lt_irrefl L) hzL

section Closed
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private theorem closed_transport_cap_comparison
    {g : ℝ → SmoothRiemannianMetric I M} {kernel : KernelFunction M}
    {s b r α A k Tm Tp A' : ℝ}
    (hkernel : IsEvolvingHeatKernel g s b kernel)
    (hg : MetricFamilyLocallySmoothOn g s b)
    (hSR : ∀ t ∈ Ioo s b, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun q => (g q).inner x v v) t)
    (p q : SlabPoint M s b) (hs : s = p.2.1 - Tm * r ^ 2)
    (hr : 0 < r) (hα : 0 < α) (hk : 0 ≤ k)
    (hm : 0 ≤ Tm) (hp : 0 ≤ Tp)
    (hA' : transportCapComparisonThreshold (Module.finrank ℝ E) α A k Tm Tp ≤ A')
    (hRic : ∀ z ∈ transportNeighborhood g kernel hkernel p
        (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
      Real.sqrt (normSq0S (g z.2.1) z.1 2 (metricRicciAt (g z.2.1) z.1)) ≤ k / r ^ 2)
    (hq : q ∈ ordinaryNeighborhood g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2)) :
    q ∈ transportNeighborhood g kernel hkernel p
      (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  let U := 1 + Tm + Tp
  let C := currentBallKernelLocationConstant (Module.finrank ℝ E) α k U
  let L := A + C + 1
  have hC : 0 < C := currentBallKernelLocationConstant_pos _ hα
  have hU : 0 ≤ U := by dsimp only [U]; linarith
  have hmargin : L + α < A' := by
    change A + currentBallKernelLocationConstant (Module.finrank ℝ E) α k (1+Tm+Tp) +
      α + 2 ≤ A' at hA'
    dsimp only [L,C,U]
    linarith
  have hLA : L < A' := by linarith
  let μ := conjugateKernelProbability g kernel hkernel le_rfl p.2.2.1 p.2.2.2 p.1
  let ν := fun t y => forwardKernelProbabilityFamily g kernel hkernel le_rfl (t,y)
  let F := fun t => (riemannianWassersteinOne (g s) μ (ν t q.1)).toReal
  have hν (t : ℝ) (ht : t ∈ Icc s b) (y : M) :
      ν t y = conjugateKernelProbability g kernel hkernel le_rfl ht.1 ht.2 y :=
    dite_eq_left ht
  have hFc : ContinuousOn F (Icc s b) :=
    (hkernel.continuousOn_forwardKernelWassersteinOne le_rfl
      (p.2.2.1.trans p.2.2.2) μ).comp
      (f := fun t : ℝ => (t,q.1)) (by fun_prop) (fun t ht => ⟨ht,mem_univ _⟩)
  have hF0 : F p.2.1 < A*r := by
    have h := hkernel.wassersteinOne_conjugate_le hg le_rfl p.2.2.1 p.2.2.2
      (fun t ht => hSR t ⟨ht.1,ht.2.trans_le p.2.2.2⟩) p.1 q.1
    have hh := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) h
    change (riemannianWassersteinOne (g s) μ _).toReal ≤ _ at hh
    dsimp only [F]
    rw [hν p.2.1 p.2.2 q.1]
    exact hh.trans_lt hq.2.2
  have htarget : F q.2.1 < L*r := by
    by_contra hnot
    let t := fun z : ℝ => p.2.1 + z*(q.2.1-p.2.1)
    have ht0 : t 0 = p.2.1 := by dsimp only [t]; ring
    have ht1 : t 1 = q.2.1 := by dsimp only [t]; ring
    have htmem (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : t z ∈ Icc s b := by
      dsimp only [t]
      constructor
      · nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr p.2.2.1),
          mul_nonneg hz.1 (sub_nonneg.mpr q.2.2.1)]
      · nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr p.2.2.2),
          mul_nonneg hz.1 (sub_nonneg.mpr q.2.2.2)]
    have htime (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
        t z ∈ Icc s (p.2.1 + Tp*r^2) := by
      refine ⟨(htmem z hz).1,?_⟩
      dsimp only [t]
      nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (mul_nonneg hp (sq_nonneg r)),
        mul_nonneg hz.1 (sub_nonneg.mpr hq.2.1)]
    have hcomp : ContinuousOn (fun z => F (t z)) (Icc 0 1) :=
      hFc.comp (by fun_prop) htmem
    have hstart : F (t 0) < L*r := by
      rw [ht0]
      have hh : A*r < L*r := mul_lt_mul_of_pos_right (by dsimp only [L]; linarith) hr
      exact hF0.trans hh
    have hend : L*r ≤ F (t 1) := by rw [ht1]; exact le_of_not_gt hnot
    obtain ⟨θ,hθ,hcross,hbelow⟩ := exists_first_crossing_unit hcomp hstart hend
    let a := min p.2.1 (t θ)
    let c := max p.2.1 (t θ)
    have ha : s ≤ a := le_min p.2.2.1 (htmem θ hθ).1
    have hac : a ≤ c := min_le_max
    have hc : c ≤ b := max_le p.2.2.2 (htmem θ hθ).2
    have hcap : c-a ≤ U*r^2 := by
      have hcu : c ≤ p.2.1+Tp*r^2 := max_le
        (le_add_of_nonneg_right (mul_nonneg hp (sq_nonneg r))) (htime θ hθ).2
      have hh : c-a ≤ (Tm+Tp)*r^2 := by rw [hs] at ha; nlinarith
      exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp only [U]; linarith) (sq_nonneg r))
    have hRicc : ∀ v ∈ Icc a c, ∀ y : M,
        riemannianEDistOf (g v) q.1 y < ENNReal.ofReal (α*r) →
          Real.sqrt (normSq0S (g v) y 2 (metricRicciAt (g v) y)) ≤ k/r^2 := by
      intro v hv y hy
      have hvseg : v ∈ uIcc (t 0) (t θ) := by
        rw [ht0]
        exact hv
      have htcont : ContinuousOn t (uIcc (0 : ℝ) θ) := by fun_prop
      obtain ⟨z,hz,hzv⟩ := intermediate_value_uIcc htcont hvseg
      have hz' : z ∈ Icc (0 : ℝ) θ := by simpa only [uIcc_of_le hθ.1] using hz
      have hzunit : z ∈ Icc (0 : ℝ) 1 := ⟨hz'.1,hz'.2.trans hθ.2⟩
      have hvslab : v ∈ Icc s b := ⟨ha.trans hv.1,hv.2.trans hc⟩
      have hvtime : v ≤ p.2.1+Tp*r^2 := by rw [←hzv]; exact (htime z hzunit).2
      have hFv : F v ≤ L*r := by rw [←hzv]; exact hbelow z hz'
      let z' : SlabPoint M s b := ⟨y,v,hvslab⟩
      apply hRic z'
      refine ⟨hs.le,by simpa only [←hs] using p.2.2.1,
        by simpa only [←hs] using hvslab.1,hvtime,?_⟩
      have hspatial := hkernel.wassersteinOne_conjugate_le hg le_rfl hvslab.1 hvslab.2
        (fun w hw => hSR w ⟨hw.1,hw.2.trans_le hvslab.2⟩) q.1 y
      have hspatial' := ENNReal.toReal_mono (riemannianEDistOf_ne_top _ _ _) hspatial
      have htri := riemannianWassersteinOne_toReal_triangle (g s) μ (ν v q.1) (ν v y)
      rw [hν v hvslab q.1,hν v hvslab y] at htri
      have hFy : (riemannianWassersteinOne (g s) μ
          (conjugateKernelProbability g kernel hkernel le_rfl hvslab.1 hvslab.2 y)).toReal <
          A'*r := by
        have hdist := ENNReal.toReal_lt_of_lt_ofReal hy
        have hFr : (riemannianWassersteinOne (g s) μ
            (conjugateKernelProbability g kernel hkernel le_rfl hvslab.1 hvslab.2 q.1)).toReal ≤
            L*r := by
          simpa only [F,hν v hvslab q.1] using hFv
        nlinarith [mul_lt_mul_of_pos_right hmargin hr]
      simpa only [distanceAt,conjugateKernelDistance,←hs] using hFy
    have hmoment := kernel_worldline_moment_le_of_current_ball_ricci hkernel hg hSR
      ha hac hc hα hr hk hU hcap q.1 hRicc
    have hmono := hkernel.conjugateKernelDistance_mono hg le_rfl ha hac hc le_rfl
      (hac.trans hc) (fun v hv => hSR v ⟨hv.1,hv.2.trans_le (hac.trans hc)⟩) q.1 q.1
    have hmove : conjugateKernelDistance g kernel hkernel le_rfl
        (ha.trans hac) hc ha (hac.trans hc) q.1 q.1 ≤ C*r := by
      apply hmono.trans
      simpa only [conjugateKernelDistance,conjugateKernelProbability_self,C] using hmoment
    have hmove' : (riemannianWassersteinOne (g s) (ν p.2.1 q.1) (ν (t θ) q.1)).toReal ≤ C*r := by
      rw [hν p.2.1 p.2.2 q.1,hν (t θ) (htmem θ hθ) q.1]
      rcases le_total p.2.1 (t θ) with h | h
      · rw [riemannianWassersteinOne_comm (g s)]
        simpa only [a,c,min_eq_left h,max_eq_right h,conjugateKernelDistance] using hmove
      · simpa only [a,c,min_eq_right h,max_eq_left h,conjugateKernelDistance] using hmove
    have htri := riemannianWassersteinOne_toReal_triangle (g s) μ
      (ν p.2.1 q.1) (ν (t θ) q.1)
    change F (t θ) ≤ F p.2.1 + _ at htri
    have : F (t θ) < L*r := by dsimp only [L]; nlinarith
    exact (ne_of_lt this) hcross
  refine ⟨hs.le,by simpa only [←hs] using p.2.2.1,hq.1,hq.2.1,?_⟩
  have hFq : F q.2.1 = distanceAt g kernel hkernel p q hs.le
      (by simpa only [←hs] using p.2.2.1) hq.1 := by
    dsimp only [F]
    rw [hν q.2.1 q.2.2 q.1]
    simp only [distanceAt,conjugateKernelDistance,μ,←hs]
  rw [←hFq]
  exact htarget.trans (mul_lt_mul_of_pos_right hLA hr)

end Closed

/-- The original super-Ricci transport-cap alternative of Corollary9.6(a).
The universal continuous threshold precedes every geometric input. -/
theorem ordinary_subset_transport_on_of_transport_ricci :
  ∀ n : ℕ, 0 < n →
  ∀ α A k Tm Tp : ℝ, 0 < α → α ≤ A → 0 ≤ k → 0 ≤ Tm → 0 ≤ Tp →
  1 < transportCapComparisonThreshold n α A k Tm Tp ∧
  ∀ A' : ℝ, transportCapComparisonThreshold n α A k Tm Tp ≤ A' →
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] [PreconnectedSpace M],
    Module.finrank ℝ E = n →
  ∀ {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}, ∀ hJ : OrdConnected J,
    RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J →
    (∀ t ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun q => (g q).inner x v v) t) →
  ∀ (kernel : KernelFunction M) (hkernel : IsEvolvingHeatKernelOn g J kernel)
    (p : TimePoint M J) (r : ℝ), 0 < r → p.2.1 - Tm * r ^ 2 ∈ J →
    (∀ q ∈ transportNeighborhoodOn g kernel hkernel hJ p
        (A' * r) (Tm * r ^ 2) (Tp * r ^ 2),
      Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ k / r ^ 2) →
    ordinaryNeighborhoodOn g p (A * r) (Tm * r ^ 2) (Tp * r ^ 2) ⊆
      transportNeighborhoodOn g kernel hkernel hJ p
        (A' * r) (Tm * r ^ 2) (Tp * r ^ 2) := by
  intro n hn α A k Tm Tp hα hαA hk hm hp
  refine ⟨threshold_one_lt n hα hαA,?_⟩
  intro A' hA' E _ _ _ H _ I _ M _ _ _ _ _ _ hdim g J hJ hg hSR
    kernel hkernel p r hr hpast hRic q hq
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; exact Nat.ne_of_gt hn⟩
  have hAA : A < A' := by
    have hC := currentBallKernelLocationConstant_pos n (k := k) (U := 1+Tm+Tp) hα
    unfold transportCapComparisonThreshold at hA'
    linarith
  have hsp : p.2.1-Tm*r^2 ≤ p.2.1 := sub_le_self _ (mul_nonneg hm (sq_nonneg r))
  let a := p.2.1-Tm*r^2
  let b := max p.2.1 q.2.1
  have hab : a ≤ b := hsp.trans (le_max_left _ _)
  rcases hab.eq_or_lt with heq | hlt
  · have hpa : p.2.1 = a := le_antisymm ((le_max_left _ _).trans heq.ge) hsp
    have hqa : q.2.1 = a := le_antisymm ((le_max_right _ _).trans heq.ge) hq.1
    have ht : q.2.1 = p.2.1 := hqa.trans hpa.symm
    have hsource : p.2.1-Tm*r^2 = p.2.1 := hpa.symm
    refine ⟨hpast,hsp,hq.1,hq.2.1,?_⟩
    have hd : distanceAtOn g kernel hkernel hJ p q p.2.2 le_rfl
        (le_of_eq ht.symm) < A'*r := by
      rw [distanceAtOn_same_time g kernel hkernel hJ p q ht]
      exact hq.2.2.trans (mul_lt_mul_of_pos_right hAA hr)
    simpa only [hsource] using hd
  · have hbJ : b ∈ J := by
      rcases le_total p.2.1 q.2.1 with h | h
      · simpa only [b,max_eq_right h] using q.2.2
      · simpa only [b,max_eq_left h] using p.2.2
    have hsub : Icc a b ⊆ J := hJ.out hpast hbJ
    have hkc : IsEvolvingHeatKernel g a b kernel := hkernel a b hlt hsub
    have hgc := metricFamilyLocallySmoothOn_of_locallySmoothOn hg hsub
    have hSRc (t : ℝ) (ht : t ∈ Ioo a b) (x : M) (v : TangentSpace I x) :
        -2*ricciTensor (g t) x v v ≤ deriv (fun s => (g s).inner x v v) t :=
      hSR t (mem_interior.mpr ⟨Ioo a b,Ioo_subset_Icc_self.trans hsub,isOpen_Ioo,ht⟩) x v
    let p' : SlabPoint M a b := ⟨p.1,p.2.1,hsp,le_max_left _ _⟩
    let q' : SlabPoint M a b := ⟨q.1,q.2.1,hq.1,le_max_right _ _⟩
    have hep : timePointEmbedding hsub p' = p := rfl
    have heq : timePointEmbedding hsub q' = q := rfl
    have hRic' : ∀ z ∈ transportNeighborhood g kernel hkc p'
        (A'*r) (Tm*r^2) (Tp*r^2),
        Real.sqrt (normSq0S (g z.2.1) z.1 2 (metricRicciAt (g z.2.1) z.1)) ≤ k/r^2 := by
      intro z hz
      apply hRic (timePointEmbedding hsub z)
      rw [←hep]
      exact (show z ∈ timePointEmbedding hsub ⁻¹' transportNeighborhoodOn g kernel hkernel hJ
        (timePointEmbedding hsub p') (A'*r) (Tm*r^2) (Tp*r^2) from
        (transportNeighborhoodOn_preimage g kernel hkernel hJ hsub hkc p'
          (A'*r) (Tm*r^2) (Tp*r^2) le_rfl).symm ▸ hz)
    have hout := closed_transport_cap_comparison hkc hgc hSRc p' q' rfl
      hr hα hk hm hp (by simpa only [hdim] using hA') hRic' hq
    have hout' : timePointEmbedding hsub q' ∈ transportNeighborhoodOn g kernel hkernel hJ
        (timePointEmbedding hsub p') (A'*r) (Tm*r^2) (Tp*r^2) :=
      (show q' ∈ timePointEmbedding hsub ⁻¹' transportNeighborhoodOn g kernel hkernel hJ
        (timePointEmbedding hsub p') (A'*r) (Tm*r^2) (Tp*r^2) from
        (transportNeighborhoodOn_preimage g kernel hkernel hJ hsub hkc p'
          (A'*r) (Tm*r^2) (Tp*r^2) le_rfl).symm ▸ hout)
    simpa only [hep,heq] using hout'

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- One original-domain canonical kernel is fixed before every source parameter,
pole and scale. Only the actual transport-neighborhood Ricci cap is assumed. -/
theorem canonical_ordinary_subset_transport_on_of_transport_ricci
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hn : 0 < Module.finrank ℝ E) (hJ : OrdConnected J)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J)
    (hSR : ∀ t ∈ interior J, ∀ x (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun q => (g q).inner x v v) t) :
    letI : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
    let kernel := intervalHeatKernel g hJ hg
    let hkernel := isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg
    ∀ α A k Tm Tp A' : ℝ, 0 < α → α ≤ A → 0 ≤ k → 0 ≤ Tm → 0 ≤ Tp →
      transportCapComparisonThreshold (Module.finrank ℝ E) α A k Tm Tp ≤ A' →
    ∀ (p : TimePoint M J) (r : ℝ), 0 < r → p.2.1-Tm*r^2 ∈ J →
      (∀ q ∈ transportNeighborhoodOn g kernel hkernel hJ p
          (A'*r) (Tm*r^2) (Tp*r^2),
        Real.sqrt (normSq0S (g q.2.1) q.1 2 (metricRicciAt (g q.2.1) q.1)) ≤ k/r^2) →
      ordinaryNeighborhoodOn g p (A*r) (Tm*r^2) (Tp*r^2) ⊆
        transportNeighborhoodOn g kernel hkernel hJ p (A'*r) (Tm*r^2) (Tp*r^2) := by
  let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt hn⟩
  dsimp only
  intro α A k Tm Tp A' hα hαA hk hm hp hA' p r hr hs hRic
  exact (ordinary_subset_transport_on_of_transport_ricci
    (Module.finrank ℝ E) hn α A k Tm Tp hα hαA hk hm hp).2 A' hA' rfl
    hJ hg hSR (intervalHeatKernel g hJ hg)
    (isEvolvingHeatKernelOn_intervalHeatKernel g hJ hg) p r hr hs hRic

end RicciFlow.Bamler.Transport
