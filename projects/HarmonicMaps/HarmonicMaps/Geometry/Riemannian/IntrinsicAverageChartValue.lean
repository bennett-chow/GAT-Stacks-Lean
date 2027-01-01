/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.ExponentialAverage
import Mathlib.Topology.Algebra.Support

/-! # The full intrinsic average in a retained normal chart

The raw logarithm window may be larger than the supplied analysis chart.
The same full V, Q and coordinate map have the exact value at zero. Only
closed-active endpoints need target membership or norm bounds. No endpoint
regularity is used here; derivative localization remains separate.
Source: Chow--Jiang--Naber, Chapter6, retained_average_origin, V190.
-/

noncomputable section

open Bundle Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

open Exponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The literal coordinate map of the full intrinsic average has at zero the
full coordinate average, in the same supplied chart of radius `r ≤ R`.
Inactive endpoint maps need no regularity, chart membership, or norm bound. -/
theorem finite_log_average_chart_value_of_tsupport
    (g : SmoothRiemannianMetric I M) (q : M) {U : Set M} {R r ell : ℝ}
    (ΦD : PartialDiffeomorph I.tangent (I.prod I) (TangentBundle I M) (M × M) ∞)
    (hDsource : ΦD.source =
      {v | v.proj ∈ U ∧ Real.sqrt (g.inner v.proj v.snd v.snd) < R})
    (hDforward : ∀ v ∈ ΦD.source,
      ΦD v = (v.proj, expMap (I := I) g v.proj v.snd))
    (L : (x : M) → M → TangentSpace I x)
    (htotal : ∀ b ∈ ΦD.target,
      (⟨b.1, L b.1 b.2⟩ : TangentBundle I M) = ΦD.symm b)
    (hq : q ∈ U)
    (Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞)
    (hsrc : Ψ.source = Metric.ball (0 : E) r) (hrR : r ≤ R)
    (hΨ : EqOn Ψ (framedExpMap g q) Ψ.source)
    (hell : 0 ≤ ell) (hellr : ell < r)
    {ι : Type*} (s : Finset ι) (φ : ι → M → ℝ) (P : ι → M → M)
    (hφ : ∀ i ∈ s, q ∈ tsupport (φ i) → 0 ≤ φ i q)
    (hsum : ∑ i ∈ s, φ i q ≤ 1)
    (hP : ∀ i ∈ s, q ∈ tsupport (φ i) → P i q ∈ Ψ.target)
    (hbound : ∀ i ∈ s, q ∈ tsupport (φ i) → ‖Ψ.symm (P i q)‖ ≤ ell) :
    let ybar : E := ∑ i ∈ s, φ i q • Ψ.symm (P i q)
    let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
    let Q : M → M := fun x => expMap (I := I) g x (V x)
    let S : E → E := fun z => Ψ.symm (Q (Ψ z))
    Ψ 0 = q ∧ ‖ybar‖ ≤ ell ∧ ybar ∈ Ψ.source ∧
      V q = normalFrame g q ybar ∧ V q ∈ expDomain g q ∧
      Q q = Ψ ybar ∧ Q q ∈ Ψ.target ∧ Ψ.symm (Q q) = ybar ∧
      S 0 = ybar ∧ (⟨q, V q⟩ : TangentBundle I M) ∈ ΦD.source ∧
      (q, Q q) ∈ ΦD.target ∧ L q (Q q) = V q ∧
      riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell ∧
      (riemannianEDistOf g q (Q q)).toReal ≤ ell := by
  classical
  let J := s.filter (fun i => q ∈ tsupport (φ i))
  let ybar : E := ∑ i ∈ s, φ i q • Ψ.symm (P i q)
  let V : (x : M) → TangentSpace I x := fun x => ∑ i ∈ s, φ i x • L x (P i x)
  let Q : M → M := fun x => expMap (I := I) g x (V x)
  let S : E → E := fun z => Ψ.symm (Q (Ψ z))
  have hzero (i : ι) (hi : i ∈ s) (hnot : i ∉ J) : φ i q = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hqi
    exact hnot (Finset.mem_filter.mpr ⟨hi, hqi⟩)
  have hsumJ : ∑ i ∈ J, φ i q ≤ 1 := by
    have heq : (∑ i ∈ J, φ i q) = ∑ i ∈ s, φ i q :=
      Finset.sum_subset (Finset.filter_subset _ s) hzero
    exact heq.trans_le hsum
  have hybar : (∑ i ∈ J, φ i q • Ψ.symm (P i q)) = ybar := by
    apply Finset.sum_subset (Finset.filter_subset _ s)
    intro i hi hnot
    rw [hzero i hi hnot, zero_smul]
  have hidentify (i : ι) (hi : i ∈ J) :
      L q (P i q) = normalFrame g q (Ψ.symm (P i q)) :=
    log_eqOn_normalFrame_symm_of_raw_normal_window
      g q ΦD hDsource hDforward L htotal hq Ψ hsrc hrR hΨ
        (hP i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  have hVeq : V q = ∑ i ∈ J, φ i q • normalFrame g q (Ψ.symm (P i q)) := by
    calc
      V q = ∑ i ∈ J, φ i q • L q (P i q) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ s)
        intro i hi hnot
        rw [hzero i hi hnot, zero_smul]
      _ = _ := Finset.sum_congr rfl fun i hi => by rw [hidentify i hi]
  obtain ⟨_, hbarJ, hsrcJ, hframeJ, hdomJ, hQJ, _, hInvJ, hdJ, hdrJ⟩ :=
    finite_weighted_exp_average_in_framed_chart g q Ψ hsrc hΨ hell hellr
      J (fun i => φ i q) (fun i => P i q)
      (fun i hi => hφ i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      hsumJ
      (fun i hi => hP i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
      (fun i hi => hbound i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)
  have hbar : ‖ybar‖ ≤ ell := by rw [← hybar]; exact hbarJ
  have hbsource : ybar ∈ Ψ.source := by rw [← hybar]; exact hsrcJ
  have hframe : V q = normalFrame g q ybar :=
    hVeq.trans (hframeJ.trans (congrArg (normalFrame g q) hybar))
  have hdom : V q ∈ expDomain g q := hVeq.symm ▸ hdomJ
  have hQeq : Q q = expMap g q
      (∑ i ∈ J, φ i q • normalFrame g q (Ψ.symm (P i q))) :=
    congrArg (expMap g q) hVeq
  have hQimage : Q q = Ψ ybar := hQeq.trans (hQJ.trans (congrArg Ψ hybar))
  have hQtgt : Q q ∈ Ψ.target := hQimage.symm ▸ Ψ.map_source hbsource
  have hQinverse : Ψ.symm (Q q) = ybar :=
    (congrArg Ψ.symm hQeq).trans (hInvJ.trans hybar)
  have hΨ0 : Ψ 0 = q := by
    have hz : (0 : E) ∈ Ψ.source := by
      rw [hsrc]
      simpa using hell.trans_lt hellr
    exact (hΨ hz).trans (by simp only [framedExpMap_apply, map_zero, expMap_zero])
  have hS0 : S 0 = ybar := by
    change Ψ.symm (Q (Ψ 0)) = ybar
    rw [hΨ0]
    exact hQinverse
  have hVsource : (⟨q, V q⟩ : TangentBundle I M) ∈ ΦD.source := by
    rw [hDsource]
    refine ⟨hq, ?_⟩
    rw [hframe, normalFrame_sqrt]
    exact hbar.trans_lt (hellr.trans_le hrR)
  have hDQtgt : (q, Q q) ∈ ΦD.target := by
    have hf : ΦD (⟨q, V q⟩ : TangentBundle I M) = (q, Q q) := hDforward _ hVsource
    exact hf ▸ ΦD.map_source hVsource
  have hlogQ : L q (Q q) = V q := by
    rw [log_eqOn_normalFrame_symm_of_raw_normal_window
      g q ΦD hDsource hDforward L htotal hq Ψ hsrc hrR hΨ hQtgt]
    change normalFrame g q (Ψ.symm (Q q)) = V q
    rw [hQinverse]
    exact hframe.symm
  have hd : riemannianEDistOf g q (Q q) ≤ ENNReal.ofReal ell := by
    rw [hQeq]
    exact hdJ
  have hdr : (riemannianEDistOf g q (Q q)).toReal ≤ ell := by
    rw [hQeq]
    exact hdrJ
  exact ⟨hΨ0, hbar, hbsource, hframe, hdom, hQimage, hQtgt, hQinverse,
    hS0, hVsource, hDQtgt, hlogQ, hd, hdr⟩

end DifferentialGeometry.Geometry.Riemannian.NormalCoordinates

end
