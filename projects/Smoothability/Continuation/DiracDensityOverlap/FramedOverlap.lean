import Continuation.DiracDensityOverlap.EulerUniqueness
import Continuation.DiracDensityOverlap.FramedDensityRegularity
import Continuation.DiracRadialDensity.FramedRadial
import Continuation.DiracNormalPhase.FramedLog

/-! The normalized density is independent of its original orthonormal frame coordinates. -/

noncomputable section

open Bundle Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M}

omit [I.Boundaryless] [T2Space M] in
private theorem density_ray_data (c : s.SmoothFrameLiftCover) (a x : M) (ρ : ℝ)
    (χ : OpenPartialHomeomorph (M × E4) (M × M))
    (hx : x ∈ c.cover a)
    (hs : χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ))
    (hpos : ∀ p ∈ χ.source, 0 < framedExponentialDensity c a p)
    (hJ : ContMDiffOn (I.prod 𝓘(ℝ, E4)) 𝓘(ℝ, ℝ) ∞
      (framedExponentialDensity c a) χ.source)
    (hcenter : framedExponentialDensity c a (x, 0) = 1)
    (v : E4) (hv : v ∈ Metric.ball 0 (8 * ρ)) :
    let f := fun t : ℝ => framedExponentialDensity c a (x, t • v)
    ContinuousOn f (Icc 0 1) ∧ DifferentiableOn ℝ f (Ioo 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < f t) ∧ f 0 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        t * deriv f t =
          fderiv ℝ (fun w => framedExponentialDensity c a (x, w)) (t • v) (t • v) := by
  let f := fun t : ℝ => framedExponentialDensity c a (x, t • v)
  have hz : (0 : E4) ∈ Metric.ball 0 (8 * ρ) := by
    exact Metric.mem_ball_self ((norm_nonneg v).trans_lt (by simpa using hv))
  have htv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • v ∈ Metric.ball 0 (8 * ρ) :=
    (convex_ball (0 : E4) (8 * ρ)).smul_mem_of_zero_mem hz hv ht
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (x, t • v) ∈ χ.source := by
    rw [hs]
    exact ⟨hx, htv t ht⟩
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f
        (fderiv ℝ (fun w => framedExponentialDensity c a (x, w)) (t • v) v) t := by
    have hd : DifferentiableAt ℝ (fun w => framedExponentialDensity c a (x, w))
        (t • v) :=
      (((hJ.contMDiffAt (χ.open_source.mem_nhds (hp t ht))).comp (t • v)
        (contMDiffAt_const.prodMk contMDiffAt_id)).contDiffAt).differentiableAt (by simp)
    have hline : HasDerivAt (fun r : ℝ => r • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    simpa only [f, Function.comp_apply] using! hd.hasFDerivAt.comp_hasDerivAt t hline
  refine ⟨fun t ht => (hder t ht).continuousAt.continuousWithinAt,
    fun t ht => (hder t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt,
    fun t ht => hpos _ (hp t ht), ?_, ?_⟩
  · simpa only [f, zero_smul] using hcenter
  · intro t ht
    rw [(hder t ht).deriv, map_smul, smul_eq_mul]

/-- The normalized densities in any two original smooth frame covers agree when their
normal coordinates represent the same endpoint of the original exponential map. -/
theorem framedExponentialDensity_eq_of_exp_eq (c d : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a b x : M) (ρ : ℝ) (χ ψ : OpenPartialHomeomorph (M × E4) (M × M)),
      x ∈ c.cover a → x ∈ d.cover b →
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      ψ.source = (d.cover b : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ p, ψ p = (p.1, riemannianExp I M p.1
        (((metricCoframe d b p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source →
      ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target →
      ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ ψ ψ.source →
      ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ ψ.symm ψ.target →
      IsNormalDomain I M x (Metric.ball 0 (8 * ρ)) →
      ∀ v ∈ Metric.ball 0 (8 * ρ), ∀ w ∈ Metric.ball 0 (8 * ρ),
        riemannianExp I M x (((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm v) =
          riemannianExp I M x (((metricCoframe d b x).toContinuousLinearEquiv s.metric).symm w) →
        framedExponentialDensity c a (x, v) = framedExponentialDensity d b (x, w) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a b x ρ χ ψ hx hy hsχ hsψ hfχ hfψ hχ hχi hψ hψi hn v hv w hw hexp
  have hρ : 0 < ρ := by
    have hp : 0 < 8 * ρ := (norm_nonneg v).trans_lt (by simpa using hv)
    linarith
  have hJχ := contMDiffOn_framedExponentialDensity c a hρ χ hsχ hfχ hχ hχi
  have hJψ := contMDiffOn_framedExponentialDensity d b hρ ψ hsψ hfψ hψ hψi
  obtain ⟨hfc, hfd, -, hf0, hfe⟩ := density_ray_data c a x ρ χ hx hsχ
    (fun p hp => framedExponentialDensity_pos c a hρ χ hsχ hfχ hχ hχi hp)
    hJχ (framedExponentialDensity_center c a hρ χ hsχ hfχ hχ hχi hx) v hv
  obtain ⟨hgc, hgd, hgp, hg0, hge⟩ := density_ray_data d b x ρ ψ hy hsψ
    (fun p hp => framedExponentialDensity_pos d b hρ ψ hsψ hfψ hψ hψi hp)
    hJψ (framedExponentialDensity_center d b hρ ψ hsψ hfψ hψ hψi hy) w hw
  let L := ((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm
  let K := ((metricCoframe d b x).toContinuousLinearEquiv s.metric).symm
  have hv' : L v ∈ Metric.ball 0 (8 * ρ) := by
    simpa only [L, Metric.mem_ball, dist_zero_right, norm_metricCoframe_symm] using hv
  have hw' : K w ∈ Metric.ball 0 (8 * ρ) := by
    simpa only [K, Metric.mem_ball, dist_zero_right, norm_metricCoframe_symm] using hw
  have hvec : L v = K w := by
    calc
      L v = riemannianLog I M x (Metric.ball 0 (8 * ρ)) (riemannianExp I M x (L v)) :=
        (hn.riemannianLog_riemannianExp hv').symm
      _ = riemannianLog I M x (Metric.ball 0 (8 * ρ)) (riemannianExp I M x (K w)) :=
        congrArg _ hexp
      _ = K w := hn.riemannianLog_riemannianExp hw'
  have htv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • v ∈ Metric.ball 0 (8 * ρ) :=
    (convex_ball (0 : E4) (8 * ρ)).smul_mem_of_zero_mem
      (Metric.mem_ball_self (by positivity)) hv ht
  have htw (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t • w ∈ Metric.ball 0 (8 * ρ) :=
    (convex_ball (0 : E4) (8 * ρ)).smul_mem_of_zero_mem
      (Metric.mem_ball_self (by positivity)) hw ht
  let A := fun t : ℝ =>
    laplaceBeltrami I (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
      (riemannianExp I M x (t • L v)) - 4
  have heq := eqOn_Icc_of_mul_deriv_eq hfc hgc hfd hgd
    (fun t ht => (hgp t ht).ne') (c := A) ?_ ?_ (hf0.trans hg0.symm)
  · simpa only [one_smul] using heq (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  · intro t ht
    rw [hfe t ⟨ht.1.le, ht.2.le⟩]
    simpa only [A, L, map_smul] using
      fderiv_framedExponentialDensity_radial c a x ρ χ hx hsχ hfχ hχ hχi hn
        (t • v) (htv t ⟨ht.1.le, ht.2.le⟩)
  · intro t ht
    rw [hge t ⟨ht.1.le, ht.2.le⟩]
    have h := fderiv_framedExponentialDensity_radial d b x ρ ψ hy hsψ hfψ hψ hψi hn
      (t • w) (htw t ⟨ht.1.le, ht.2.le⟩)
    change _ = (laplaceBeltrami I (normalPhase (I := I) x (Metric.ball 0 (8 * ρ)))
      (riemannianExp I M x (K (t • w))) - 4) * _ at h
    simpa only [A, map_smul, hvec] using h

/-- The original normalized densities agree on the overlap of the actual inverse charts,
also when the charts come from different smooth frame covers of the same Spin lift. -/
theorem framedExponentialDensity_eq_on_overlap (c d : s.SmoothFrameLiftCover) :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a b : M) (ρ : ℝ) (χ ψ : OpenPartialHomeomorph (M × E4) (M × M)),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      ψ.source = (d.cover b : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      (∀ p, ψ p = (p.1, riemannianExp I M p.1
        (((metricCoframe d b p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source →
      ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target →
      ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ ψ ψ.source →
      ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ ψ.symm ψ.target →
      ∀ q ∈ χ.target ∩ ψ.target,
        IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ)) →
        framedExponentialDensity c a (χ.symm q) = framedExponentialDensity d b (ψ.symm q) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a b ρ χ ψ hsχ hsψ hfχ hfψ hχ hχi hψ hψi q hq hn
  have hbχ : (χ.symm q).1 = q.1 := by
    have h := congrArg Prod.fst (χ.right_inv hq.1)
    rwa [hfχ] at h
  have hbψ : (ψ.symm q).1 = q.1 := by
    have h := congrArg Prod.fst (ψ.right_inv hq.2)
    rwa [hfψ] at h
  have hpχ : χ.symm q ∈ χ.source := χ.symm.map_source hq.1
  have hpψ : ψ.symm q ∈ ψ.source := ψ.symm.map_source hq.2
  rw [hsχ] at hpχ
  rw [hsψ] at hpψ
  have hx : q.1 ∈ c.cover a := hbχ ▸ hpχ.1
  have hy : q.1 ∈ d.cover b := hbψ ▸ hpψ.1
  have hiχ : χ.symm q = (q.1, (χ.symm q).2) := Prod.ext hbχ rfl
  have hiψ : ψ.symm q = (q.1, (ψ.symm q).2) := Prod.ext hbψ rfl
  have heχ : riemannianExp I M q.1
      (((metricCoframe c a q.1).toContinuousLinearEquiv s.metric).symm (χ.symm q).2) =
      q.2 := by
    have h := χ.right_inv hq.1
    rw [hiχ, hfχ] at h
    exact congrArg Prod.snd h
  have heψ : riemannianExp I M q.1
      (((metricCoframe d b q.1).toContinuousLinearEquiv s.metric).symm (ψ.symm q).2) =
      q.2 := by
    have h := ψ.right_inv hq.2
    rw [hiψ, hfψ] at h
    exact congrArg Prod.snd h
  have heq := framedExponentialDensity_eq_of_exp_eq c d a b q.1 ρ χ ψ hx hy
    hsχ hsψ hfχ hfψ hχ hχi hψ hψi hn (χ.symm q).2 hpχ.2 (ψ.symm q).2 hpψ.2
    (heχ.trans heψ.symm)
  simpa only [← hiχ, ← hiψ] using heq

end Smoothability.SpinSpinCCompatibility
