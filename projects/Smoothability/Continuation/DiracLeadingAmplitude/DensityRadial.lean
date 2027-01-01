import Continuation.DiracLeadingAmplitude.RadialDifferential
import Continuation.DiracDensityOverlap.GlobalDensity
import Continuation.DiracRadialDensity.FramedRadial

/-! The intrinsic scalar density satisfies the original normal-phase transport equation. -/

noncomputable section

open Bundle Set IndexTheory.Index TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- Any scalar identified with the actual normalized density on an original chart target
obeys its radial equation. Regularity of that scalar is derived from the chart identity. -/
theorem mvfderiv_normal_density_radial_of_chart_eq :
    let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
    ∀ (a : M) (ρ : ℝ) (χ : OpenPartialHomeomorph (M × E4) (M × M)),
      χ.source = (c.cover a : Set M) ×ˢ Metric.ball 0 (8 * ρ) →
      (∀ p, χ p = (p.1, riemannianExp I M p.1
        (((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2))) →
      ContMDiffOn (I.prod 𝓘(ℝ, E4)) (I.prod I) ∞ χ χ.source →
      ContMDiffOn (I.prod I) (I.prod 𝓘(ℝ, E4)) ∞ χ.symm χ.target →
      ∀ J : M × M → ℝ,
        (∀ q ∈ χ.target, J q = framedExponentialDensity c a (χ.symm q)) →
        ∀ q ∈ χ.target, IsNormalDomain I M q.1 (Metric.ball 0 (8 * ρ)) →
          mvfderiv I (fun y => J (q.1, y)) q.2
              (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2) =
            (laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ))) q.2 - 4) *
              J q := by
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  dsimp only
  intro a ρ χ hs hf hχ hχi J hJ q hq hn
  have hb : (χ.symm q).1 = q.1 := by
    have h := congrArg Prod.fst (χ.right_inv hq)
    rwa [hf] at h
  have hi : χ.symm q = (q.1, (χ.symm q).2) := Prod.ext hb rfl
  have hp : χ.symm q ∈ χ.source := χ.symm.map_source hq
  rw [hs] at hp
  have hx : q.1 ∈ c.cover a := hb ▸ hp.1
  let v := (χ.symm q).2
  let L := ((metricCoframe c a q.1).toContinuousLinearEquiv s.metric).symm
  have hv : v ∈ Metric.ball 0 (8 * ρ) := hp.2
  have hρ : 0 < ρ := by
    have h : 0 < 8 * ρ := (norm_nonneg v).trans_lt (by simpa using hv)
    linarith
  have hJsm : ContMDiffOn (I.prod I) 𝓘(ℝ, ℝ) ∞ J χ.target :=
    ((contMDiffOn_framedExponentialDensity c a hρ χ hs hf hχ hχi).comp hχi
      (fun _ ht => χ.symm.map_source ht)).congr hJ
  have hJat : MDifferentiableAt (I.prod I) 𝓘(ℝ, ℝ) J q :=
    (hJsm.contMDiffAt (χ.open_target.mem_nhds hq)).mdifferentiableAt (by simp)
  have hsection : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun y => J (q.1, y)) q.2 :=
    hJat.comp q.2 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have hexp : riemannianExp I M q.1 (L v) = q.2 := by
    have h := χ.right_inv hq
    rw [hi, hf] at h
    exact congrArg Prod.snd h
  have hv' : L v ∈ Metric.ball 0 (8 * ρ) := by
    simpa only [L, Metric.mem_ball, dist_zero_right, norm_metricCoframe_symm] using hv
  have hident : (fun w => J (q.1, riemannianExp I M q.1 (L w))) =ᶠ[𝓝 v]
      (fun w => framedExponentialDensity c a (q.1, w)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hv] with w hw
    have hs' : (q.1, w) ∈ χ.source := by rw [hs]; exact ⟨hx, hw⟩
    have h := hJ (χ (q.1, w)) (χ.map_source hs')
    rw [χ.left_inv hs', hf] at h
    exact h
  have hd := mvfderiv_mgradient_normalPhase_eq_fderiv hn L.toContinuousLinearMap hv'
    (f := fun y => J (q.1, y)) (hexp.symm ▸ hsection)
  change mvfderiv I (fun y => J (q.1, y)) (riemannianExp I M q.1 (L v))
      (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
        (riemannianExp I M q.1 (L v))) =
    fderiv ℝ (fun w => J (q.1, riemannianExp I M q.1 (L w))) v v at hd
  rw [hident.fderiv_eq (𝕜 := ℝ)] at hd
  have hrad := fderiv_framedExponentialDensity_radial c a q.1 ρ χ hx hs hf hχ hχi hn v hv
  rw [hrad] at hd
  have hvalue : framedExponentialDensity c a (q.1, v) = J q := by
    change framedExponentialDensity c a (q.1, (χ.symm q).2) = J q
    rw [← hi, hJ q hq]
  change mvfderiv I (fun y => J (q.1, y)) (riemannianExp I M q.1 (L v))
      (mgradient I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
        (riemannianExp I M q.1 (L v))) =
    (laplaceBeltrami I (normalPhase (I := I) q.1 (Metric.ball 0 (8 * ρ)))
      (riemannianExp I M q.1 (L v)) - 4) * framedExponentialDensity c a (q.1, v) at hd
  rwa [hexp, hvalue] at hd

end Smoothability.SpinSpinCCompatibility
