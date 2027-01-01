/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.CalabiSupportLocal
import RicciFlow.Geometry.Flow.RicciFlow.MetricLocalityLocal
import DifferentialGeometry.Geometry.Metric.CompleteMetricExists

/-!
# Distance upper supports from a compact closed ball, without completeness

Bamler I's Calabi distance support needs a complete metric at the contact time, used only for
minimizing geodesics. On a σ-compact Hausdorff manifold, a compact closed ball suffices: the
metric family `g s + df ⊗ df`, with `f` a smooth proper function vanishing near the ball, is
jointly smooth, complete at every time, dominates `g`, and agrees with `g` near the ball.
The super-Ricci inequality is then needed only on an open neighbourhood of the ball
(Bamler, *Compactness theory of super Ricci flows*, Lemma 9.19, gap G1).
-/

noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Topology ContDiff ENNReal Manifold

namespace RicciFlow.Geometry.LocalBarrier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- Adding the same `df ⊗ df` at every time preserves joint smoothness of a metric family. -/
theorem contMDiffOn_addGradSq_family (g : ℝ → SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, ((g p.1).addGradSq f hf).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ) := by
  let T : (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
    fun x => ((g 0).addGradSq f hf).inner x + (-1 : ℝ) • (g 0).inner x
  have hT : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => (⟨x, T x⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    ((g 0).addGradSq f hf).contMDiff.add_bundle
      (contMDiff_const.smul_bundle (g 0).contMDiff)
  have hTs : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, T p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) :=
    hT.comp contMDiff_snd
  refine (hg.add_bundle hTs.contMDiffOn).congr ?_
  intro p _
  have hfib : ((g p.1).addGradSq f hf).inner p.2 = (g p.1).inner p.2 + T p.2 := by
    ext v w
    simp only [T, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      SmoothRiemannianMetric.addGradSq_inner]
    ring
  rw [hfib]

variable [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M] [T2Space M]

/-- **Distance upper support without completeness.** For a metric family jointly smooth on an
open time set, with a compact closed `g_t`-ball of radius `ρ₁` around `O`, the super-Ricci
inequality at the contact time `t` on an open neighbourhood of that ball, and a Ricci upper
bound on the `R`-ball, every point `x` with `R ≤ d_t(O, x) < ρ₁` has a jointly smooth upper
support of `d_s(O, ·)` with unit gradient and the Calabi bound on `∂ₜ - Δ`. -/
theorem exists_joint_distance_upper_support_of_isCompact_closedBall
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {t : ℝ} (ht : t ∈ J) {N : Set M}
    (hSR : ∀ y ∈ N, ∀ v : TangentSpace I y,
      -2 * ricciTensor (g t) y v v ≤ deriv (fun s => (g s).inner y v v) t)
    (O : M) {R K ρ₁ : ℝ} (hR : 0 < R) (hK : 0 ≤ K)
    (hcpt : IsCompact {y | riemannianEDistOf (g t) O y ≤ ENNReal.ofReal ρ₁})
    (hballN : {y | riemannianEDistOf (g t) O y ≤ ENNReal.ofReal ρ₁} ⊆ N)
    (hRic : ∀ y : M, riemannianEDistOf (g t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (g t) y v v ≤ K * (g t).inner y v v)
    (x : M) (hx : R ≤ (riemannianEDistOf (g t) O x).toReal)
    (hxρ : riemannianEDistOf (g t) O x < ENNReal.ofReal ρ₁) :
    ∃ ρ : ℝ → M → ℝ,
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : ℝ × M => ρ z.1 z.2) (t, x) ∧
      ρ t x = (riemannianEDistOf (g t) O x).toReal ∧
      (∀ᶠ y in 𝓝 x, ∀ s : ℝ, riemannianEDistOf (g s) O y ≤ ENNReal.ofReal (ρ s y)) ∧
      (g t).inner x (gradientFun (g t) (ρ t) x) (gradientFun (g t) (ρ t) x) = 1 ∧
      -(2 * (Module.finrank ℝ E - 1 : ℝ) * Analysis.CutoffProfile.derivBound ^ 2 / R + K * R) ≤
        deriv (fun s => ρ s x) t - laplacian (LeviCivita (g t)) (g t) (ρ t) x := by
  obtain ⟨f, W, hf, hW, hBW, hfW, -, hfcpt⟩ :=
    exists_contMDiff_properFun_eqZero_of_isCompact (I := I) _ hcpt
  have hdW : ∀ y ∈ W, ∀ v : TangentSpace I y, mvfderiv (I := I) f y v = 0 := by
    intro y hy v
    have heq : f =ᶠ[𝓝 y] fun _ : M => (0 : ℝ) := by
      filter_upwards [hW.mem_nhds hy] with z hz using hfW z hz
    have hmf : mfderiv I 𝓘(ℝ, ℝ) f y = 0 := by
      simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using
        (heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ)))
    rw [mvfderiv_real_eq_mfderiv I f y v, hmf]
    exact map_zero _
  let G : ℝ → SmoothRiemannianMetric I M := fun s => (g s).addGradSq f hf
  have hGin : ∀ s, ∀ y ∈ W, (G s).inner y = (g s).inner y := by
    intro s y hy
    ext v w
    rw [SmoothRiemannianMetric.addGradSq_inner, hdW y hy v, hdW y hy w]
    ring
  have hle : ∀ s (y : M) (v : TangentSpace I y), (g s).inner y v v ≤ (G s).inner y v v :=
    fun s y v => (g s).le_addGradSq_inner f hf y v
  have hmono : ∀ s y, riemannianEDistOf (g s) O y ≤ riemannianEDistOf (G s) O y :=
    fun s y => edistOf_mono (I := I) (g s) (G s) (fun z v => hle s z v) O y
  have hGg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (G p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ) :=
    contMDiffOn_addGradSq_family g hf hg
  have hcomplete : RiemannianMetricComplete (I := I) (G t) := by
    refine RiemannianMetricComplete.of_properFun (I := I) (f := f) hfcpt ?_
    refine ofReal_abs_sub_le_riemannianEDistOf (I := I) _ f hf ?_
    exact fun y v => (g t).sq_mvfderiv_le_addGradSq_inner f hf y v
  have hdx : riemannianEDistOf (G t) O x = riemannianEDistOf (g t) O x :=
    riemannianEDistOf_eq_of_eqOn_ball (I := I) (g t) (G t) hBW (fun z hz => hGin t z hz)
      (fun z v => hle t z v) hxρ
  have hRρ : R < ρ₁ := by
    have h := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hxρ
    have hρ₁ : 0 ≤ ρ₁ := by
      by_contra hneg
      rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hneg)] at hxρ
      exact absurd hxρ not_lt_zero
    rw [ENNReal.toReal_ofReal hρ₁] at h
    linarith
  have hRicW : ∀ y ∈ W, ricciTensor (G t) y = ricciTensor (g t) y := fun y hy =>
    ricciTensor_eq_of_inner_eqOn (G t) (g t) hW (fun z hz => hGin t z hz) hy
  have hRic' : ∀ y : M, riemannianEDistOf (G t) O y < ENNReal.ofReal R →
      ∀ v : TangentSpace I y, ricciTensor (G t) y v v ≤ K * (G t).inner y v v := by
    intro y hy v
    have hyg : riemannianEDistOf (g t) O y ≤ ENNReal.ofReal ρ₁ :=
      ((hmono t y).trans hy.le).trans (ENNReal.ofReal_le_ofReal hRρ.le)
    have hyW := hBW hyg
    rw [hRicW y hyW, hGin t y hyW]
    exact hRic y ((hmono t y).trans_lt hy) v
  have hSR' : ∀ y : M, riemannianEDistOf (G t) O y ≤ riemannianEDistOf (G t) O x →
      ∀ v : TangentSpace I y, -2 * ricciTensor (G t) y v v ≤
        deriv (fun s => (G s).inner y v v) t := by
    intro y hy v
    have hyg : riemannianEDistOf (g t) O y ≤ ENNReal.ofReal ρ₁ :=
      ((hmono t y).trans (hy.trans hdx.le)).trans hxρ.le
    have hyW := hBW hyg
    have hderiv : (fun s => (G s).inner y v v) = (fun s => (g s).inner y v v) := by
      funext s
      rw [hGin s y hyW]
    rw [hRicW y hyW, hderiv]
    exact hSR y (hballN hyg) v
  have hx' : R ≤ (riemannianEDistOf (G t) O x).toReal := by rwa [hdx]
  obtain ⟨ρ, hjoint, hρx, -, hupper, -, hsmooth, -, -, hnorm, hbound⟩ :=
    exists_joint_distance_upper_support_of_complete_on_closedBall G hJ hGg ht hcomplete O hR hK
      hRic' x hx' hSR'
  have hxW : x ∈ W := hBW hxρ.le
  have hgradx : gradientFun (G t) (ρ t) x = gradientFun (g t) (ρ t) x :=
    gradientFun_congr_metric (I := I) (g t) (G t) (ρ t) (hGin t x hxW)
  have hlapx : laplacian (LeviCivita (G t)) (G t) (ρ t) x =
      laplacian (LeviCivita (g t)) (g t) (ρ t) x :=
    laplacian_eq_of_inner_eqOn (G t) (g t) hW (fun z hz => hGin t z hz) hxW
      (hsmooth.of_le (by simp))
  refine ⟨ρ, hjoint, by rw [hρx, hdx], ?_, ?_, ?_⟩
  · filter_upwards [hupper] with y hy s
    exact (hmono s y).trans (hy s)
  · rw [← hgradx, ← hGin t x hxW]
    exact hnorm
  · rw [← hlapx]
    exact hbound

end RicciFlow.Geometry.LocalBarrier
