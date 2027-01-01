/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Regularity.NormalizedEntropyScale
import RicciFlow.Topology.Order.ContinuousAdmissibleScale
import RicciFlow.Bamler.Entropy.NashDoubling

/-!
# A continuous entropy scale on the original physical flow

One jointly continuous small scale is chosen before all source geometry in
one fixed positive-dimensional model. Actual Nash monotonicity supplies the
order laws for continuous selection. The same original kernel is then scaled
on the exact inverse-affine original time domain. Only the admitted closed
past interval is needed; no future buffer or analytic solution premise enters
the public statement.

This is the physical and continuous-choice step for Bamler I Theorem 10.4,
arXiv:2008.07093v3. Canonical dimensional modeling and source ambient conventions
remain separate from this fixed-model theorem.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff Topology

namespace RicciFlow.Bamler.Regularity
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle

/-- A single jointly continuous scale, strictly between zero and one, works
for all original compact connected Ricci flows in the fixed model. The
curvature cylinder uses the terminal open ball and both closed past faces;
both entropies use the SAME original full kernel. All analytic restrictions
and the normalized solution are produced from the actual Ricci hypothesis. -/
theorem exists_continuous_entropy_small_scale :
    ∃ δ : C((Ioi (0 : ℝ)) × ℝ, ℝ),
      (∀ p, δ p ∈ Ioo 0 1) ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
        [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
        (g : ℝ → SmoothRiemannianMetric I M) (J : Set ℝ),
        RicciFlow.Geometry.Flow.IsRicciFlowOn g J →
        ∀ K : KernelFunction M, IsEvolvingHeatKernelOn g J K →
        ∀ (ε : Ioi (0 : ℝ)) (Y : ℝ) (x : M) (t r : ℝ),
          0 < r → Icc (t - r ^ 2) t ⊆ J →
          (∀ q ∈ Icc (t - r ^ 2) t,
            ∀ y ∈ riemannianBallOf (g t) x r,
              curvDerivNorm 0 (g q) y ≤ (r ^ 2)⁻¹) →
          -Y ≤ pointedNashEntropy g K (t - r ^ 2) t x →
          -(ε : ℝ) ≤ pointedNashEntropy g K (t - δ (ε, Y) * r ^ 2) t x := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  let P : ℝ → ℝ → ℝ → Prop := fun ε Y d =>
    ∀ (D : RealTimeInterval) (F : PointedFlowData.{u, uE, uH} I D)
      [CompactSpace F.M] [ConnectedSpace F.M],
      RicciFlow.Geometry.Flow.IsRicciFlowOn F.S.base.metric D.carrier →
      Icc (-1 : ℝ) 0 ⊆ D.carrier →
      ∀ K : KernelFunction F.M, IsEvolvingHeatKernelOn F.S.base.metric D.carrier K →
      (∀ t ∈ Icc (-1 : ℝ) 0,
        ∀ y ∈ riemannianBallOf (F.S.base.metric 0) F.basepoint 1,
          curvDerivNorm 0 (F.S.base.metric t) y ≤ 1) →
      -Y ≤ pointedNashEntropy F.S.base.metric K (-1) 0 F.basepoint →
      -ε ≤ pointedNashEntropy F.S.base.metric K (-d) 0 F.basepoint
  have hfeasible : ∀ ε : ℝ, 0 < ε → ∀ Y : ℝ,
      ∃ d : ℝ, d ∈ Ioc 0 1 ∧ P ε Y d := by
    intro ε hε Y
    obtain ⟨d, hd, hd1, hP⟩ :=
      exists_normalized_entropy_small_scale.{u, uE, uH} (I := I) ε Y hε
    exact ⟨d, ⟨hd, hd1⟩, hP⟩
  have hscale : ∀ {ε Y d d' : ℝ}, 0 < ε → d ∈ Ioc 0 1 →
      0 < d' → d' ≤ d → P ε Y d → P ε Y d' := by
    intro ε Y d d' _ hd hd' hdd hP D F _ _ hflow hwindow K hK hRm hN
    have hNd := hP D F hflow hwindow K hK hRm hN
    let Dunit := RealTimeInterval.closed (-1) 0 (by norm_num)
    let S : SolutionOn (I := I) (M := F.M) Dunit := { base.metric := F.S.base.metric }
    have hS : IsSolutionOn S :=
      (hflow.mono hwindow).isSolutionOn (uniqueDiffOn_Icc (by norm_num))
    have hk : IsEvolvingHeatKernel S.family.metric (-1) 0 K :=
      hK (-1) 0 (by norm_num) hwindow
    have hg : MetricFamilyLocallySmoothOn S.family.metric (-1) 0 :=
      metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hwindow
    have hmono := pointedNashEntropy_antitoneOn_scale S hS hk hg le_rfl
      (fun _ h => h) (fun _ h => h) hn F.basepoint
    have hcompare := hmono
      (show d' ∈ Ioc 0 (0 - -1) by norm_num; exact ⟨hd', hdd.trans hd.2⟩)
      (show d ∈ Ioc 0 (0 - -1) by norm_num; exact hd) hdd
    exact hNd.trans (by simpa only [zero_sub, SolutionOn.family_metric] using! hcompare)
  have herror : ∀ {ε ε' Y d : ℝ}, 0 < ε → ε ≤ ε' →
      d ∈ Ioc 0 1 → P ε Y d → P ε' Y d := by
    intro ε ε' Y d _ hε _ hP D F _ _ hflow hwindow K hK hRm hN
    exact (neg_le_neg hε).trans (hP D F hflow hwindow K hK hRm hN)
  have hbound : ∀ {ε Y Y' d : ℝ}, 0 < ε → Y' ≤ Y →
      d ∈ Ioc 0 1 → P ε Y d → P ε Y' d := by
    intro ε Y Y' d _ hY _ hP D F _ _ hflow hwindow K hK hRm hN
    exact hP D F hflow hwindow K hK hRm ((neg_le_neg hY).trans hN)
  obtain ⟨δ, hδ⟩ := exists_continuous_admissible_scale P hfeasible hscale herror hbound
  refine ⟨δ, fun p => (hδ p).1, ?_⟩
  intro M _ _ _ _ _ _ g J hflow K hK ε Y x t r hr hwindow hRm hN
  let c := (r ^ 2)⁻¹
  have hc : 0 < c := inv_pos.mpr (sq_pos_of_pos hr)
  let ghat := rescaledMetricFamily g c hc t
  let Jhat := (fun u : ℝ => t + u / c) ⁻¹' J
  let Khat := rescaledKernel (Module.finrank ℝ E) K c t
  have hflowhat : RicciFlow.Geometry.Flow.IsRicciFlowOn ghat Jhat :=
    hflow.parabolic c hc t
  have hKhat : IsEvolvingHeatKernelOn ghat Jhat Khat :=
    hK.parabolic_rescale hflow.metric_local_extension c hc t
  have htime {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 0) :
      t + u / c ∈ Icc (t - r ^ 2) t := by
    have hlo := mul_le_mul_of_nonneg_right hu.1 (sq_nonneg r)
    have hhi := mul_le_mul_of_nonneg_right hu.2 (sq_nonneg r)
    dsimp only [c]
    rw [div_inv_eq_mul]
    constructor <;> nlinarith
  have hunit : Icc (-1 : ℝ) 0 ⊆ Jhat := fun _ hu => hwindow (htime hu)
  let Dunit := RealTimeInterval.closed (-1) 0 (by norm_num)
  let S : SolutionOn (I := I) (M := M) Dunit := { base.metric := ghat }
  have hS : IsSolutionOn S :=
    (hflowhat.mono hunit).isSolutionOn (uniqueDiffOn_Icc (by norm_num))
  let F : PointedFlowData.{u, uE, uH} I Dunit :=
    { M := M, basepoint := x, S := S, isSolution := hS }
  let : CompactSpace F.M := inferInstanceAs (CompactSpace M)
  let : ConnectedSpace F.M := inferInstanceAs (ConnectedSpace M)
  have hsqrt : Real.sqrt c = r⁻¹ := by
    dsimp only [c]
    rw [Real.sqrt_inv, Real.sqrt_sq hr.le]
  have hball : riemannianBallOf (ghat 0) x 1 = riemannianBallOf (g t) x r := by
    change riemannianBallOf (scaleMetric c hc (g (t + 0 / c))) x 1 = _
    simpa only [zero_div, add_zero, hsqrt, inv_mul_cancel₀ hr.ne'] using
      riemannianBallOf_scaleMetric c hc (g t) x r
  have hRmhat : ∀ u ∈ Icc (-1 : ℝ) 0,
      ∀ y ∈ riemannianBallOf (ghat 0) x 1, curvDerivNorm 0 (ghat u) y ≤ 1 := by
    intro u hu y hy
    have hold := hRm (t + u / c) (htime hu) y (hball ▸ hy)
    change curvDerivNorm 0 (scaleMetric c hc (g (t + u / c))) y ≤ 1
    rw [curvDerivNorm_scaleMetric]
    simp only [pow_zero, mul_one]
    apply (div_le_iff₀ hc).mpr
    simpa only [one_mul, c] using hold
  have hgap : t - r ^ 2 < t := by nlinarith [sq_pos_of_pos hr]
  have hscaleN (d : ℝ) (hd : d ∈ Ioc 0 1) :
      pointedNashEntropy ghat Khat (-d) 0 x =
        pointedNashEntropy g K (t - d * r ^ 2) t x := by
    have hs : t - r ^ 2 ≤ t - d * r ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hd.2 (sq_nonneg r)]
    have hst : t - d * r ^ 2 < t := by
      nlinarith [mul_pos hd.1 (sq_pos_of_pos hr)]
    have hscaled : c * ((t - d * r ^ 2) - t) = -d := by
      dsimp only [c]
      field_simp [hr.ne']
      ring
    simpa only [hscaled, sub_self, mul_zero] using!
      pointedNashEntropy_parabolic_rescale (hK (t - r ^ 2) t hgap hwindow)
        hs hst le_rfl c hc t x
  have hNhat : -Y ≤ pointedNashEntropy ghat Khat (-1) 0 x := by
    rw [hscaleN 1 ⟨by norm_num, le_rfl⟩]
    simpa only [one_mul] using hN
  have hsmall := (hδ (ε, Y)).2 Dunit F (hflowhat.mono hunit)
    (fun _ h => h) Khat (hKhat.mono hunit) hRmhat hNhat
  change -(ε : ℝ) ≤ pointedNashEntropy ghat Khat (-δ (ε, Y)) 0 x at hsmall
  rw [hscaleN (δ (ε, Y)) ⟨(hδ (ε, Y)).1.1, (hδ (ε, Y)).1.2.le⟩] at hsmall
  exact hsmall

end RicciFlow.Bamler.Regularity
