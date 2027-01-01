/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicPullback
import RicciFlow.Geometry.Metric.Family.JointPullback
import RicciFlow.Geometry.Metric.ChartFieldContinuity
import RicciFlow.Geometry.Operator.ChartEllipticity
import RicciFlow.Geometry.RicciFlow
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothnessScalar

/-!
# Parabolic compactness for conjugate heat solutions on one fixed flow

Step G3 of lane L6c (scout S-L6C, the project notes §3): on one fixed smooth
family of metrics `h` on `(a, b) × N`, nonnegative solutions of the equation
`∂_σ w = -(Δ_{h(σ)} w - R_{h(σ)} w)` (the conjugate heat equation when `h` is a Ricci flow) with
slice masses at most `M₀` have a subsequence converging smoothly to a nonnegative solution of the
same equation. Lane L6c (step S4a, route R2′) uses it at `N = M'` in its proof of Claim 9.23.4(c),
to pass from finite mixtures of conjugate heat kernels to a general conjugate heat flow. There it
stands for the "standard parabolic estimates" of the paper's second route for the general case of
(c): the claim for conjugate heat kernels first, then the reproduction formula.

The proof applies the core `Parabolic.exists_smooth_limit_of_parabolic_family` on the open subset
`⊤` of `N`, in the engine time `τ = b - σ` (`timeReflection b`) with horizon `b - a`. The
coefficient family does not depend on `n`, so its convergence is trivial and only the smoothness
of the chart coefficients is needed; the metrics are read on `⊤` through the inclusion, a
local isometry. The local bound is the slice-mass bound of the core with a lower bound on the chart
volume density of `h` on compacts. No Ricci flow equation is used: joint smoothness of
`(σ, x) ↦ h(σ)_x` on `(a, b) × N` suffices.

## Main results

- `Parabolic.parabolicCoefficientConvergence_const_backward`: the coefficient hypotheses of the
  core for a constant sequence of jointly smooth metric families on an open subset, reflected at
  `b`, with the potential `-R`.
- `Parabolic.exists_chartDensity_lower_bound_of_contMDiffOn`: a positive lower bound of the chart
  volume density of a jointly smooth metric family on a compact time interval and a compact
  chart set.
- `IsRicciFlowOn.contMDiffOn_of_isOpen`: a smooth Ricci flow on an open set of times is jointly
  smooth there.
- `exists_conjugate_smooth_limit_of_contMDiffOn`: **G3 with the weakened hypothesis** (joint
  smoothness of `h` instead of a Ricci flow) and the strengthened conclusion (also uniform
  convergence on compacts and `C^∞` convergence on compacts in every smooth chart).
- `exists_conjugate_smooth_limit_of_fixed`: G3 in the form planned by the scout (probe l.164).

The positive dimension `[NeZero (Module.finrank ℝ E)]` enters only through the local bound
`Parabolic.exists_eventual_bound_of_chart_mass` (the mean-value estimate
`exists_eventual_scalar_bound_of_slice_mass`).
-/

open Set Metric Filter Manifold TopologicalSpace MeasureTheory Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Measure
open scoped Manifold ContDiff Topology BigOperators NNReal ENNReal

noncomputable section

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- **A smooth Ricci flow on an open set of times is jointly smooth there**: the metric tensor
`(t, x) ↦ g_t(x)` is a smooth section of the bundle of bilinear forms on `J × M`. Only the local
smooth extendibility of `IsRicciFlowOn` is used: each `t ∈ J` is interior to a slab
`[c, d] ⊆ J`, on which `MetricFamilyLocallySmoothOn.contMDiffOn` applies. -/
theorem IsRicciFlowOn.contMDiffOn_of_isOpen {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : IsRicciFlowOn g J) (hJ : IsOpen J) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)) := by
  intro p hp
  obtain ⟨c, d, hcd, hnhds, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hJ.mem_nhds hp.1)
  have hslab := (hg.locallySmooth c (hsub (left_mem_Icc.mpr (hcd.1.trans hcd.2))) d
    (hsub (right_mem_Icc.mpr (hcd.1.trans hcd.2))) (hcd.1.trans hcd.2)).contMDiffOn
  exact (hslab.contMDiffAt (prod_mem_nhds hnhds univ_mem)).contMDiffWithinAt

end RicciFlow.Geometry

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

namespace Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]

/-- A sequence that does not depend on its index converges uniformly to its value. -/
private theorem tendstoUniformlyOn_const_seq {α β : Type*} [PseudoMetricSpace β] (F : α → β)
    (s : Set α) : TendstoUniformlyOn (fun (_ : ℕ) => F) F atTop s :=
  Metric.tendstoUniformlyOn_iff.2 fun ε hε => Eventually.of_forall fun _ _ _ => by
    simpa using hε

/-- **The coefficient hypotheses for a fixed flow, reflected at `b`.** If the metric family `g` on
an open subset `W` is jointly smooth on `(a, b) × W`, then the constant sequence of engine-time
families `τ ↦ g (b - τ)` with potentials `-R_{g (b - τ)}` satisfies
`ParabolicCoefficientConvergence` on the engine horizon `b - a`: the chart coefficients are smooth
(`chartInvGramOnE_contDiffOn_of_contMDiffOn`, `chartChristoffelOnE_contDiffOn_of_contMDiffOn`,
`chartScalar_contDiffOn_of_contMDiffOn`, the joint-smoothness lemmas under
`contDiffOn_chart_coefficients_closed_window`), their jets converge trivially, and the inverse
Gram matrix is uniformly elliptic on compacts (`exists_eventual_chart_inverse_gram_ellipticity`
for a constant sequence). -/
theorem parabolicCoefficientConvergence_const_backward {W : Opens N}
    {g : ℝ → SmoothRiemannianMetric I W} {a b : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × W => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ioo a b ×ˢ (univ : Set W))) :
    ParabolicCoefficientConvergence W (b - a) (fun _ τ => g (b - τ)) (fun τ => g (b - τ))
      (fun _ τ x => -metricScalarAt (g (b - τ)) x) (fun τ x => -metricScalarAt (g (b - τ)) x) := by
  have hsm : ∀ (p : W) {a' b' : ℝ}, 0 < a' → b' < b - a →
      (∀ i j, ContDiffOn ℝ ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          parabolicChartPrincipalCoefficient (fun τ => g (b - τ)) p i j (parabolicPoint z.1 z.2))
        (Icc a' b' ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))) ∧
      ContDiffOn ℝ ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          ∑ k, parabolicChartDriftCoefficient (fun τ => g (b - τ)) p k (parabolicPoint z.1 z.2) •
            EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)
        (Icc a' b' ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) ∧
      ContDiffOn ℝ ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
          parabolicChartPotentialCoefficient (I := I)
            (fun τ x => -metricScalarAt (g (b - τ)) x) p (parabolicPoint z.1 z.2))
        (Icc a' b' ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target)) := by
    intro p a' b' ha' hb'
    have hU := (isOpen_extChartAt_target (I := I) p).interior_eq
    have hi (i j : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
        (fun z : ℝ × E => chartInvGramOnE (g z.1) p i j z.2)
        (Ioo a b ×ˢ (extChartAt I p).target) := by
      simpa only [hU] using chartInvGramOnE_contDiffOn_of_contMDiffOn g hg p i j
    have hΓ (i j k : Fin (Module.finrank ℝ E)) : ContDiffOn ℝ ∞
        (fun z : ℝ × E => chartChristoffel (g z.1) p i j k z.2)
        (Ioo a b ×ˢ (extChartAt I p).target) := by
      simpa only [hU] using
        chartChristoffelOnE_contDiffOn_of_contMDiffOn g hg isOpen_Ioo.uniqueDiffOn p i j k
    have hR : ContDiffOn ℝ ∞
        (fun z : ℝ × E => metricScalarAt (g z.1) ((extChartAt I p).symm z.2))
        (Ioo a b ×ˢ (extChartAt I p).target) := by
      simpa only [hU, scalarOnE] using chartScalar_contDiffOn_of_contMDiffOn g hg p
    have he : ContDiff ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (b - z.1, (toEuclidean (E := E)).symm z.2)) :=
      (contDiff_const.sub contDiff_fst).prodMk
        ((toEuclidean (E := E)).symm.contDiff.comp contDiff_snd)
    have hm : MapsTo (fun z : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (b - z.1, (toEuclidean (E := E)).symm z.2))
        (Icc a' b' ×ˢ ((toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target))
        (Ioo a b ×ˢ (extChartAt I p).target) :=
      fun z hz => ⟨⟨by linarith [hz.1.2], by linarith [hz.1.1]⟩, hz.2⟩
    simp only [parabolicChartPrincipalCoefficient, parabolicChartDriftCoefficient,
      parabolicChartChristoffelCoefficient, parabolicChartPotentialCoefficient,
      euclideanChartPoint, parabolicPoint_time, parabolicPoint_space]
    simp only [chartInvGramOnE_def] at hi
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · simpa only [Function.comp_def] using (hi i j).comp he.contDiffOn hm
    · simpa only [Function.comp_def, Pi.smul_apply'] using
        (ContDiffOn.sum fun k _ => (((ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
          (hi i j).mul (hΓ i j k)).neg).comp he.contDiffOn hm).smul
          (contDiffOn_const (c := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ k)))
    · simpa only [Function.comp_def] using (hR.comp he.contDiffOn hm).neg
  refine ⟨fun p a' b' ha' _ hb' => ⟨fun _ => hsm p ha' hb', hsm p ha' hb'⟩,
    fun p a' b' _ _ _ K _ _ q s => ⟨fun i j => tendstoUniformlyOn_const_seq _ _,
      tendstoUniformlyOn_const_seq _ _, tendstoUniformlyOn_const_seq _ _⟩, ?_⟩
  intro p a' b' ha' hab' hb' K hK hKt
  obtain ⟨hsymm, ell, hell, he⟩ :=
    RicciFlow.Geometry.Operator.exists_eventual_chart_inverse_gram_ellipticity
      (isCompact_Icc.prod hK) (fun _ q => g (b - q.1)) (fun q => g (b - q.1)) p
      (fun q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (toEuclidean (E := E)).symm q.2)
      (fun q hq => hKt hq.2)
      (fun i j => ((hsm p ha' hb').1 i j).continuousOn.mono (prod_mono subset_rfl hKt))
      (fun i j => tendstoUniformlyOn_const_seq _ _)
  refine ⟨ell, hell, ?_⟩
  filter_upwards [he] with n hn
  intro t ht y hy
  exact ⟨hsymm n (t, y) ⟨ht, hy⟩, hn (t, y) ⟨ht, hy⟩⟩

omit [T2Space N] in
/-- **A lower bound of the chart volume density of a jointly smooth family.** If the metric
family `g` on an open subset `W` is jointly smooth on `(a, b) × W`, then for every compact time
interval `[c, d] ⊆ (a, b)` and every compact `K` in the Euclidean chart image at `p`, the chart
volume densities `chartDensityOnE (g σ) p` are bounded below on `[c, d] × K` by some `δ > 0`:
they are continuous (from the Gram components) and positive. -/
theorem exists_chartDensity_lower_bound_of_contMDiffOn {W : Opens N}
    {g : ℝ → SmoothRiemannianMetric I W} {a b : ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × W => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (Ioo a b ×ˢ (univ : Set W)))
    (p : W) {c d : ℝ} (hcd : Icc c d ⊆ Ioo a b)
    {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hK : IsCompact K)
    (hKt : K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt I p).target) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ σ ∈ Icc c d, ∀ y ∈ K,
      δ ≤ chartDensityOnE (g σ) p ((toEuclidean (E := E)).symm y) := by
  have hU := (isOpen_extChartAt_target (I := I) p).interior_eq
  have hgram (i j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        chartGramOnE (g q.1) p i j ((toEuclidean (E := E)).symm q.2)) (Icc c d ×ˢ K) := by
    have h := chartGramOnE_contDiffOn_of_contMDiffOn g hg p i j
    rw [hU] at h
    have he : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (q.1, (toEuclidean (E := E)).symm q.2)) :=
      contDiff_fst.prodMk ((toEuclidean (E := E)).symm.contDiff.comp contDiff_snd)
    have hm : MapsTo (fun q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
        (q.1, (toEuclidean (E := E)).symm q.2)) (Icc c d ×ˢ K)
        (Ioo a b ×ˢ (extChartAt I p).target) := fun q hq => ⟨hcd hq.1, hKt hq.2⟩
    simpa only [Function.comp_def] using (h.comp he.contDiffOn hm).continuousOn
  have hcont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) =>
      chartDensityOnE (g q.1) p ((toEuclidean (E := E)).symm q.2)) (Icc c d ×ˢ K) :=
    RicciFlow.Geometry.Metric.continuousOn_chartDensity_of_gram
      (fun q : ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) => g q.1) p
      (fun q => (toEuclidean (E := E)).symm q.2) hgram
  have hpos : ∀ q ∈ Icc c d ×ˢ K,
      0 < chartDensityOnE (g q.1) p ((toEuclidean (E := E)).symm q.2) := by
    intro q hq
    apply chartDensity_pos
    rw [trivializationAt_baseSet_eq_chartAt_source]
    simpa only [extChartAt_source] using (extChartAt I p).map_target (hKt hq.2)
  obtain ⟨δ, hδ, hle⟩ := (isCompact_Icc.prod hK).exists_forall_le' hcont hpos
  exact ⟨δ, hδ, fun σ hσ y hy => hle (σ, y) ⟨hσ, hy⟩⟩

end Parabolic

open Parabolic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Fixed-flow parabolic compactness for conjugate heat solutions** (step G3 of lane L6c, with
the weakened hypothesis and the strengthened conclusion). Let `N` be a σ-compact Hausdorff
manifold of positive dimension and `h` a family of metrics on `N` that is jointly smooth on
`(a, b) × N`. Let `w j ≥ 0` be smooth on `(a, b) × N`, solve the conjugate heat equation
`∂_σ w = -(Δ_{h(σ)} w - R_{h(σ)} w)` there, and have slice masses `∫ w_j(σ) dh(σ) ≤ M₀`. Then
there are a strictly increasing `φ` and `v`, smooth and nonnegative on `(a, b) × N` and solving
the same equation, such that `w (φ n) → v` locally uniformly on `(a, b) × N`, uniformly on
compacts and in `C^∞` on compacts in every smooth chart of `ℝ × N`. -/
theorem exists_conjugate_smooth_limit_of_contMDiffOn {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N]
    [NeZero (Module.finrank ℝ E)]
    {h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {a b : ℝ} (hab : a < b)
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × N => (⟨p.2, (h p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo a b ×ˢ (univ : Set N)))
    (wj : ℕ → ℝ → N → ℝ) {M₀ : ℝ}
    (hw : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (wj j))
      (Ioo a b ×ˢ univ))
    (hPDE : ∀ j, ∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun σ' => wj j σ' x)
      (-(laplacian (LeviCivita (h σ)) (h σ) (wj j σ) x - metricScalarAt (h σ) x * wj j σ x)) σ)
    (hw0 : ∀ j, ∀ σ ∈ Ioo a b, ∀ x, 0 ≤ wj j σ x)
    (hmass : ∀ j, ∀ σ ∈ Ioo a b,
      ∫⁻ x, ENNReal.ofReal (wj j σ x) ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (h σ) ≤
        ENNReal.ofReal M₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → N → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v) (Ioo a b ×ˢ univ) ∧
      TendstoLocallyUniformlyOn (fun n => Function.uncurry (wj (φ n))) (Function.uncurry v)
        atTop (Ioo a b ×ˢ univ) ∧
      (∀ K, K ⊆ Ioo a b ×ˢ univ → IsCompact K →
        TendstoUniformlyOn (fun n => Function.uncurry (wj (φ n))) (Function.uncurry v) atTop K) ∧
      (∀ c : OpenPartialHomeomorph (ℝ × N) (ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
        ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E))
          ∞ c.symm c.target →
        MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo a b ×ˢ univ))
          (fun n z => Function.uncurry (wj (φ n)) (c.symm z))
          (fun z => Function.uncurry v (c.symm z))) ∧
      (∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun σ' => v σ' x)
        (-(laplacian (LeviCivita (h σ)) (h σ) (v σ) x - metricScalarAt (h σ) x * v σ x)) σ) ∧
      ∀ σ ∈ Ioo a b, ∀ x, 0 ≤ v σ x := by
  rcases isEmpty_or_nonempty N with hN | hN
  · exact ⟨id, fun _ _ => 0, strictMono_id, fun z _ => isEmptyElim z.2,
      fun _ _ z _ => isEmptyElim z.2,
      fun _ _ _ _ _ => Eventually.of_forall fun _ z _ => isEmptyElim z.2,
      fun c _ => isEmptyElim (c.symm 0).2, fun _ _ x => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  have hW : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : (⊤ : Opens N) → N) :=
    isLocalDiffeomorph_subtype_val ⊤
  have : Nonempty (⊤ : Opens N) := ⟨⟨hN.some, trivial⟩⟩
  have : SecondCountableTopology N := ChartedSpace.secondCountable_of_sigmaCompact E N
  have : LocallyCompactSpace (⊤ : Opens N) :=
    Manifold.locallyCompact_of_finiteDimensional 𝓘(ℝ, E)
  let g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (⊤ : Opens N) :=
    fun σ => localPullMetric (h σ) Subtype.val hW
  have hg : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (⊤ : Opens N) => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Ioo a b ×ˢ univ) :=
    Metric.Family.jointContMDiffOn_of_pullback_inner h _ hh g Subtype.val contMDiff_subtype_val
      fun σ _ x v w => localPullMetric_inner (h σ) Subtype.val hW x v w
  have hcoef := parabolicCoefficientConvergence_const_backward hg
  have hS : (timeReflection b ⁻¹' Ioo 0 (b - a)) ×ˢ ((⊤ : Opens N) : Set N) =
      Ioo a b ×ˢ (univ : Set N) := by
    rw [Opens.coe_top]
    congr 1
    ext σ
    simp only [mem_preimage, timeReflection_apply, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hf (n : ℕ) : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (wj n))
      ((timeReflection b ⁻¹' Ioo 0 (b - a)) ×ˢ ((⊤ : Opens N) : Set N)) := by
    rw [hS]
    exact hw n
  have hPDE' (n : ℕ) : ∀ τ ∈ Ioo 0 (b - a), ∀ x : (⊤ : Opens N),
      HasDerivAt (fun τ' => Function.uncurry (wj n) ((timeReflection b).symm τ', x.val))
        (laplacian (LeviCivita (g (b - τ))) (g (b - τ))
            (fun y : (⊤ : Opens N) =>
              Function.uncurry (wj n) ((timeReflection b).symm τ, y.val)) x +
          -metricScalarAt (g (b - τ)) x *
            Function.uncurry (wj n) ((timeReflection b).symm τ, x.val)) τ := by
    intro τ hτ x
    have hσ : b - τ ∈ Ioo a b := ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hslice : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (wj n (b - τ)) univ :=
      (hw n).comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
        fun z _ => ⟨hσ, mem_univ z⟩
    have hlap : laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (wj n (b - τ) ∘ Subtype.val) x =
        laplacian (LeviCivita (h (b - τ))) (h (b - τ)) (wj n (b - τ)) x.val :=
      laplacian_localPull_of_contMDiffOn (h (b - τ)) Subtype.val hW isOpen_univ hslice x
        (mem_univ _)
    have hR : metricScalarAt (g (b - τ)) x = metricScalarAt (h (b - τ)) x.val :=
      metricScalarAt_localPull (h (b - τ)) Subtype.val hW x
    have hd := (hPDE n (b - τ) hσ x.val).comp τ ((hasDerivAt_id' τ).const_sub b)
    have key : laplacian (LeviCivita (g (b - τ))) (g (b - τ))
          (fun y : (⊤ : Opens N) =>
            Function.uncurry (wj n) ((timeReflection b).symm τ, y.val)) x +
        -metricScalarAt (g (b - τ)) x *
          Function.uncurry (wj n) ((timeReflection b).symm τ, x.val) =
        -(laplacian (LeviCivita (h (b - τ))) (h (b - τ)) (wj n (b - τ)) x.val -
          metricScalarAt (h (b - τ)) x.val * wj n (b - τ) x.val) * -1 := by
      change laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (wj n (b - τ) ∘ Subtype.val) x +
        -metricScalarAt (g (b - τ)) x * wj n (b - τ) x.val = _
      rw [hlap, hR]
      ring
    rw [key]
    exact hd
  have hbound : ∀ (p : (⊤ : Opens N)) {a₀ a' b' R r : ℝ}
      (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      0 < a₀ → a₀ < a' → a' < b' → b' < b - a → 0 < R → R ≤ 1 → r < R →
      closedBall x₀ R ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target →
      ∃ M : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc a' b', ∀ y ∈ closedBall x₀ r,
        |Function.uncurry (wj n)
          ((timeSpacetimeChart 𝓘(ℝ, E) (timeReflection b) ⊤ p).symm (t, y))| ≤ M := by
    intro p a₀ a' b' R r x₀ ha₀ ha₀a hab' hbT hR hR1 hrR hball
    have hwin : ∀ τ ∈ Icc a₀ b', b - τ ∈ Ioo a b := fun τ hτ =>
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    obtain ⟨δ, hδ, hdens⟩ := exists_chartDensity_lower_bound_of_contMDiffOn hg p
      (c := b - b') (d := b - a₀) (fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
      (isCompact_closedBall x₀ R) hball
    have hKt : (toEuclidean (E := E)) ⁻¹' closedBall x₀ R ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
      intro w hw'
      have hh' := hball hw'
      change (toEuclidean (E := E)).symm ((toEuclidean (E := E)) w) ∈
        (extChartAt 𝓘(ℝ, E) p).target at hh'
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hh'
    refine exists_eventual_bound_of_chart_mass (contDiff_timeReflection_symm b) hcoef
      (fun n => Function.uncurry (wj n)) hf hPDE' p x₀ ha₀ ha₀a hab' hbT hR hR1 hrR hball
      (fun _ τ w => chartDensityOnE (g (b - τ)) p ((toEuclidean (E := E)).symm w)) hδ
      (le_max_right M₀ 0) (Eventually.of_forall fun n τ hτ w _ => hw0 n (b - τ) (hwin τ hτ) _)
      (Eventually.of_forall fun n τ hτ w hw' => hdens (b - τ)
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ w (ball_subset_closedBall hw'))
      (Eventually.of_forall fun n τ hτ => ?_)
    let _ : MeasurableSpace (⊤ : Opens N) := borel _
    have _ : BorelSpace (⊤ : Opens N) := ⟨rfl⟩
    have hσ := hwin τ hτ
    have hslice : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (wj n (b - τ)) :=
      contMDiffOn_univ.mp ((hw n).comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn)
        fun z _ => ⟨hσ, mem_univ z⟩)
    have hmeas : Measurable fun x : (⊤ : Opens N) => wj n (b - τ) x.val :=
      (hslice.continuous.comp continuous_subtype_val).measurable
    have h1 := lintegral_euclidean_chartDensity_le (g (b - τ)) p (isCompact_closedBall x₀ R) hKt
      ball_subset_closedBall (fun x => wj n (b - τ) x.val) hmeas
    have h2 := setLIntegral_image_of_injective_local_isometry (g (b - τ)) (h (b - τ))
      Subtype.val hW Subtype.val_injective
      (fun x v w => localPullMetric_inner (h (b - τ)) Subtype.val hW x v w) univ
      (fun x => ENNReal.ofReal (wj n (b - τ) x))
    rw [Measure.restrict_univ] at h2
    exact h1.trans (h2.symm.le.trans ((setLIntegral_le_lintegral _ _).trans
      ((hmass n (b - τ) hσ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))))
  obtain ⟨φ, v, hφ, hvs, hvl, hvc, hvch, hvpde, hvpos⟩ :=
    exists_smooth_limit_of_parabolic_family (⊤ : Opens N) (timeReflection b)
      (contDiff_timeReflection b) (contDiff_timeReflection_symm b) (sub_pos.2 hab) hcoef
      (fun n => Function.uncurry (wj n)) hf hPDE' hbound
  rw [hS] at hvs hvl hvc hvch hvpos
  refine ⟨φ, fun σ x => v (σ, x), hφ, hvs, hvl, hvc, hvch, fun σ hσ x => ?_,
    fun σ hσ x => hvpos (fun n z hz => hw0 n z.1 hz.1 z.2) (σ, x) ⟨hσ, mem_univ x⟩⟩
  have hτ : b - σ ∈ Ioo 0 (b - a) := ⟨by linarith [hσ.2], by linarith [hσ.1]⟩
  have hslice : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => v (σ, z)) univ :=
    hvs.comp ((contMDiff_const.prodMk contMDiff_id).contMDiffOn) fun z _ => ⟨hσ, mem_univ z⟩
  have hlap : laplacian (LeviCivita (g σ)) (g σ) ((fun z => v (σ, z)) ∘ Subtype.val)
        (⟨x, trivial⟩ : (⊤ : Opens N)) =
      laplacian (LeviCivita (h σ)) (h σ) (fun z => v (σ, z)) x :=
    laplacian_localPull_of_contMDiffOn (h σ) Subtype.val hW isOpen_univ hslice _ (mem_univ _)
  have hR : metricScalarAt (g σ) (⟨x, trivial⟩ : (⊤ : Opens N)) = metricScalarAt (h σ) x :=
    metricScalarAt_localPull (h σ) Subtype.val hW _
  have hd := (hvpde (b - σ) hτ ⟨x, trivial⟩).comp σ ((hasDerivAt_id' σ).const_sub b)
  simp only [Function.comp_def, timeReflection_symm_apply, sub_sub_cancel] at hd
  convert hd using 1
  change _ = (laplacian (LeviCivita (g σ)) (g σ) ((fun z => v (σ, z)) ∘ Subtype.val)
      (⟨x, trivial⟩ : (⊤ : Opens N)) +
    -metricScalarAt (g σ) (⟨x, trivial⟩ : (⊤ : Opens N)) * v (σ, x)) * -1
  rw [hlap, hR]
  ring

/-- **Fixed-flow parabolic compactness for conjugate heat solutions** (step G3 of lane L6c, in
the form planned by the scout S-L6C, probe l.164). Nonnegative conjugate heat solutions of one
fixed smooth Ricci flow `h` on `(a, b) × N` with slice masses `≤ M₀` have a locally uniformly
convergent subsequence whose limit is a smooth nonnegative conjugate heat solution. It is
`exists_conjugate_smooth_limit_of_contMDiffOn`, which needs only the joint smoothness of `h`
(`IsRicciFlowOn.contMDiffOn_of_isOpen`) and also gives uniform and `C^∞` convergence on
compacts. -/
theorem exists_conjugate_smooth_limit_of_fixed {N : Type*} [TopologicalSpace N]
    [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [SigmaCompactSpace N]
    [NeZero (Module.finrank ℝ E)]
    {h : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N} {a b : ℝ} (hab : a < b)
    (hRF : RicciFlow.Geometry.IsRicciFlowOn h (Ioo a b))
    (wj : ℕ → ℝ → N → ℝ) {M₀ : ℝ}
    (hw : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (wj j))
      (Ioo a b ×ˢ univ))
    (hPDE : ∀ j, ∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun σ' => wj j σ' x)
      (-(laplacian (LeviCivita (h σ)) (h σ) (wj j σ) x - metricScalarAt (h σ) x * wj j σ x)) σ)
    (hw0 : ∀ j, ∀ σ ∈ Ioo a b, ∀ x, 0 ≤ wj j σ x)
    (hmass : ∀ j, ∀ σ ∈ Ioo a b,
      ∫⁻ x, ENNReal.ofReal (wj j σ x) ∂riemannianVolumeMeasure 𝓘(ℝ, E) N (h σ) ≤
        ENNReal.ofReal M₀) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → N → ℝ), StrictMono φ ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v) (Ioo a b ×ˢ univ) ∧
      TendstoLocallyUniformlyOn (fun n => Function.uncurry (wj (φ n))) (Function.uncurry v)
        atTop (Ioo a b ×ˢ univ) ∧
      (∀ σ ∈ Ioo a b, ∀ x, HasDerivAt (fun σ' => v σ' x)
        (-(laplacian (LeviCivita (h σ)) (h σ) (v σ) x - metricScalarAt (h σ) x * v σ x)) σ) ∧
      ∀ σ ∈ Ioo a b, ∀ x, 0 ≤ v σ x := by
  obtain ⟨φ, v, hφ, hvs, hvl, -, -, hvpde, hv0⟩ := exists_conjugate_smooth_limit_of_contMDiffOn
    hab (hRF.contMDiffOn_of_isOpen isOpen_Ioo) wj hw hPDE hw0 hmass
  exact ⟨φ, v, hφ, hvs, hvl, hvpde, hv0⟩

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
