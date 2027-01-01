import IndexTheory.Analysis.HeatDiagonalTwoForm3
import IndexTheory.Geometry.ZeroFormLaplacianBridge
import DifferentialGeometry.Analysis.Heat.Kernel.Semigroup
import DifferentialGeometry.Analysis.Heat.Kernel.Regularity
import DifferentialGeometry.Analysis.Heat.Parametrix.BranchEvolution
import DifferentialGeometry.Analysis.Heat.Parametrix.BranchApproximation
import DifferentialGeometry.Analysis.Heat.Kernel.Representation
import DifferentialGeometry.Analysis.Heat.Parametrix.BranchResidualBound
import DifferentialGeometry.Analysis.Heat.Parametrix.ParameterCoefficientCompatibility

/-!
# The heat diagonal of the odd signature operator on a closed three-manifold

* `exists_heatKernel_diag_le`: DifferentialGeometry's scalar heat kernel satisfies
  `K_t(p,p) ≤ C t^{-n/2}` for `0 < t ≤ 1`, uniformly in `p` (`n = dim M`), by comparison with the
  cutoff Gaussian parametrix of order `n`.
* `toFunction_hodge3Zero_ofFunction`: in dimension three `Δ₀ = -Δ_g` on functions.
* `integral_heatKernel_mul_eigen`: `∫ K_t(x,y) v(y) dy = e^{-νt} v(x)` when `Δ_g v = -ν v`
  (Duhamel with zero forcing).
* `hasSum_evenSig_zeroFormSlot3`: in the eigenbasis `φᵢ = (fᵢ, wᵢ)` of `B`,
  `Σᵢ e^{-λᵢ² t} fᵢ(p)² = K_t(p,p)` (Parseval).
* `exists_evenSig_heatDiag_le3`: `Σᵢ e^{-λᵢ² t} (fᵢ(p)² + |wᵢ(p)|²) ≤ C t^{-3/2}` for
  `0 < t ≤ 1`, uniformly in `p`.
-/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped Manifold ContDiff Topology BigOperators RealInnerProductSpace

namespace IndexTheory

namespace HeatDiag

open DifferentialGeometry DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential

section Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
  ExponentialInverseBranch

/-! Pasted from `DifferentialGeometry.Analysis.Heat.Parametrix.BranchKernelComparison` and
`DifferentialGeometry.Analysis.Integration.Measure.UniformPairing` (not in the build cache). -/


private theorem hd_tendsto_integral_mul_unif
    {A X : Type*} [MeasurableSpace X] {μ : Measure X} {l : Filter A}
    {K f : A → X → ℝ} {f₀ : X → ℝ} {L C : ℝ}
    (hK : ∀ᶠ a in l, Integrable (K a) μ)
    (hif : ∀ᶠ a in l, Integrable (fun x => K a x * f a x) μ)
    (hi₀ : ∀ᶠ a in l, Integrable (fun x => K a x * f₀ x) μ)
    (hbound : ∀ᶠ a in l, (∫ x, ‖K a x‖ ∂μ) ≤ C)
    (hf : TendstoUniformly f f₀ l)
    (hlim : Tendsto (fun a => ∫ x, K a x * f₀ x ∂μ) l (𝓝 L)) :
    Tendsto (fun a => ∫ x, K a x * f a x ∂μ) l (𝓝 L) := by
  have hdiff : Tendsto (fun a => (∫ x, K a x * f a x ∂μ) -
      ∫ x, K a x * f₀ x ∂μ) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let B := max C 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hδ : 0 < ε / (2 * B) := div_pos hε (mul_pos (by norm_num) hB)
    have hu := Metric.tendstoUniformly_iff.mp hf (ε / (2 * B)) hδ
    filter_upwards [hK, hif, hi₀, hbound, hu] with a hk hi hi0 hb ha
    rw [dist_zero_right, ← integral_sub hi hi0]
    have heq : (fun x => K a x * f a x - K a x * f₀ x) =
        fun x => K a x * (f a x - f₀ x) := by funext x; ring
    rw [heq]
    have hnorm := norm_integral_le_of_norm_le (hk.norm.mul_const (ε / (2 * B)))
      (show ∀ᵐ x ∂μ, ‖K a x * (f a x - f₀ x)‖ ≤
          ‖K a x‖ * (ε / (2 * B)) from by
        filter_upwards with x
        rw [norm_mul]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        simpa only [dist_eq_norm, norm_sub_rev] using (ha x).le)
    rw [integral_mul_const] at hnorm
    have hb' : (∫ x, ‖K a x‖ ∂μ) ≤ B := hb.trans (le_max_left _ _)
    have he : B * (ε / (2 * B)) = ε / 2 := by field_simp
    exact lt_of_le_of_lt (hnorm.trans ((mul_le_mul_of_nonneg_right hb' hδ.le).trans_eq he))
      (half_lt_self hε)
  have hsum := hdiff.add hlim
  simpa only [sub_add_cancel, zero_add] using hsum

private theorem hd_tendsto_heatKernel_mul_cutoff
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (hχp : χ p = 1) (N : ℕ) {t : ℝ} (ht : 0 < t) (x : M) :
    Tendsto (fun s : ℝ => ∫ y, heatKernel g (t - s) x y *
      B.cutoffHeatParametrix χ N s y ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (heatKernel g t x p)) := by
  let μ := riemannianVolumeMeasure (I := I) (M := M) g
  let K : ℝ → M → ℝ := B.cutoffHeatParametrix χ N
  let f : ℝ → M → ℝ := fun s y => heatKernel g (t - s) x y
  let f₀ : M → ℝ := heatKernel g t x
  have hKs (s : ℝ) : Continuous (K s) := (B.contMDiff_cutoffHeatParametrix hχ hs N s).continuous
  have hcK (s : ℝ) : HasCompactSupport (K s) :=
    B.hasCompactSupport_cutoffHeatParametrix (HasCompactSupport.of_compactSpace χ) N s
  have hif (s : ℝ) {r : ℝ} (hr : 0 < r) : Integrable (fun y => K s y * heatKernel g r x y) μ := by
    apply DifferentialGeometry.Integral.DivergenceTheorem.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
      g _ ((hcK s).mul_right)
    exact (hKs s).mul ((continuousOn_heatKernel g).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun _ => ⟨hr, mem_univ _⟩))
  have hK : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (K s) μ :=
    Filter.Eventually.of_forall (fun s =>
      DifferentialGeometry.Integral.DivergenceTheorem.Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure
        g (hKs s) (hcK s))
  have hifs : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun y => K s y * f s y) μ := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with s hst
    exact hif s (sub_pos.mpr hst)
  have hi₀ : ∀ᶠ s in 𝓝[>] (0 : ℝ), Integrable (fun y => K s y * f₀ y) μ :=
    Filter.Eventually.of_forall (fun s => hif s ht)
  have hbound : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∫ y, ‖K s y‖ ∂μ) ≤ 3 :=
    B.eventually_integral_norm_cutoffHeatParametrix_le_three N χ hχ.continuous
      (HasCompactSupport.of_compactSpace χ) hχp hs
  have hf : TendstoUniformly f f₀ (𝓝[>] (0 : ℝ)) := tendstoUniformly_heatKernel_sub g ht x
  have hlim : Tendsto (fun s => ∫ y, K s y * f₀ y ∂μ)
      (𝓝[>] 0) (𝓝 (heatKernel g t x p)) :=
    B.tendsto_integral_cutoffHeatParametrix_mul N χ (heatKernel g t x) hχ.continuous
      (HasCompactSupport.of_compactSpace χ) hχp hs
      ((continuousOn_heatKernel g).comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk continuous_id)) (fun _ => ⟨ht, mem_univ _⟩))
  have hmain := hd_tendsto_integral_mul_unif
    hK hifs hi₀ hbound hf hlim
  simpa only [f, K, μ, mul_comm] using hmain

omit [T2Space (TangentBundle I M)] in
private theorem hd_cutoff_sub_heatKernel_le_of_pairing
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (N : ℕ) {t C : ℝ} (ht : 0 < t) (x : M)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ y, |B.cutoffHeatParametrixResidual χ N s y| ≤ C)
    (hinit : Tendsto (fun s => ∫ y, heatKernel g (t - s) x y *
      B.cutoffHeatParametrix χ N s y ∂riemannianVolumeMeasure (I := I) (M := M) g)
      (𝓝[>] 0) (𝓝 (heatKernel g t x p))) :
    |B.cutoffHeatParametrix χ N t x - heatKernel g t x p| ≤ t * C := by
  have hcont := (B.contMDiffOn_cutoffHeatParametrixResidual_joint hχ hs N).continuousOn
  let D : RealTimeInterval := RealTimeInterval.openInterval 0 (t + 1) t ⟨ht, by linarith⟩
  have hD : D.carrier ⊆ Ioi 0 := fun _ hs => hs.1
  have hu := B.cutoffHeatParametrix_isHeatForcedOnStationary hχ hs N D hD
  have hint : IntervalIntegrable (fun s => ∫ y, heatKernel g (t - s) x y *
      B.cutoffHeatParametrixResidual χ N s y ∂riemannianVolumeMeasure (I := I) (M := M) g)
      volume 0 t := by
    apply intervalIntegrable_integral_heatKernel_mul_of_bounded
      (F := B.cutoffHeatParametrixResidual χ N) (C := C) g ht.le x
      (hcont.mono (fun z hz => ⟨hz.1.1, hz.2⟩))
    intro s hs y
    simpa only [Real.norm_eq_abs] using hbound s ⟨hs.1, hs.2.le⟩ y
  have hreg : Ioo 0 t ⊆ D.regular := fun _ hs => ⟨hs.1, by linarith [hs.2]⟩
  have htD : t ∈ D.carrier := ⟨ht, by linarith⟩
  have hf : ∀ s ∈ Ioo 0 t, ∀ᵐ y ∂riemannianVolumeMeasure (I := I) (M := M) g,
      ‖B.cutoffHeatParametrixResidual χ N s y‖ ≤ C := by
    intro s hs
    exact ae_of_all _ fun y => by simpa only [Real.norm_eq_abs] using hbound s ⟨hs.1, hs.2.le⟩ y
  have h := norm_sub_heatKernel_le_of_initial_pairing_tendsto g hu ht hreg htD x p hint hf
    (by simpa only [sub_zero] using hinit)
  simpa only [sub_zero, Real.norm_eq_abs] using h

private theorem hd_cutoff_sub_heatKernel_le
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (hχp : χ p = 1) (N : ℕ) {t C : ℝ} (ht : 0 < t) (x : M)
    (hbound : ∀ s ∈ Ioc 0 t, ∀ y, |B.cutoffHeatParametrixResidual χ N s y| ≤ C) :
    |B.cutoffHeatParametrix χ N t x - heatKernel g t x p| ≤ t * C := by
  exact hd_cutoff_sub_heatKernel_le_of_pairing B hχ hs N ht x hbound
    (hd_tendsto_heatKernel_mul_cutoff B hχ hs hχp N ht x)



private theorem exists_heatKernel_diag_local_le (g : SmoothRiemannianMetric I M)
    (hEnorm : IsMetricNorm g) (c : M) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ p ∈ U,
      heatKernel g t p p ≤ C * t ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  set n := Module.finrank ℝ E with hn
  let B := standardDiagonalInverseBranch g hEnorm c
  obtain ⟨U, hU, hcU, _, hzero, χ, hχ, _, hχone, _, hsource, C, hC, hres⟩ :=
    B.exists_cutoffHeatParametrix_residual_le_rpow n 1
  obtain ⟨V, hV, hcV, _, hVreg⟩ :=
    B.exists_contMDiffOn_heatParametrixCoefficientInCoordinates_fixed_prod
  let a : ℕ → M → ℝ := fun k p => heatParametrixCoefficientInCoordinates g
    (B.fixed p).hom (B.fixed p).inv
    (fun v => paramDensity g (B.fixed p).hom v / paramDensity g (B.fixed p).hom 0) k p
  have ha : ∀ k, ContinuousAt (a k) c := fun k =>
    ((hVreg k).continuousOn.continuousAt (hV.mem_nhds hcV)).comp
      (f := fun p : M => (p, p)) (continuousAt_id.prodMk continuousAt_id)
  have hb : ∀ᶠ p in 𝓝 c, ∀ k ∈ Finset.range (n + 1), |a k p| < |a k c| + 1 :=
    (Finset.range (n + 1)).eventually_all.mpr fun k _ =>
      (ha k).abs (Iio_mem_nhds (by linarith : |a k c| < |a k c| + 1))
  obtain ⟨W, hWsub, hW, hcW⟩ := mem_nhds_iff.mp hb
  set S := ∑ k ∈ Finset.range (n + 1), (|a k c| + 1) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => by positivity
  set κ := (4 * Real.pi) ^ (-(n : ℝ) / 2) with hκ
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (by positivity) _
  refine ⟨U ∩ W, hU.inter hW, ⟨hcU, hcW⟩, C + κ * S, add_nonneg hC (mul_nonneg hκ0 hS0), ?_⟩
  intro t ht p hp
  have hpU : p ∈ closure U := subset_closure hp.1
  have hχp : χ p = 1 := (hχone p hpU).eq_of_nhds
  have herr := hd_cutoff_sub_heatKernel_le (B.fixed p)
    hχ (hsource p hpU) hχp n ht.1 p (C := C) (by
      intro s hs y
      rw [← (B.fixed p).cutoffHeatParametrix_residual
        (hχ.of_le ENat.LEInfty.out) (hsource p hpU) n hs.1 y]
      refine (hres p hpU s ⟨hs.1, hs.2.trans ht.2⟩ y).trans ?_
      have h1 : s ^ ((n : ℝ) - (n : ℝ) / 2) ≤ 1 :=
        Real.rpow_le_one hs.1.le (hs.2.trans ht.2) (by
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith)
      nlinarith)
  have hcentre : (B.fixed p).cutoffHeatParametrix χ n t p =
      (4 * Real.pi * t) ^ (-(n : ℝ) / 2) * ∑ k ∈ Finset.range (n + 1), t ^ k * a k p := by
    simp only [ExponentialInverseBranch.cutoffHeatParametrix,
      ExponentialInverseBranch.heatParametrix, hχp, branchEnergy_center _ (hzero p hpU),
      neg_zero, zero_div, Real.exp_zero, mul_one, one_mul, a, ← hn]
  have hsum : |∑ k ∈ Finset.range (n + 1), t ^ k * a k p| ≤ S := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht.1.le k)]
    have h1 : t ^ k ≤ 1 := pow_le_one₀ ht.1.le ht.2
    have h2 := (hWsub hp.2 k hk).le
    nlinarith [abs_nonneg (a k p)]
  have hT : 0 ≤ t ^ (-(n : ℝ) / 2) := Real.rpow_nonneg ht.1.le _
  have htk : (4 * Real.pi * t) ^ (-(n : ℝ) / 2) = κ * t ^ (-(n : ℝ) / 2) := by
    rw [hκ, Real.mul_rpow (by positivity) ht.1.le]
  have hcut : |(B.fixed p).cutoffHeatParametrix χ n t p| ≤ κ * S * t ^ (-(n : ℝ) / 2) := by
    rw [hcentre, abs_mul, htk, abs_of_nonneg (mul_nonneg hκ0 hT)]
    nlinarith [mul_nonneg hκ0 hT]
  have htt : t ≤ t ^ (-(n : ℝ) / 2) := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2
      (show -(n : ℝ) / 2 ≤ 1 by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    rwa [Real.rpow_one] at h
  have hK : heatKernel g t p p ≤ |(B.fixed p).cutoffHeatParametrix χ n t p| + t * C := by
    have := le_abs_self (heatKernel g t p p - (B.fixed p).cutoffHeatParametrix χ n t p)
    rw [abs_sub_comm] at this
    linarith [le_abs_self ((B.fixed p).cutoffHeatParametrix χ n t p), herr]
  nlinarith [mul_le_mul_of_nonneg_left htt hC]

end Local

section Global

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

/-- **The scalar heat diagonal is `O(t^{-n/2})`** uniformly on a closed manifold. -/
theorem exists_heatKernel_diag_le (g : SmoothRiemannianMetric I M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ p : M,
      heatKernel g t p p ≤ C * t ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := inferInstance
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  choose U hU hcU C hC hloc using exists_heatKernel_diag_local_le g hEnorm
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun c _ => Set.mem_iUnion.mpr ⟨c, hcU c⟩)
  refine ⟨∑ c ∈ s, C c, Finset.sum_nonneg fun c _ => hC c, fun t ht p => ?_⟩
  have := hs (Set.mem_univ p)
  simp only [Set.mem_iUnion] at this
  obtain ⟨c, hcs, hpc⟩ := this
  refine (hloc c t ht p hpc).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ht.1.le _))
  exact Finset.single_le_sum (fun c _ => hC c) hcs

end Global

/-! ### The zero-form Hodge Laplacian in dimension three is `-Δ_g` -/

section Bridge

open DifferentialGeometry.DifferentialForm DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

/- Pasted: private in `IndexTheory.Geometry.ZeroFormLaplacianBridge`. -/
omit [T2Space M] in
private theorem hd_duSec_eq_toMultilinear_exteriorDerivative
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    duSec (I := I) u hu x =
      (AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (exteriorDerivative (ofFunction u hu))) x := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = fun _ : Fin 1 => v 0 := by
    funext i
    rw [Subsingleton.elim i 0]
  rw [hv, duSec_apply]
  exact (differential1FormFun_apply_eq_mvfderiv u x (v 0)).trans
    (exteriorDerivative_ofFunction_apply u hu x (v 0)).symm

/-- **`Δ₀ = -div grad` in dimension three.** -/
theorem toFunction_hodge3Zero_ofFunction
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) (x : M) :
    toFunction (metricHodgeLaplacian3Zero g o (ofFunction u hu)) x =
      -laplacian (LeviCivita g) g u x := by
  have hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally (LeviCivita g) ∞ :=
    leviCivita_contMDiffCovariantDerivativeLocally g
  have hmc : IsMetricCompatible (I := I) (LeviCivita g) g := by
    simpa [LeviCivita] using (leviCivitaConnectionOfMetric_isMetricCompatible (I := I) g)
  have hlap : laplacian (LeviCivita g) g u x =
      metricTraceFirstTwo0SAt g (hessianSec (I := I) (LeviCivita g) hcov u hu x) Fin.elim0 :=
    scalarLap_smooth (I := I) (LeviCivita g) hcov g hmc u hu
  have hsec : duSec (I := I) u hu =
      AlternatingSection.toMultilinearSection (IB := I) (F := E)
        (E := (TangentSpace I : M → Type _)) (exteriorDerivative (ofFunction u hu)) :=
    DFunLike.ext _ _ (hd_duSec_eq_toMultilinear_exteriorDerivative u hu)
  rw [hlap, hessianSec_apply, hsec]
  change metricCodifferential3One g o (exteriorDerivative (ofFunction u hu)) x
    (0 : Fin 0 → TangentSpace I x) = _
  rw [show (0 : Fin 0 → TangentSpace I x) = ![] from Subsingleton.elim _ _,
    metricCodifferential3One_eq_neg_trace]
  congr 2

/-- A zero-form eigenform of `Δ₀` (Hodge) is a `-Δ_g` eigenfunction. -/
theorem laplacian_toFunction_of_hodge3Zero (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {ν : ℝ} (f : DifferentialForm I M 0)
    (hf : metricHodgeLaplacian3Zero g o f = ν • f) (x : M) :
    laplacian (LeviCivita g) g (toFunction f) x = -ν * toFunction f x := by
  have h := toFunction_hodge3Zero_ofFunction g o (toFunction f) (contMDiff_toFunction f) x
  rw [ofFunction_toFunction, hf, toFunction_smul] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  linarith

omit [T2Space M] [I.Boundaryless] in
/-- The pointwise exterior pairing of zero-forms is the product of their values. -/
theorem metricExteriorInnerAt_zeroForm3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 0) (y : M) :
    metricExteriorInnerAt g y (α y) (β y) = toFunction α y * toFunction β y := by
  rw [metricExteriorInnerAt_zeroForm g o (by norm_num) y,
    show (![] : Fin 0 → TangentSpace I y) = 0 from Subsingleton.elim _ _]
  rfl

end Bridge

/-! ### Heat flow of an eigenfunction and the zero-form slot of `B` -/

section Slot

open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
  DifferentialGeometry.Analysis DifferentialGeometry.DifferentialForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The heat kernel reproduces eigenfunctions:** if `Δ_g v = -ν v` then
`∫ K_t(x,y) v(y) dy = e^{-νt} v(x)`. -/
theorem integral_heatKernel_mul_eigen (g : SmoothRiemannianMetric I M) {ν : ℝ} {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ, ℝ) ∞ v) (hΔ : ∀ x, laplacian (LeviCivita g) g v x = -ν * v x)
    {t : ℝ} (ht : 0 < t) (x : M) :
    ∫ y, heatKernel g t x y * v y ∂riemannianVolumeMeasure (I := I) (M := M) g =
      Real.exp (-ν * t) * v x := by
  let u : ℝ → M → ℝ := fun s y => Real.exp (-ν * s) * v y
  have hexp : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun s : ℝ => Real.exp (-ν * s)) :=
    contMDiff_iff_contDiff.mpr (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => u q.1 q.2) :=
    (hexp.comp contMDiff_fst).mul (hv.comp contMDiff_snd)
  have hslice : ∀ s : ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ (u s) := fun s =>
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have heq : ∀ s : ℝ, ∀ y : M, HasDerivAt (fun s' => u s' y)
      (laplacian (LeviCivita g) g (u s) y + (fun _ _ => (0 : ℝ)) s y) s := by
    intro s y
    have hl : laplacian (LeviCivita g) g (u s) y =
        Real.exp (-ν * s) * laplacian (LeviCivita g) g v y := by
      have hv2 : ContMDiffAt I 𝓘(ℝ, ℝ) 2 v y := (hv y).of_le ENat.LEInfty.out
      exact laplacian_smul_at (LeviCivita g) g (Real.exp (-ν * s))
        (((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hv2).mono
          fun z hz => hz.mdifferentiableAt (by norm_num))
        ((gradientFun_contMDiffAt_one g hv2).mdifferentiableAt one_ne_zero)
    have hd : HasDerivAt (fun s' => u s' y) (Real.exp (-ν * s) * (-ν) * v y) s := by
      have h1 : HasDerivAt (fun s' : ℝ => -ν * s') (-ν) s := by
        simpa using (hasDerivAt_id s).const_mul (-ν)
      exact (h1.exp.mul_const (v y))
    refine hd.congr_deriv ?_
    rw [hl, hΔ]
    ring
  have hH : Parabolic.IsHeatForcedOnStationary (RealTimeInterval.closed 0 t ht.le) g
      (fun _ _ => (0 : ℝ)) u :=
    { jointSmooth := hsm.contMDiffOn
      jointCont := hsm.continuous.continuousOn
      sliceSmooth := fun s _ => hslice s
      equation := fun s _ y => by
        simpa only [laplacianAt, stationaryMetricFamily,
          LeviCivita_eq_leviCivitaConnectionOfMetric] using heq s y }
  have hD := heatDuhamel_eq_sub_integral_heatKernel_mul_of_continuous g ht hH
    continuousOn_const x
  have h0 : heatDuhamel g (fun _ _ => (0 : ℝ)) 0 t x = 0 := by
    simp [heatDuhamel]
  rw [h0, sub_zero] at hD
  have hu0 : u 0 = v := funext fun y => by simp [u]
  rw [hu0] at hD
  linarith

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- The `L²` pairing of zero-forms is the integral of the product of their values. -/
theorem metricFormL2Inner_zeroForm3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (α β : DifferentialForm I M 0) :
    metricFormL2Inner g α β = ∫ y, toFunction α y * toFunction β y
      ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  unfold metricFormL2Inner
  exact integral_congr_ae (ae_of_all _ fun y => metricExteriorInnerAt_zeroForm3 g o α β y)

omit [NeZero (Module.finrank ℝ E)] in
/-- A `B`-eigenform's zero-form part is a Hodge eigenfunction with eigenvalue `λ²`. -/
theorem evenSigForm_fst_hodge3 (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (i : evenSigIdx g o) :
    metricHodgeLaplacian3Zero g o (evenSigForm g o i).1 =
      (evenSigEigenvalue g o i ^ 2) • (evenSigForm g o i).1 := by
  have hsq := evenSignatureOperator3_sq g o (evenSigForm g o i)
  rw [(evenSigEigenvalue_spec g o).2.1 i, map_smul, (evenSigEigenvalue_spec g o).2.1 i,
    smul_smul] at hsq
  rw [sq]
  exact (congrArg Prod.fst hsq).symm

/-- **Parseval in the zero-form slot.** For `φᵢ = (fᵢ, wᵢ)` the eigenbasis of `B`,
`Σᵢ e^{-λᵢ² t} fᵢ(p)² = K_t(p,p)`, the scalar heat-kernel diagonal. -/
theorem hasSum_evenSig_zeroFormSlot3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) {t : ℝ} (ht : 0 < t) (p : M) :
    HasSum (fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
        toFunction (evenSigForm g o i).1 p ^ 2) (heatKernel g t p p) := by
  have hz : ∀ {k : ℕ} (w : DifferentialForm I M k), metricFormL2Inner g 0 w = 0 := by
    intro k w
    simp
  set κ : DifferentialForm I M 0 :=
    ofFunction (fun y => heatKernel g (t / 2) p y) (heatKernel_right_contMDiff g (half_pos ht) p)
    with hκ
  set X : evenFormL2 g := evenFormToL2 g (κ, 0) with hX
  have hP := HilbertBasis.hasSum_inner_mul_inner (evenSigBasis g o) X X
  have hXX : ⟪X, X⟫ = heatKernel g t p p := by
    rw [hX, inner_evenFormToL2, hz, add_zero, metricFormL2Inner_zeroForm3 g o, hκ,
      toFunction_ofFunction]
    have h := heatKernel_convolution g (half_pos ht) (half_pos ht) p p
    rw [add_halves] at h
    rw [← h]
    exact integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [heatKernel_symm g (t / 2) y p])
  have hXb : ∀ i, ⟪X, evenSigBasis g o i⟫ = Real.exp (-(evenSigEigenvalue g o i ^ 2) * (t / 2)) *
      toFunction (evenSigForm g o i).1 p := by
    intro i
    rw [← (evenSigEigenvalue_spec g o).1 i, hX, inner_evenFormToL2, hz, add_zero,
      metricFormL2Inner_zeroForm3 g o, hκ, toFunction_ofFunction]
    exact integral_heatKernel_mul_eigen g (contMDiff_toFunction _)
      (laplacian_toFunction_of_hodge3Zero g o _ (evenSigForm_fst_hodge3 g o i)) (half_pos ht) p
  have hfun : (fun i => ⟪X, evenSigBasis g o i⟫ * ⟪evenSigBasis g o i, X⟫) =
      fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
        toFunction (evenSigForm g o i).1 p ^ 2 := by
    funext i
    rw [real_inner_comm X (evenSigBasis g o i), hXb]
    have he : Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) =
        Real.exp (-(evenSigEigenvalue g o i ^ 2) * (t / 2)) ^ 2 := by
      rw [sq (Real.exp _), ← Real.exp_add]; ring_nf
    rw [he]; ring
  rwa [hfun, hXX] at hP

end Slot

/-! ### The heat diagonal of `B` -/

section Final

open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Zero-form slot of the heat diagonal of `B`.** For the eigenbasis `φᵢ = (fᵢ, wᵢ)` of `B`,
`Σᵢ e^{-λᵢ² t} fᵢ(p)² ≤ C t^{-3/2}` for `0 < t ≤ 1`, uniformly in `p`. -/
theorem exists_evenSig_zeroForm_heatDiag_le3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p : M,
      HasSum (fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          DifferentialForm.toFunction (evenSigForm g o i).1 p ^ 2)
        (∑' i, Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          DifferentialForm.toFunction (evenSigForm g o i).1 p ^ 2) ∧
      ∑' i, Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          DifferentialForm.toFunction (evenSigForm g o i).1 p ^ 2 ≤ C * t ^ (-(3 : ℝ) / 2) := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; norm_num⟩
  obtain ⟨C, hC, hK⟩ := exists_heatKernel_diag_le g
  refine ⟨C, hC, fun t ht ht1 p => ?_⟩
  have hS := hasSum_evenSig_zeroFormSlot3 g o ht p
  refine ⟨hS.tsum_eq ▸ hS, ?_⟩
  rw [hS.tsum_eq]
  have h := hK t ⟨ht, ht1⟩ p
  rwa [o.dimension_eq, Nat.cast_ofNat] at h

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
/- Pasted: private in `IndexTheory.Geometry.TwoFormStarTraceBound`. -/
private theorem hd_twoFormMetricData_inner (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

/-- **Sharp heat-diagonal bound for `B`.** On a closed oriented Riemannian three-manifold, the
`L²`-orthonormal eigenbasis `φᵢ = (fᵢ, wᵢ)` of the odd signature operator `B` on `Ω⁰ ⊕ Ω²`
satisfies `Σᵢ e^{-λᵢ² t} |φᵢ(p)|² ≤ C t^{-3/2}` for `0 < t ≤ 1`, uniformly in `p`, where
`|φᵢ(p)|² = fᵢ(p)² + |wᵢ(p)|²` with the exterior metric (the one of `metricFormL2Inner`). -/
theorem exists_evenSig_heatDiag_le3 (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p : M,
      HasSum (fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          (DifferentialForm.toFunction (evenSigForm g o i).1 p ^ 2 +
            metricExteriorInnerAt g p ((evenSigForm g o i).2 p) ((evenSigForm g o i).2 p)))
        (∑' i, Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          (DifferentialForm.toFunction (evenSigForm g o i).1 p ^ 2 +
            metricExteriorInnerAt g p ((evenSigForm g o i).2 p) ((evenSigForm g o i).2 p))) ∧
      ∑' i, Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          (DifferentialForm.toFunction (evenSigForm g o i).1 p ^ 2 +
            metricExteriorInnerAt g p ((evenSigForm g o i).2 p) ((evenSigForm g o i).2 p)) ≤
        C * t ^ (-(3 : ℝ) / 2) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_evenSig_zeroForm_heatDiag_le3 g o
  obtain ⟨C₂, hC₂, h₂⟩ := exists_evenSig_twoForm_heatDiag_le3 g o
  refine ⟨C₀ + C₂ / 2, by positivity, fun t ht ht1 p => ?_⟩
  obtain ⟨hs₀, hb₀⟩ := h₀ t ht ht1 p
  obtain ⟨hs₂, hb₂⟩ := h₂ t ht ht1 p
  have hs : HasSum (fun i => Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
      (DifferentialForm.toFunction (evenSigForm g o i).1 p ^ 2 +
        metricExteriorInnerAt g p ((evenSigForm g o i).2 p) ((evenSigForm g o i).2 p)))
      ((∑' i, Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          DifferentialForm.toFunction (evenSigForm g o i).1 p ^ 2) +
        (1 / 2) * ∑' i, Real.exp (-(evenSigEigenvalue g o i ^ 2) * t) *
          (twoFormMetricData g p).inner ((evenSigForm g o i).2 p) ((evenSigForm g o i).2 p)) := by
    convert hs₀.add (hs₂.mul_left (1 / 2)) using 1
    funext i
    rw [hd_twoFormMetricData_inner]
    ring
  refine ⟨hs.tsum_eq ▸ hs, ?_⟩
  rw [hs.tsum_eq]
  nlinarith [Real.rpow_nonneg ht.le (-(3 : ℝ) / 2)]

end Final

end HeatDiag

end IndexTheory

end
