/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.PengLuInteriorCompactness
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitParabolicCore
import RicciFlow.Geometry.Measure.ChartMass
import DifferentialGeometry.Geometry.Metric.Convergence.EventualPullback

/-! # Interior compactness on one relatively compact comparison domain -/
noncomputable section
open Set Filter Metric MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry.Measure
open RicciFlow.Geometry.LocalFlowLimitAdapter.Parabolic
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [SigmaCompactSpace M] in
private theorem smooth_conjugate_density_subsequence [SecondCountableTopology M]
    {l h : ℝ} (hl : l < h) (U : Opens M) [Nonempty U] [SigmaCompactSpace U]
    {m : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U}
    {m₀ : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) U}
    (hcoef : ParabolicCoefficientConvergence U (h - l)
      (fun n r => m n (h - r)) (fun r => m₀ (h - r))
      (fun n r x => -metricScalarAt (m n (h - r)) x) (fun r x => -metricScalarAt (m₀ (h - r)) x))
    (f : ℕ → ℝ × M → ℝ)
    (hf : ∀ n, ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n) (Ioo l h ×ˢ (U : Set M)))
    (hPDE : ∀ n, ∀ s ∈ Ioo l h, ∀ x : U, HasDerivAt (fun t => f n (t, x.val))
      (-laplacian (LeviCivita (m n s)) (m n s) (fun y : U => f n (s, y.val)) x +
        metricScalarAt (m n s) x * f n (s, x.val)) s)
    (hnonneg : ∀ n, ∀ z ∈ Ioo l h ×ˢ (U : Set M), 0 ≤ f n z)
    (hmass : ∀ n, ∀ s ∈ Ioo l h, letI : MeasurableSpace U := borel U
      (∫⁻ x : U, ENNReal.ofReal (f n (s, x.val)) ∂riemannianVolumeMeasure 𝓘(ℝ, E) U (m n s)) ≤ 1)
    (hweight : ∀ (p : U) {a b : ℝ}, 0 < a → a < b → b < h - l →
      ∀ {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}, IsCompact K →
        K ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y ∈ K,
        δ ≤ chartDensityOnE (m n (h - t)) p ((toEuclidean (E := E)).symm y)) :
    ∃ (τ : ℕ → ℕ) (v : ℝ × M → ℝ), StrictMono τ ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ v (Ioo l h ×ˢ (U : Set M)) ∧
      (∀ C, C ⊆ Ioo l h ×ˢ (U : Set M) → IsCompact C →
        TendstoUniformlyOn (fun i => f (τ i)) v atTop C) ∧
      (∀ s ∈ Ioo l h, ∀ x : U, HasDerivAt (fun t => v (t, x.val))
        (-laplacian (LeviCivita (m₀ s)) (m₀ s) (fun y : U => v (s, y.val)) x +
          metricScalarAt (m₀ s) x * v (s, x.val)) s) ∧
      ∀ z ∈ Ioo l h ×ˢ (U : Set M), 0 ≤ v z := by
  let θ := Homeomorph.subLeft h
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.sub contDiff_id
  have hθs_eq (r : ℝ) : θ.symm r = h - r := by
    change -r + h = h - r
    ring
  have hθs : ContDiff ℝ ∞ θ.symm := by
    rw [show (θ.symm : ℝ → ℝ) = (fun r => h - r) from funext hθs_eq]
    exact contDiff_const.sub contDiff_id
  have hwindow : θ ⁻¹' Ioo 0 (h - l) = Ioo l h := by
    ext s
    change (0 < h - s ∧ h - s < h - l) ↔ (l < s ∧ s < h)
    constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith
  have htime {r : ℝ} (hr : r ∈ Ioo 0 (h - l)) : h - r ∈ Ioo l h :=
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hf' (n : ℕ) : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n)
      ((θ ⁻¹' Ioo 0 (h - l)) ×ˢ (U : Set M)) := by rw [hwindow]; exact hf n
  have hEq : ∀ n, ∀ r ∈ Ioo 0 (h - l), ∀ x : U,
      HasDerivAt (fun q => f n (θ.symm q, x.val))
        (laplacian (LeviCivita (m n (h - r))) (m n (h - r))
          (fun y : U => f n (θ.symm r, y.val)) x +
          -metricScalarAt (m n (h - r)) x * f n (θ.symm r, x.val)) r := by
    intro n r hr x
    simp only [hθs_eq]
    have hd := (hPDE n (h - r) (htime hr) x).comp r ((hasDerivAt_id' r).const_sub h)
    exact hd.congr_deriv (by ring)
  have hbound (p : U) {a₀ a b R r : ℝ} (x₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (ha₀ : 0 < a₀) (ha₀a : a₀ < a) (hab : a < b) (hb : b < h - l) (hR : 0 < R)
      (hR1 : R ≤ 1) (hrR : r < R)
      (hball : closedBall x₀ R ⊆ (toEuclidean (E := E)).symm ⁻¹' (extChartAt 𝓘(ℝ, E) p).target) :
      ∃ A : ℝ≥0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ∀ y ∈ closedBall x₀ r,
        |f n ((timeSpacetimeChart 𝓘(ℝ, E) θ U p).symm (t, y))| ≤ A := by
    have hwin {t : ℝ} (ht : t ∈ Icc a₀ b) : h - t ∈ Ioo l h :=
      htime ⟨ha₀.trans_le ht.1, ht.2.trans_lt hb⟩
    obtain ⟨δ, hδ, hδn⟩ := hweight p ha₀ (ha₀a.trans hab) hb (isCompact_closedBall x₀ R) hball
    have hKt : (toEuclidean (E := E)) ⁻¹' closedBall x₀ R ⊆ (extChartAt 𝓘(ℝ, E) p).target := by
      intro w hw
      have hw' := hball hw
      change (toEuclidean (E := E)).symm ((toEuclidean (E := E)) w) ∈
        (extChartAt 𝓘(ℝ, E) p).target at hw'
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using hw'
    refine exists_eventual_bound_of_chart_mass hθs hcoef f hf' hEq p x₀
      ha₀ ha₀a hab hb hR hR1 hrR hball
      (fun n t y => chartDensityOnE (m n (h - t)) p ((toEuclidean (E := E)).symm y)) hδ zero_le_one
      (Eventually.of_forall fun n t ht y _ => ?_)
      (hδn.mono fun n hn t ht y hy => hn t ht y (ball_subset_closedBall hy))
      (Eventually.of_forall fun n t ht => ?_)
    · rw [timeSpacetimeChart_symm_apply, hθs_eq]
      exact hnonneg n _ ⟨hwin ht, ((extChartAt 𝓘(ℝ, E) p).symm ((toEuclidean (E := E)).symm y)).2⟩
    · let : MeasurableSpace U := borel U
      let : BorelSpace U := ⟨rfl⟩
      have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (fun y : U => f n (h - t, y.val)) :=
        (hf n).comp_contMDiff (contMDiff_const.prodMk contMDiff_subtype_val) fun y => ⟨hwin ht, y.2⟩
      have hm := lintegral_euclidean_chartDensity_le (m n (h - t)) p (isCompact_closedBall x₀ R)
        hKt ball_subset_closedBall (fun y : U => f n (h - t, y.val)) hsmooth.continuous.measurable
      simpa only [timeSpacetimeChart_symm_apply, hθs_eq, ENNReal.ofReal_one] using
        hm.trans (hmass n (h - t) (hwin ht))
  obtain ⟨τ, v, hτ, hv, _, hconv, _, hvEq, hv0⟩ := exists_smooth_limit_of_parabolic_family U θ
    hθ hθs (sub_pos.mpr hl) hcoef f hf' hEq hbound
  rw [hwindow] at hv hconv hv0
  refine ⟨τ, v, hτ, hv, hconv, fun s hs x => ?_, hv0 hnonneg⟩
  have hr : h - s ∈ Ioo 0 (h - l) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hd := (hvEq (h - s) hr x).comp s ((hasDerivAt_id' s).const_sub h)
  simp only [Function.comp_def, hθs_eq, sub_sub_cancel] at hd
  exact hd.congr_deriv (by ring)

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [CompactSpace N]

/-- On each relatively compact open set, a subsequence of the actual pulled
back closed kernels has a smooth nonnegative conjugate heat limit. Its equation
uses the restriction of the original limit metric to the open set. -/
theorem InnerKernelComparison.exists_local_density_limit
    {l h : ℝ} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞} {K : ℕ → KernelFunction N}
    (H : InnerKernelComparison l h G g Φ) (hl : l < h) (hG : IsRicciFlowOn G (Icc l h))
    (hg : ∀ j, IsRicciFlowOn (g j) (Icc l h))
    (hK : ∀ j s, s ∈ Ioo l h → IsEvolvingHeatKernel (g j) s h (K j))
    (p : M) (σ : ℕ → ℕ) (hσ : StrictMono σ) (U : Opens M) [Nonempty U]
    (hU : IsCompact (closure (U : Set M))) :
    ∃ (τ : ℕ → ℕ) (v : ℝ × M → ℝ), StrictMono τ ∧
      ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ v (Ioo l h ×ˢ (U : Set M)) ∧
      (∀ C, C ⊆ Ioo l h ×ˢ (U : Set M) → IsCompact C →
        TendstoUniformlyOn
          (fun i z => K (σ (τ i)) (Φ (σ (τ i)) p) h (Φ (σ (τ i)) z.2) z.1) v atTop C) ∧
      (∀ s ∈ Ioo l h, ∀ x : U, HasDerivAt (fun t => v (t, x.val))
        (-laplacian (LeviCivita ((G s).restrictOpen U)) ((G s).restrictOpen U)
          (fun y : U => v (s, y.val)) x +
          metricScalarAt ((G s).restrictOpen U) x * v (s, x.val)) s) ∧
      ∀ z ∈ Ioo l h ×ˢ (U : Set M), 0 ≤ v z := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact E M
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen 𝓘(ℝ, E) U.isOpen)
  obtain ⟨n₀, hn₀⟩ := H.restrictOpen_tail U hU p σ hσ
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1
    (hσ.tendsto_atTop.eventually (H.eventually_isSolutionOn_restrictOpen hl U hU hg))
  let offset := max n₀ n₁
  let j (n : ℕ) := σ (n + offset)
  have hj : StrictMono j := fun _ _ hab => hσ (Nat.add_lt_add_right hab _)
  have hn₀le (n : ℕ) : n₀ ≤ n + offset := (le_max_left _ _).trans (Nat.le_add_left _ _)
  have hn₁le (n : ℕ) : n₁ ≤ n + offset := (le_max_right _ _).trans (Nat.le_add_left _ _)
  have hsource (n : ℕ) : (U : Set M) ⊆ (Φ (j n)).source :=
    subset_closure.trans (hn₀ _ (hn₀le n)).2.1
  let m (n : ℕ) (s : ℝ) := (H.extensionMetric (j n) s).restrictOpen U
  let m₀ (s : ℝ) := (G s).restrictOpen U
  let R := H.reference.restrictOpen U
  have hm (n : ℕ) : IsSolutionOn
      ({ base.metric := m n } : SolutionOn (RealTimeInterval.closed l h hl.le)) :=
    hn₁ _ (hn₁le n)
  have hm₀ : IsSolutionOn
      ({ base.metric := m₀ } : SolutionOn (RealTimeInterval.closed l h hl.le)) :=
    isSolutionOn_restrictOpen _ (isSolutionOn_closed_of_isRicciFlowOn hl hG) U
  have hconv (C : Set U) (hC : IsCompact C) (d : ℕ) (η : ℝ) (hη : 0 < η) :
      ∃ A : ℕ, ∀ n ≥ A, ∀ s ∈ Icc l h, metricDerivNormSupOn C d (m n s) (m₀ s) R < η :=
    eventually_atTop.1 (H.restrictOpen_jets U j hj C hC d η hη)
  let F (n : ℕ) (x : U) := Φ (j n) x.val
  have hF (n : ℕ) : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F n) :=
    PartialDiffeomorph.isLocalDiffeomorph_restrict_open_of_eqOn (Φ (j n))
      (hsource n) (fun _ _ => rfl)
  have hinj (n : ℕ) : Function.Injective (F n) := fun x y hxy =>
    Subtype.ext ((Φ (j n)).injOn (hsource n x.2) (hsource n y.2) hxy)
  have hdiff (n : ℕ) (x : U) (v : TangentSpace 𝓘(ℝ, E) x) :
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F n) x v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ (j n)) x.val v := by
    change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ((Φ (j n) : M → N) ∘ (Subtype.val : U → M)) x v = _
    have hΦ := ((Φ (j n)).contMDiffOn_toFun.contMDiffAt ((Φ (j n)).open_source.mem_nhds
      (hsource n x.2))).mdifferentiableAt (by simp)
    have hc := mfderiv_comp x hΦ (hasMFDerivAt_subtype_val U x).mdifferentiableAt
    rw [mfderiv_subtype_val] at hc
    exact congrArg (fun L => L v) hc
  have hmetric (n : ℕ) (s : ℝ) (hs : s ∈ Icc l h) :
      m n s = localPullMetric (g (j n) s) (F n) (hF n) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner, hdiff, hdiff]
    exact (hn₀ _ (hn₀le n)).2.2 s hs x v w
  let f (n : ℕ) (z : ℝ × M) := K (j n) (Φ (j n) p) h (Φ (j n) z.2) z.1
  have hf (n : ℕ) : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (f n) (Ioo l h ×ˢ (U : Set M)) := by
    have hk := (actual_closed_kernel_interior (hg (j n)) (hK (j n)) (Φ (j n) p)).1
    exact hk.comp (contMDiffOn_fst.prodMk ((Φ (j n)).contMDiffOn_toFun.comp contMDiffOn_snd
      fun z hz => hsource n hz.2)) (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hPDE (n : ℕ) (s : ℝ) (hs : s ∈ Ioo l h) (x : U) : HasDerivAt (fun t => f n (t, x.val))
      (-laplacian (LeviCivita (m n s)) (m n s) (fun y : U => f n (s, y.val)) x +
        metricScalarAt (m n s) x * f n (s, x.val)) s := by
    rw [hmetric n s (Ioo_subset_Icc_self hs)]
    exact (actual_closed_kernel_pullback_interior (hg (j n)) (hK (j n)) (Φ (j n) p)
      (F n) (hF n) (hinj n)).2.1 s hs x
  have hmass (n : ℕ) (s : ℝ) (hs : s ∈ Ioo l h) : letI : MeasurableSpace U := borel U
      (∫⁻ x : U, ENNReal.ofReal (f n (s, x.val))
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) U (m n s)) ≤ 1 := by
    rw [hmetric n s (Ioo_subset_Icc_self hs)]
    exact (actual_closed_kernel_pullback_interior (hg (j n)) (hK (j n)) (Φ (j n) p)
      (F n) (hF n) (hinj n)).2.2.2 s hs
  obtain ⟨τ, v, hτ, hv, hlim, hvEq, hv0⟩ := smooth_conjugate_density_subsequence hl U
    (parabolicCoefficientConvergence_of_ricci_flow_solutions hl U m m₀ hm hm₀ R hconv) f hf hPDE
    (fun n z hz => ((hK (j n) z.1 hz.1).positive z.1 h le_rfl hz.1.2 le_rfl
      (Φ (j n) p) (Φ (j n) z.2)).le) hmass
    (fun q _ _ ha hab hb Q hQ hQt =>
      exists_eventual_backward_chartDensity_lower_bound hl U m m₀ hm₀ R hconv q ha hab hb hQ hQt)
  exact ⟨fun n => τ n + offset, v, fun _ _ hab => Nat.add_lt_add_right (hτ hab) _,
    hv, hlim, hvEq, hv0⟩

end RicciFlow.VolumeDichotomy
