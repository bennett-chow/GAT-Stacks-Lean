import Continuation.SignatureTransportMetric.ChartCovariant
import Continuation.SignatureEndpointTransport.All

/-! Original metric conservation for original chart parallel sections. -/
noncomputable section
open Bundle Set Function Filter Manifold
open scoped Topology Manifold ContDiff BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
namespace DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

omit [Module.Finite ℝ E] [IsManifold I ∞ M] in
private theorem extChartAt_target_subset_interior_of_boundaryless [I.Boundaryless]
    (α : M) : (extChartAt I α).target ⊆ interior (extChartAt I α).target := by
  rw [(isOpen_extChartAt_target α).interior_eq]

theorem parallel_transport_preserves_inner_product [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    {N : ℕ} (hN : 2 ≤ N) (hγ : ContMDiff 𝓘(ℝ, ℝ) I (N : ℕ∞) γ)
    {lo hi : ℝ}
    (V W : ∀ t, TangentSpace I (γ t))
    (hVdiff : ∀ t ∈ Set.Icc lo hi,
      DifferentiableAt ℝ (chartRepAt (I := I) γ V t) t)
    (hWdiff : ∀ t ∈ Set.Icc lo hi,
      DifferentiableAt ℝ (chartRepAt (I := I) γ W t) t)
    (hVpar : ∀ t ∈ Set.Icc lo hi, covDerivAlong (I := I) g γ V t = 0)
    (hWpar : ∀ t ∈ Set.Icc lo hi, covDerivAlong (I := I) g γ W t = 0) :
    ∀ t ∈ Set.Icc lo hi,
      g.inner (γ t) (V t) (W t) = g.inner (γ lo) (V lo) (W lo) := by
  classical
  set f : ℝ → ℝ := fun t => g.inner (γ t) (V t) (W t) with hf_def
  have hlocal : ∀ t₀ ∈ Set.Icc lo hi, HasDerivAt f 0 t₀ := by
    intro t₀ ht₀
    set α : M := γ t₀ with hα_def
    set Vrep : ℝ → E := chartRepAt (I := I) γ V t₀ with hVrep_def
    set Wrep : ℝ → E := chartRepAt (I := I) γ W t₀ with hWrep_def
    have hbase_t₀ : γ t₀ ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet]; exact mem_chart_source H (γ t₀)
    have hbaseSet_open : IsOpen (trivializationAt E (TangentSpace I) α).baseSet :=
      (trivializationAt E (TangentSpace I) α).open_baseSet
    have hsrc_open : IsOpen {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet} :=
      hbaseSet_open.preimage hγ.continuous
    have hsrc_mem : {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet} ∈ 𝓝 t₀ :=
      hsrc_open.mem_nhds hbase_t₀
    have hVround : ∀ s ∈ {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet},
        (trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Vrep s) = V s := by
      intro s hs
      simpa [hVrep_def, chartRepAt_apply] using
        (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hs (V s)
    have hWround : ∀ s ∈ {s : ℝ | γ s ∈ (trivializationAt E (TangentSpace I) α).baseSet},
        (trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Wrep s) = W s := by
      intro s hs
      simpa [hWrep_def, chartRepAt_apply] using
        (trivializationAt E (TangentSpace I) α).symmL_continuousLinearMapAt (R := ℝ) hs (W s)
    have hf_eq : f =ᶠ[𝓝 t₀]
        fun s => AlongCurve.chartGramAlongCurve (I := I) g α γ Vrep Wrep s := by
      filter_upwards [hsrc_mem] with s hs
      have hVs := hVround s hs
      have hWs := hWround s hs
      have hfs : f s = g.inner (γ s)
          ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Vrep s))
          ((trivializationAt E (TangentSpace I) α).symmL ℝ (γ s) (Wrep s)) := by
        rw [hf_def]; rw [hVs, hWs]
      rw [hfs, inner_eq_chartGramOnE_bilinear_on_baseSet (I := I) g α (Vrep s) (Wrep s)]
      rw [AlongCurve.chartGramAlongCurve_def]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      have hinv : (extChartAt I α).symm (chartCurve (I := I) α γ s) = γ s := by
        rw [chartCurve_def]
        refine (extChartAt I α).left_inv ?_
        rw [extChartAt_source]
        rw [TangentBundle.trivializationAt_baseSet] at hs
        exact hs
      rw [DifferentialGeometry.Geometry.Operator.chartGramOnE_def, hinv]
    have hu_hasDerivAt : HasDerivAt (chartCurve (I := I) α γ)
        (deriv (chartCurve (I := I) α γ) t₀) t₀ := by
      have hcd : ContDiffAt ℝ (N : ℕ∞) (chartCurve (I := I) α γ) t₀ := by
        have hmdiff : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (N : ℕ∞) ((extChartAt I α) ∘ γ) t₀ := by
          have hφ : ContMDiffAt I 𝓘(ℝ, E) (N : ℕ∞) (extChartAt I α) (γ t₀) :=
            (contMDiffAt_extChartAt (I := I) (x := α) (n := ∞)).of_le (by exact_mod_cast le_top)
          exact hφ.comp t₀ (hγ.contMDiffAt)
        exact contMDiffAt_iff_contDiffAt.mp hmdiff
      exact (hcd.differentiableAt (by exact_mod_cast (show N ≠ 0 by omega))).hasDerivAt
    have hmem_int : chartCurve (I := I) α γ t₀ ∈ interior (extChartAt I α).target := by
      have hxsrc : γ t₀ ∈ (extChartAt I α).source := by
        rw [extChartAt_source]; exact mem_chart_source H (γ t₀)
      exact
        extChartAt_target_subset_interior_of_boundaryless
        (I := I) α ((extChartAt I α).map_source hxsrc)
    have hVrep_hasDerivAt : HasDerivAt Vrep (deriv Vrep t₀) t₀ := (hVdiff t₀ ht₀).hasDerivAt
    have hWrep_hasDerivAt : HasDerivAt Wrep (deriv Wrep t₀) t₀ := (hWdiff t₀ ht₀).hasDerivAt
    have hgram := AlongCurve.chartGramAlongCurve_hasDerivAt_covariant (I := I) g α γ Vrep Wrep
      (uPrime := fun _ => deriv (chartCurve (I := I) α γ) t₀)
      (Vprime := fun _ => deriv Vrep t₀)
      (Wprime := fun _ => deriv Wrep t₀)
      hu_hasDerivAt hmem_int hVrep_hasDerivAt hWrep_hasDerivAt
    have hcorrV :
        deriv Vrep t₀ +
          chartChristoffelContraction (I := I) g α
            (deriv (chartCurve (I := I) α γ) t₀) (Vrep t₀)
            (chartCurve (I := I) α γ t₀) = 0 := by
      have : chartCovDerivAlong (I := I) g α γ Vrep t₀ = 0 := by
        rw [hα_def, hVrep_def]
        exact (covDerivAlong_eq_zero_iff (I := I) g γ V t₀).mp (hVpar t₀ ht₀)
      rw [chartCovDerivAlong_def] at this; exact this
    have hcorrW :
        deriv Wrep t₀ +
          chartChristoffelContraction (I := I) g α
            (deriv (chartCurve (I := I) α γ) t₀) (Wrep t₀)
            (chartCurve (I := I) α γ t₀) = 0 := by
      have : chartCovDerivAlong (I := I) g α γ Wrep t₀ = 0 := by
        rw [hα_def, hWrep_def]
        exact (covDerivAlong_eq_zero_iff (I := I) g γ W t₀).mp (hWpar t₀ ht₀)
      rw [chartCovDerivAlong_def] at this; exact this
    have hderiv0 : HasDerivAt
        (fun s => AlongCurve.chartGramAlongCurve (I := I) g α γ Vrep Wrep s) 0 t₀ := by
      convert hgram using 1
      simp only [hcorrV, hcorrW]
      simp
    exact hderiv0.congr_of_eventuallyEq hf_eq
  have hcont : ContinuousOn f (Set.Icc lo hi) :=
    fun t ht => ((hlocal t ht).continuousAt).continuousWithinAt
  have hderivWithin : ∀ x ∈ Set.Ico lo hi, HasDerivWithinAt f 0 (Set.Ici x) x :=
    fun x hx => (hlocal x (Set.mem_Icc_of_Ico hx)).hasDerivWithinAt
  have hconst : ∀ x ∈ Set.Icc lo hi, f x = f lo :=
    constant_of_has_deriv_right_zero hcont hderivWithin
  intro t ht
  exact hconst t ht


end DifferentialGeometry.Geometry.Riemannian.Variation
