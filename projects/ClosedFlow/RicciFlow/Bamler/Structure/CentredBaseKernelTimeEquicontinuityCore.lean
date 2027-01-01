/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAlmostConeSliceChildren
import RicciFlow.Bamler.Structure.HamiltonChartAssembly

/-! # Time equicontinuity of an offset-pole kernel at chart points (full-dimensional charts)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, lines
7123–7125 (the base-changed kernel convergence). This is the row-level analytic input of the
(β-t) child `CentredBaseKernelTimeEquicontinuityStatement`
(`CentredBaseKernelLimitConvergenceChildren.lean`), for slice convergences whose charts have
full dimension `d = dim E`.

For limit rows `X i` with tolerances tending to zero, a slice convergence `L` at time `t < 0`,
and the kernel `K(p, T - a; ·, ·)` of the row with its pole moved back by `a ≥ 0` (`t < -a`):

* `SliceConvergence.offsetKernel_chart_uniformlySmooth`: in a chart `c` of `N`, on a window
  `(-W, W) × U` whose width `W = offsetKernelWindow r₀ t a` depends only on a curvature-radius
  floor `r₀` on a compact set containing `c⁻¹(closure U)`, the kernel read through
  `chartᵢ ∘ c⁻¹` is eventually uniformly smooth. This is the proof of
  `SliceConvergence.kernel_chart_uniformlySmooth` (`CodimTwoAlmostConeSliceChildren.lean`)
  with the pole time `T - a` in place of `T`, and the space-time family kept. Inputs: the
  proved conjugate chart core `parabolicInteriorChartBoundConjugate` (`ChartCoresAssembly.lean`)
  and the proved Shi-type chart metric bound `ricciFlowChartMetricFamilyBound`
  (`HamiltonChartAssembly.lean`); `ricci_kernel_adjoint` for the conjugate equation; mass one.
* `EventuallyUniformlySmoothOn.exists_time_lipschitz_two`: a uniform Lipschitz bound in time
  between any two times of a compact window.
* `SliceConvergence.offsetKernel_time_equicontinuous`: for compact `K ⊆ N` there is `η₁ > 0`
  such that along every sequence of indices tending to infinity, at points `xₙ ∈ K` and times
  `σₙ → σ` in `[-η₁, η₁]`, the kernel differences at times `T + t + σₙ` and `T + t + σ` tend to
  zero. Subsequence argument: a further subsequence of `xₙ` converges in `K`; around the limit
  take a chart ball; there the time-Lipschitz bound applies.

No `hBoot`, Box210 nullity, `Thm214Nash`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.ParabolicInterior
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## Generic estimates -/

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Uniform Lipschitz bound in time between two times.** A uniformly smooth family on an
open `W ⊇ [-b, b] × Q` (`Q` compact) is eventually Lipschitz in time there. -/
theorem EventuallyUniformlySmoothOn.exists_time_lipschitz_two {W : Set (ℝ × V)}
    (hW : IsOpen W) {H : ℕ → ℝ × V → ℝ} (h : EventuallyUniformlySmoothOn W H) {b : ℝ}
    {Q : Set V} (hQ : IsCompact Q) (hbQ : Icc (-b) b ×ˢ Q ⊆ W) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ σ ∈ Icc (-b) b, ∀ σ' ∈ Icc (-b) b, ∀ w ∈ Q,
      |H n (σ, w) - H n (σ', w)| ≤ C * |σ - σ'| := by
  have hS : IsCompact (Icc (-b) b ×ˢ Q) := isCompact_Icc.prod hQ
  obtain ⟨C₁, hC₁⟩ := h.2 _ hS hbQ 1
  refine ⟨C₁, ?_⟩
  filter_upwards [hC₁, h.1] with n h1 hsm σ hσ σ' hσ' w hw
  have hs : Convex ℝ (Icc (-b) b ×ˢ ({w} : Set V)) :=
    (convex_Icc _ _).prod (convex_singleton w)
  have hsW : Icc (-b) b ×ˢ ({w} : Set V) ⊆ W := fun p hp =>
    hbQ ⟨hp.1, by rw [mem_singleton_iff.mp hp.2]; exact hw⟩
  have hd : ∀ p ∈ Icc (-b) b ×ˢ ({w} : Set V),
      HasFDerivWithinAt (H n) (fderiv ℝ (H n) p) (Icc (-b) b ×ˢ ({w} : Set V)) p :=
    fun p hp => ((hsm.contDiffAt (hW.mem_nhds (hsW hp))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hbd : ∀ p ∈ Icc (-b) b ×ˢ ({w} : Set V), ‖fderiv ℝ (H n) p‖ ≤ C₁ :=
    fun p hp => by
      have := h1 p ⟨hp.1, by rw [mem_singleton_iff.mp hp.2]; exact hw⟩
      rwa [norm_iteratedFDeriv_one] at this
  have key := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbd
    (x := (σ', w)) (y := (σ, w)) ⟨hσ', mem_singleton w⟩ ⟨hσ, mem_singleton w⟩
  have hn : ‖((σ, w) : ℝ × V) - (σ', w)‖ = |σ - σ'| := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero,
      max_eq_left (norm_nonneg _), Real.norm_eq_abs]
  rw [hn, Real.norm_eq_abs] at key
  exact key

end Generic

/-! ## The offset-pole kernel on the rows -/

/-- The window width `ρ²`, `ρ = min(r₀/2, 1, (-a - t)/2)`, of the offset-pole kernel. -/
def offsetKernelWindow (r₀ t a : ℝ) : ℝ := (min (r₀ / 2) (min 1 ((-a - t) / 2))) ^ 2

theorem offsetKernelWindow_pos {r₀ t a : ℝ} (hr₀ : 0 < r₀) (hta : t < -a) :
    0 < offsetKernelWindow r₀ t a := by
  unfold offsetKernelWindow
  have : 0 < min (r₀ / 2) (min 1 ((-a - t) / 2)) :=
    lt_min (half_pos hr₀) (lt_min one_pos (by linarith))
  positivity

variable {Y : ℝ}

/-- The kernel density with an earlier pole has `L¹` norm at most one on every set, at earlier
times. -/
theorem LimitRow.kernel_setLIntegral_abs_le_of_pole (Z : LimitRow.{u} E Y) {θ τ : ℝ}
    (hθ : θ ≤ Z.T) (hτ : τ ∈ Ico (splittingStart Z.T Z.tolerance 1) θ) (S : Set Z.M) :
    ∫⁻ x in S, ENNReal.ofReal |Z.K Z.p θ x τ| ∂sliceVolume Z.S.base.metric τ ≤
      ENNReal.ofReal 1 := by
  have hK := Z.heatKernel
  have hpos (x : Z.M) : 0 < Z.K Z.p θ x τ := hK.positive τ θ hτ.1 hτ.2 hθ Z.p x
  have hint : Integrable (fun x => Z.K Z.p θ x τ) (sliceVolume Z.S.base.metric τ) := by
    simpa using hK.integrableEarlier τ θ hτ.1 hτ.2 hθ Z.p (fun _ => 1) continuous_const
  calc ∫⁻ x in S, ENNReal.ofReal |Z.K Z.p θ x τ| ∂sliceVolume Z.S.base.metric τ
      ≤ ∫⁻ x, ENNReal.ofReal |Z.K Z.p θ x τ| ∂sliceVolume Z.S.base.metric τ :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ENNReal.ofReal (Z.K Z.p θ x τ) ∂sliceVolume Z.S.base.metric τ :=
        lintegral_congr fun x => by rw [abs_of_pos (hpos x)]
    _ = ENNReal.ofReal (∫ x, Z.K Z.p θ x τ ∂sliceVolume Z.S.base.metric τ) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => (hpos x).le)).symm
    _ = ENNReal.ofReal 1 := by rw [hK.mass τ θ hτ.1 hτ.2 hθ Z.p]

variable {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type u}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- **The offset-pole kernel read through a chart is uniformly smooth in space-time**, on a
window whose width depends only on the curvature-radius floor `r₀`. -/
theorem SliceConvergence.offsetKernel_chart_uniformlySmooth
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) (hφ : StrictMono φ) (ht : t < 0)
    (hd : d = Module.finrank ℝ E) (L : SliceConvergence X φ t g) {θ : ℕ → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hta : t < -a) (hθ : ∀ i, θ i = (X i).T - a) {K' : Set N} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hrad : ∀ᶠ i in atTop, ∀ z ∈ K', ENNReal.ofReal r₀ ≤
      curvatureRadius (X (φ i)).S (L.chart i z) ((X (φ i)).T + t))
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hUo : IsOpen U) (hUc : IsCompact (closure U)) (hUt : closure U ⊆ c.target)
    (hUK : c.symm '' closure U ⊆ K') :
    EventuallyUniformlySmoothOn
      (Ioo (-offsetKernelWindow r₀ t a) (offsetKernelWindow r₀ t a) ×ˢ U)
      (fun i p => (X (φ i)).K (X (φ i)).p (θ (φ i)) (L.chart i (c.symm p.2))
        ((X (φ i)).T + t + p.1)) := by
  have hlimφ : Tendsto (fun i => (X (φ i)).tolerance) atTop (𝓝 0) :=
    hlim.comp hφ.tendsto_atTop
  set ρ : ℝ := min (r₀ / 2) (min 1 ((-a - t) / 2)) with hρdef
  have hW : offsetKernelWindow r₀ t a = ρ ^ 2 := rfl
  rw [hW]
  have hρ : 0 < ρ := lt_min (half_pos hr₀) (lt_min one_pos (by linarith))
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρa : ρ ≤ (-a - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r₀ / 2 := min_le_left _ _
  have hsq : ρ ^ 2 ≤ ρ := by nlinarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρsqt : ρ ^ 2 ≤ -t / 2 := by linarith
  have htop : ∀ i, (X i).T + t + ρ ^ 2 < θ i := fun i => by rw [hθ i]; linarith
  set Φ : ∀ i, EuclideanSpace ℝ (Fin d) → (X (φ i)).M := fun i w => L.chart i (c.symm w)
    with hΦ
  have hsm : ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z :=
    L.eventually_chart_contMDiffAt hc hUt hUc
  have hinj : ∀ᶠ i in atTop, InjOn (Φ i) (closure U) := L.eventually_chart_injOn hUt hUc
  have hwin := LimitRow.eventually_window_subset_band hlimφ ht hρsqt
  have hD : ∀ᶠ i in atTop, Icc ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2) ⊆
      (X (φ i)).D.carrier :=
    hwin.mono fun i hi => (hi.trans Ioo_subset_Icc_self).trans
      (X (φ i)).band_subset_carrier
  have hcurv : ∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ∀ σ ∈ Icc ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2),
        Real.sqrt (normSq0S ((X (φ i)).S.base.metric σ) (Φ i z) 4
          ((X (φ i)).S.base.rm04 σ (Φ i z))) ≤ A := by
    refine ⟨(r₀ / 2)⁻¹ ^ 2, ?_⟩
    filter_upwards [hrad, hD] with i hi hiD z hz σ hσ
    have hz' : c.symm z ∈ K' := hUK ⟨z, hz, rfl⟩
    have hcr : IsCurvatureRadius (X (φ i)).S (L.chart i (c.symm z)) ((X (φ i)).T + t)
        (r₀ / 2) :=
      isCurvatureRadius_of_lt _ (half_pos hr₀)
        (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (half_lt_self hr₀)).trans_le (hi _ hz'))
    have hρsqr : ρ ^ 2 ≤ (r₀ / 2) ^ 2 := pow_le_pow_left₀ hρ.le hρr 2
    have hσ2 : |σ - ((X (φ i)).T + t)| ≤ (r₀ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    exact hcr.2 σ (hiD hσ) hσ2 _ ((le_of_eq (riemannianEDistOf_self _ _)).trans_lt
      (ENNReal.ofReal_pos.mpr (half_pos hr₀)))
  obtain ⟨hmet, hell⟩ := ricciFlowChartMetricFamilyBound E Y (fun i => X (φ i))
    (fun i => (X (φ i)).T + t) ρ d Φ U c.target (sliceMetricCoord g c) hd hρ hUo hUc
    c.open_target hUt hD hsm hinj (sliceMetricCoord_contDiffOn g hc)
    (fun z hz v hv => sliceMetricCoord_pos g hc hz hv)
    (fun p => L.metric_converges c hc _ hUt hUc p) hcurv
  -- the conjugate heat equation on the window
  have hconj : ∀ᶠ i in atTop,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry fun τ x => (X (φ i)).K (X (φ i)).p (θ (φ i)) x τ)
        (Ioo ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2) ×ˢ univ) ∧
      ∀ σ ∈ Ioo ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2), ∀ x,
        HasDerivAt (fun τ => (X (φ i)).K (X (φ i)).p (θ (φ i)) x τ)
          (-sliceLaplacian (X (φ i)).S.base.metric σ
              (fun z => (X (φ i)).K (X (φ i)).p (θ (φ i)) z σ) x +
            metricScalarAt ((X (φ i)).S.base.metric σ) x *
              (X (φ i)).K (X (φ i)).p (θ (φ i)) x σ) σ := by
    filter_upwards [hwin] with i hi
    set Z := X (φ i) with hZ
    have hθT : θ (φ i) ≤ Z.T := by rw [hθ]; linarith
    have hsub : Ioo (Z.T + t - ρ ^ 2) (Z.T + t + ρ ^ 2) ⊆
        Ico (splittingStart Z.T Z.tolerance 1) (θ (φ i)) := fun σ hσ =>
      ⟨(hi (Ioo_subset_Icc_self hσ)).1.le, hσ.2.trans (htop (φ i))⟩
    have hstθ : splittingStart Z.T Z.tolerance 1 < θ (φ i) :=
      (hi ⟨le_rfl, by linarith⟩).1.trans (by linarith [htop (φ i)])
    refine ⟨(Z.heatKernel.smooth.contMDiffOn_fixed_pole hθT Z.p).mono
      (prod_mono hsub subset_rfl), fun σ hσ x => ?_⟩
    have hσ' := hsub hσ
    have hσa : splittingStart Z.T Z.tolerance 1 < σ := (hi (Ioo_subset_Icc_self hσ)).1
    have h := ricci_kernel_adjoint Z.S Z.isSolutionOn Z.start_lt Z.window Z.regularSlab
      Z.locallySmooth Z.heatKernel ⟨hstθ, hθT⟩ hσ' Z.p x
    exact h.hasDerivAt (Icc_mem_nhds hσa hσ'.2)
  -- the local `L¹` bound
  have hL1 : ∀ K'' ⊆ U, IsCompact K'' → ∃ B : ℝ, ∀ᶠ i in atTop,
      ∀ σ ∈ Ioo (-ρ ^ 2) (ρ ^ 2),
      ∫⁻ x in Φ i '' K'', ENNReal.ofReal
          |(X (φ i)).K (X (φ i)).p (θ (φ i)) x ((X (φ i)).T + t + σ)|
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).M
          ((X (φ i)).S.base.metric ((X (φ i)).T + t + σ)) ≤ ENNReal.ofReal B := by
    intro K'' _ _
    refine ⟨1, ?_⟩
    filter_upwards [hwin] with i hi σ hσ
    set Z := X (φ i) with hZ
    have hθT : θ (φ i) ≤ Z.T := by rw [hθ]; linarith
    have hτw : Z.T + t + σ ∈ Icc (Z.T + t - ρ ^ 2) (Z.T + t + ρ ^ 2) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    exact Z.kernel_setLIntegral_abs_le_of_pole hθT
      ⟨(hi hτw).1.le, by linarith [hσ.2, htop (φ i)]⟩ _
  exact parabolicInteriorChartBoundConjugate E (fun i => (X (φ i)).M)
    (fun i => (X (φ i)).S.base.metric) (fun i => (X (φ i)).T + t) (ρ ^ 2)
    (fun i τ x => (X (φ i)).K (X (φ i)).p (θ (φ i)) x τ) d Φ U hd hUo hρ2
    (hsm.mono fun i hi z hz => (hi z (subset_closure hz)).contMDiffWithinAt)
    (fun K'' hK''U _ => hinj.mono fun i hi => hi.mono (hK''U.trans subset_closure))
    hmet hell hconj hL1

end RicciFlow.Bamler.Structure
