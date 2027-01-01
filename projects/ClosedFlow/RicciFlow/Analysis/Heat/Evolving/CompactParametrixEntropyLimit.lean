/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CompactNormalParametrixBlowup
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Integration.Measure.NormalBallRescaling
import RicciFlow.Analysis.Integration.GaussianMoment
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Uniform entropy limit of the actual finite normal parametrix

The time and pole vary over a compact slab. The signed finite parametrix is
clipped inside its entropy, while its actual source volume is preserved. The
normal-coordinate proof retains both the Gram density and the earlier-volume
ratio. It uses one fixed smooth metric family and its actual finite atlas.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold ENNReal InnerProductSpace Uniformity
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem gaussian_negMulLog_bound (v : E) {A C H : ℝ}
    (hA : |A| ≤ C) (hH : |Real.negMulLog (max 0 A)| ≤ H) :
    |Real.negMulLog (max 0 (Real.exp (-‖v‖ ^ 2 / 4) * A))| ≤
      Real.exp (-‖v‖ ^ 2 / 4) * (C * (‖v‖ ^ 2 / 4) + H) := by
  let G : ℝ := Real.exp (-‖v‖ ^ 2 / 4)
  have hG : 0 < G := Real.exp_pos _
  have hmax : max 0 (G * A) = G * max 0 A := by
    rw [mul_max_of_nonneg _ _ hG.le, mul_zero]
  have hC : max 0 A ≤ C := (max_le_iff.mpr ⟨abs_nonneg A, le_abs_self A⟩).trans hA
  have hlog : Real.negMulLog G = G * (‖v‖ ^ 2 / 4) := by
    dsimp only [G, Real.negMulLog]
    rw [Real.log_exp]
    ring
  change |Real.negMulLog (max 0 (G * A))| ≤ G * (C * (‖v‖ ^ 2 / 4) + H)
  rw [hmax, Real.negMulLog_mul, hlog]
  calc
    |max 0 A * (G * (‖v‖ ^ 2 / 4)) + G * Real.negMulLog (max 0 A)|
        ≤ |max 0 A * (G * (‖v‖ ^ 2 / 4))| +
          |G * Real.negMulLog (max 0 A)| := abs_add_le _ _
    _ = max 0 A * (G * (‖v‖ ^ 2 / 4)) + G * |Real.negMulLog (max 0 A)| := by
      rw [abs_of_nonneg (by positivity), abs_mul, abs_of_pos hG]
    _ ≤ C * (G * (‖v‖ ^ 2 / 4)) + G * H :=
      add_le_add (mul_le_mul_of_nonneg_right hC (by positivity))
        (mul_le_mul_of_nonneg_left hH hG.le)
    _ = G * (C * (‖v‖ ^ 2 / 4) + H) := by ring

omit [I.Boundaryless] [T2Space M] in
private theorem uniform_amplitude_entropy_bounds
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {Q : ℝ → M → ℝ} {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g Q J₀ J) (N : ℕ)
    {c b : ℝ} (hcbJ : Icc c b ⊆ J) (cap : ℝ) :
    ∃ C ≥ 0, ∃ H ≥ 0, ∀ τ ∈ Icc 0 cap, ∀ t ∈ Icc c b, ∀ y x : M,
      |normalParametrixAmplitude g d.coefficients d.domain d.radius N
        (t - τ) (t, y, x)| ≤ C ∧
      |Real.negMulLog (max 0 (normalParametrixAmplitude g d.coefficients d.domain
        d.radius N (t - τ) (t, y, x)))| ≤ H := by
  let A (w : ℝ × (ℝ × (M × M))) :=
    normalParametrixAmplitude g d.coefficients d.domain d.radius N
      (w.2.1 - w.1) w.2
  let S : Set (ℝ × (ℝ × (M × M))) := Icc 0 cap ×ˢ (Icc c b ×ˢ univ)
  have hcompact : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
  have hA : ContinuousOn A S :=
    (contMDiffOn_normalParametrixAmplitude g d.coefficients d.isOpen_domain d.base
      d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j)
      d.cutoff_zero).continuousOn.comp
      ((continuous_snd.fst.sub continuous_fst).prodMk continuous_snd).continuousOn
      (fun w hw => d.full_base w.2.1 (hcbJ hw.2.1) w.2.2.1)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hA
  obtain ⟨H, hH⟩ := hcompact.exists_bound_of_continuousOn
    (Real.continuous_negMulLog.comp_continuousOn
      (fun w hw => continuousWithinAt_const.max (hA w hw)))
  refine ⟨max 0 C, le_max_left _ _, max 0 H, le_max_left _ _, ?_⟩
  intro τ hτ t ht y x
  exact ⟨(hC (τ, t, y, x) ⟨hτ, ht, mem_univ _⟩).trans (le_max_right _ _),
    (hH (τ, t, y, x) ⟨hτ, ht, mem_univ _⟩).trans (le_max_right _ _)⟩

private theorem compact_tube_entropy_limit
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J) (hJ : IsOpen J) (hJ₀ : IsOpen J₀)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    {α : M} (T : NormalChartTube basis g J α)
    (hradius : 2 * d.radius < T.radius) (N : ℕ)
    {a c b : ℝ} (hac : a < c) (habJ : Icc a b ⊆ J) (habJ₀ : Icc a b ⊆ J₀)
    {C : Set (ℝ × M)} (hC : IsCompact C) (hCbase : C ⊆ T.base)
    (hCtime : C ⊆ Icc c b ×ˢ univ) :
    TendstoUniformlyOn
      (fun τ (p : ℝ × M) =>
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          ∫ y, Real.negMulLog (max 0
            (normalizedTerminalDensity (Module.finrank ℝ E)
              (atlasParametrix basis g J₀ J d N) p.2 p.1 τ y))
            ∂sliceVolume g (p.1 - τ))
      (fun _ => (Module.finrank ℝ E : ℝ) / 2)
      (𝓝[Ioc (0 : ℝ) (c - a)] 0) C := by
  have hρ := d.radius_pos
  let L := 𝓝[Ioc (0 : ℝ) (c - a)] 0
  let Y (p : ℝ × M) (v : E) := expMap (g p.1) p.2
    (orthonormalFrameVector basis (coordinateMetricFrame g α) p v)
  let Z (τ : ℝ) (p : ℝ × M) (v : E) :=
    normalizedTerminalDensity (Module.finrank ℝ E)
      (atlasParametrix basis g J₀ J d N) p.2 p.1 τ (Y p (Real.sqrt τ • v))
  let B (τ : ℝ) (p : ℝ × M) (v : E) :=
    normalCoordinateDensity basis (coordinateMetricFrame g α) g p (Real.sqrt τ • v) *
      riemannianVolumeDensity (g p.1) (g (p.1 - τ)) (Y p (Real.sqrt τ • v))
  let R (τ : ℝ) := 2 * d.radius / Real.sqrt τ
  let F (τ : ℝ) (p : ℝ × M) (v : E) :=
    (Metric.closedBall (0 : E) (R τ)).indicator
      (fun v => B τ p v * Real.negMulLog (max 0 (Z τ p v))) v
  let G (v : E) := Real.exp (-‖v‖ ^ 2 / 4)
  let c₀ := (4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ) / 2)
  have htimes {τ : ℝ} (hτ : τ ∈ Icc 0 (c - a)) {p : ℝ × M} (hp : p ∈ C) :
      p.1 ∈ Icc a b ∧ p.1 - τ ∈ Icc a b := by
    have ht := (hCtime hp).1
    constructor <;> constructor <;> linarith [hτ.1, hτ.2, ht.1, ht.2]
  have hcbJ : Icc c b ⊆ J := fun t ht => habJ ⟨hac.le.trans ht.1, ht.2⟩
  obtain ⟨CA, hCA0, HA, hHA0, hA⟩ :=
    uniform_amplitude_entropy_bounds basis g d N hcbJ (c - a)
  let S : Set (ℝ × ((ℝ × M) × E)) :=
    Icc 0 (c - a) ×ˢ (C ×ˢ Metric.closedBall 0 (2 * d.radius))
  let B₀ (w : ℝ × ((ℝ × M) × E)) :=
    normalCoordinateDensity basis (coordinateMetricFrame g α) g w.2.1 w.2.2 *
      riemannianVolumeDensity (g w.2.1.1) (g (w.2.1.1 - w.1)) (Y w.2.1 w.2.2)
  have hS : IsCompact S := isCompact_Icc.prod (hC.prod (isCompact_closedBall _ _))
  have hB₀ : ContinuousOn B₀ S := (T.volume_density_continuousOn hg).mono (by
    intro w hw
    exact ⟨hCbase hw.2.1, Metric.closedBall_subset_ball hradius hw.2.2,
      habJ₀ (htimes hw.1 hw.2.1).1, habJ₀ (htimes hw.1 hw.2.1).2⟩)
  obtain ⟨CB₀, hCB₀⟩ := hS.exists_bound_of_continuousOn hB₀
  let CB := max 0 CB₀
  have hCB0 : 0 ≤ CB := le_max_left _ _
  have hscaled {τ : ℝ} (hτ : 0 < τ) {v : E} (hv : v ∈ Metric.closedBall 0 (R τ)) :
      Real.sqrt τ • v ∈ Metric.closedBall 0 (2 * d.radius) := by
    have hroot := Real.sqrt_pos.mpr hτ
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hroot]
    have hv' : ‖v‖ ≤ 2 * d.radius / Real.sqrt τ := by
      simpa only [R, Metric.mem_closedBall, dist_zero_right] using hv
    simpa only [mul_comm] using (le_div_iff₀ hroot).mp hv'
  have hBbound {τ : ℝ} (hτ : τ ∈ Ioc 0 (c - a)) {p : ℝ × M} (hp : p ∈ C)
      {v : E} (hv : v ∈ Metric.closedBall 0 (R τ)) : |B τ p v| ≤ CB := by
    exact (hCB₀ (τ, p, Real.sqrt τ • v)
      ⟨⟨hτ.1.le, hτ.2⟩, hp, hscaled hτ.1 hv⟩).trans (le_max_right _ _)
  have hZeq {τ : ℝ} (hτ : 0 < τ) {p : ℝ × M} (hp : p ∈ C)
      {v : E} (hv : v ∈ Metric.closedBall 0 (R τ)) :
      Z τ p v = G v * normalParametrixAmplitude g d.coefficients d.domain d.radius N
        (p.1 - τ) (p.1, Y p (Real.sqrt τ • v), p.2) := by
    have hdist : (riemannianEDistOf (g p.1) (Y p (Real.sqrt τ • v)) p.2).toReal =
        Real.sqrt τ * ‖v‖ := by
      rw [riemannianEDistOf_comm, T.radial_distance p (hCbase hp) _
        (Metric.closedBall_subset_ball hradius (hscaled hτ hv)),
        ENNReal.toReal_ofReal (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr hτ)]
    dsimp only [Z, normalizedTerminalDensity, terminalDensity, atlasParametrix]
    rw [normalParametrix_normalized_eq g d.coefficients d.domain d.radius N p.1 hτ,
      hdist, mul_pow, Real.sq_sqrt hτ.le]
    congr 2
    field_simp
  let envelope (v : E) := CB * (G v * (CA * (‖v‖ ^ 2 / 4) + HA))
  have henvelope : Integrable envelope := by
    have h0 := RicciFlow.Analysis.Integration.integrable_gaussian (E := E)
      (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 := RicciFlow.Analysis.Integration.integrable_norm_sq_mul_gaussian (E := E)
      (show (0 : ℝ) < 1 / 4 by norm_num)
    have h := ((h2.const_mul (CA / 4)).add (h0.const_mul HA)).const_mul CB
    convert h using 1
    ext v
    dsimp only [envelope, G]
    congr 1
    dsimp only [Pi.add_apply]
    rw [show -(1 / 4) * ‖v‖ ^ 2 = -‖v‖ ^ 2 / 4 by ring]
    ring
  have hbound : ∀ᶠ w : ℝ × (ℝ × M) in L ×ˢ 𝓟 C,
      ∀ᵐ v : E, ‖F w.1 w.2 v‖ ≤ envelope v := by
    rw [eventually_prod_principal_iff]
    filter_upwards [self_mem_nhdsWithin] with τ hτ p hp
    exact Eventually.of_forall (fun v => by
      by_cases hv : v ∈ Metric.closedBall 0 (R τ)
      · simp only [F, Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul]
        have he := gaussian_negMulLog_bound v
          (hA τ ⟨hτ.1.le, hτ.2⟩ p.1 (hCtime hp).1
            (Y p (Real.sqrt τ • v)) p.2).1
          (hA τ ⟨hτ.1.le, hτ.2⟩ p.1 (hCtime hp).1
            (Y p (Real.sqrt τ • v)) p.2).2
        rw [← hZeq hτ.1 hp hv] at he
        exact mul_le_mul (hBbound hτ hp hv) he (abs_nonneg _) hCB0
      · simp only [F, Set.indicator_of_notMem hv, norm_zero]
        dsimp only [envelope, G]
        positivity)
  have hrep {τ : ℝ} (hτ : τ ∈ Ioc 0 (c - a)) {p : ℝ × M} (hp : p ∈ C) :
      Integrable (F τ p) ∧
      (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (∫ y, Real.negMulLog (max 0
          (normalizedTerminalDensity (Module.finrank ℝ E)
            (atlasParametrix basis g J₀ J d N) p.2 p.1 τ y))
            ∂sliceVolume g (p.1 - τ)) = c₀ * ∫ v : E, F τ p v := by
    have hτ0 := hτ.1
    let k := (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2)
    let pref := (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2)
    let f (y : M) := pref * Real.negMulLog (max 0
      (normalizedTerminalDensity (Module.finrank ℝ E)
        (atlasParametrix basis g J₀ J d N) p.2 p.1 τ y))
    have hcancel : k * pref = 1 := by
      dsimp only [k, pref]
      rw [← Real.rpow_add (by positivity)]
      simp only [neg_div, add_neg_cancel, Real.rpow_zero]
    have hP : Continuous (fun y : M => normalParametrix g d.coefficients d.domain
        d.radius N (p.1 - τ) (p.1, y, p.2)) :=
      (contMDiffOn_normalParametrix g d.coefficients d.isOpen_domain d.base
        d.radius N d.smooth_phase (fun j _ => d.smooth_coefficients j)
        d.cutoff_zero).continuousOn.comp_continuous
        (continuous_const.prodMk (continuous_const.prodMk
          (continuous_id.prodMk continuous_const)))
        (fun y => ⟨by linarith [hτ.1],
          d.full_base p.1 (hcbJ (hCtime hp).1) y⟩)
    have hf : Continuous f := continuous_const.mul
      (Real.continuous_negMulLog.comp
        (continuous_const.max (continuous_const.mul hP)))
    have hfi : Integrable f (sliceVolume g (p.1 - τ)) :=
      hf.integrable_of_hasCompactSupport_riemannianVolumeMeasure (g (p.1 - τ))
        (HasCompactSupport.of_compactSpace _)
    have hR : 0 ≤ R τ := div_nonneg (by positivity) (Real.sqrt_nonneg τ)
    have hRmul : R τ * Real.sqrt τ = 2 * d.radius :=
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr hτ.1).ne'
    have h := DifferentialGeometry.Integral.Measure.NormalChartTube.rescaled_closedBall_integral
      T (hCbase hp) (p.1 - τ) hτ.1 hR
      (by rw [hRmul]; exact hradius) f hfi.integrableOn
    have he (v : E) :
        normalCoordinateDensity basis (coordinateMetricFrame g α) g p (Real.sqrt τ • v) *
          riemannianVolumeDensity (g p.1) (g (p.1 - τ)) (Y p (Real.sqrt τ • v)) *
          (k * f (Y p (Real.sqrt τ • v))) =
            B τ p v * Real.negMulLog (max 0 (Z τ p v)) := by
      dsimp only [f, B, Z]
      calc
        _ = (normalCoordinateDensity basis (coordinateMetricFrame g α) g p
            (Real.sqrt τ • v) * riemannianVolumeDensity (g p.1) (g (p.1 - τ))
              (Y p (Real.sqrt τ • v))) * (k * pref) *
            Real.negMulLog (max 0 (normalizedTerminalDensity (Module.finrank ℝ E)
              (atlasParametrix basis g J₀ J d N) p.2 p.1 τ (Y p (Real.sqrt τ • v)))) := by ring
        _ = _ := by rw [hcancel, mul_one]
    have hi : IntegrableOn (fun v => B τ p v * Real.negMulLog (max 0 (Z τ p v)))
        (Metric.closedBall 0 (R τ)) := h.1.congr (Eventually.of_forall he)
    refine ⟨hi.integrable_indicator measurableSet_closedBall, ?_⟩
    have hs : (∫ y in riemannianClosedBallOf (g p.1) p.2 (R τ * Real.sqrt τ),
        f y ∂sliceVolume g (p.1 - τ)) = ∫ y, f y ∂sliceVolume g (p.1 - τ) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      rw [hRmul] at hy
      have hz := normalParametrix_eq_zero_of_notMem_closedBall g d.coefficients
        d.finite_distance d.radius_pos N (p.1 - τ) p.1 p.2 y hy
      simp only [f, normalizedTerminalDensity, terminalDensity, atlasParametrix,
        hz, mul_zero, max_self, Real.negMulLog_zero]
    rw [← integral_const_mul]
    change (∫ y, f y ∂sliceVolume g (p.1 - τ)) = c₀ * ∫ v : E, F τ p v
    rw [← hs]
    refine h.2.trans ?_
    congr 1
    simp only [F, integral_indicator measurableSet_closedBall]
    exact integral_congr_ae (Eventually.of_forall he)
  have hmeas : ∀ᶠ w : ℝ × (ℝ × M) in L ×ˢ 𝓟 C,
      AEStronglyMeasurable (F w.1 w.2) := by
    rw [eventually_prod_principal_iff]
    filter_upwards [self_mem_nhdsWithin] with τ hτ p hp
    exact (hrep hτ hp).1.aestronglyMeasurable
  have hZlim (v : E) : Tendsto (fun w : ℝ × (ℝ × M) => Z w.1 w.2 v)
      (L ×ˢ 𝓟 C) (𝓝 (G v)) := by
    have h := d.normalized_terminal_gaussian_limit_on_compact_tube basis g hJ T
      N hC hCbase (‖v‖ + 1)
    rw [Metric.tendstoUniformlyOn_iff] at h
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_prod_principal_iff]
    filter_upwards [(h ε hε).filter_mono (nhdsWithin_mono _ (fun _ ht => ht.1))]
      with τ hτ p hp
    simpa only [Z, G, Y, normalizedTerminalDensity, terminalDensity, atlasParametrix,
      dist_comm] using hτ (p, v)
      ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using
        (show ‖v‖ ≤ ‖v‖ + 1 by linarith)⟩
  have hBlim (v : E) : Tendsto (fun w : ℝ × (ℝ × M) => B w.1 w.2 v)
      (L ×ˢ 𝓟 C) (𝓝 1) := by
    have h := T.rescaled_volume_density_tendstoUniformlyOn_of_isCompact hC hCbase
      hJ₀ hg (fun p hp => ⟨habJ₀ (htimes ⟨le_rfl, sub_nonneg.mpr hac.le⟩ hp).1,
        mem_univ _⟩) (‖v‖ + 1)
    rw [Metric.tendstoUniformlyOn_iff] at h
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [eventually_prod_principal_iff]
    filter_upwards [(h ε hε).filter_mono nhdsWithin_le_nhds] with τ hτ p hp
    simpa only [B, Y, dist_comm] using hτ (p, v)
      ⟨hp, by simpa only [Metric.mem_closedBall, dist_zero_right] using
        (show ‖v‖ ≤ ‖v‖ + 1 by linarith)⟩
  have hlim : ∀ᵐ v : E, Tendsto (fun w : ℝ × (ℝ × M) => F w.1 w.2 v)
      (L ×ˢ 𝓟 C) (𝓝 (Real.negMulLog (G v))) := by
    apply Eventually.of_forall
    intro v
    have hroot : Tendsto (fun τ : ℝ => Real.sqrt τ * ‖v‖) L (𝓝 0) := by
      simpa only [Real.sqrt_zero, zero_mul] using
        ((Real.continuous_sqrt.mul_const ‖v‖).tendsto 0).mono_left nhdsWithin_le_nhds
    have hins : ∀ᶠ τ : ℝ in L, v ∈ Metric.closedBall 0 (R τ) := by
      filter_upwards [hroot.eventually_lt_const (by positivity : 0 < 2 * d.radius),
        self_mem_nhdsWithin] with τ hτ hτ0
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖v‖ ≤ 2 * d.radius / Real.sqrt τ
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hτ0.1)]
      nlinarith
    have hz := Real.continuous_negMulLog.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := (0 : ℝ))).max (hZlim v))
    have hh := (hBlim v).mul hz
    have hg0 : 0 ≤ G v := (Real.exp_pos _).le
    simp only [max_eq_right hg0, one_mul] at hh
    apply hh.congr'
    filter_upwards [hins.prod_inl (𝓟 C)] with w hw
    simpa only [F, Function.comp_apply] using
      (Set.indicator_of_mem hw
        (fun v => B w.1 w.2 v * Real.negMulLog (max 0 (Z w.1 w.2 v)))).symm
  have hi := tendsto_integral_filter_of_dominated_convergence envelope hmeas hbound
    henvelope hlim
  have hG (v : E) : Real.negMulLog (G v) = ‖v‖ ^ 2 / 4 * G v := by
    dsimp only [G, Real.negMulLog]
    rw [Real.log_exp]
    ring
  have hgaussian : c₀ * (∫ v : E, Real.negMulLog (G v)) =
      (Module.finrank ℝ E : ℝ) / 2 := by
    rw [← integral_const_mul]
    simp_rw [hG]
    exact RicciFlow.Analysis.Integration.normalized_gaussian_entropy_integral.2
  have hresult := hi.const_mul c₀
  rw [hgaussian] at hresult
  apply tendsto_prod_principal_iff.mp
  apply hresult.congr'
  change ∀ᶠ w : ℝ × (ℝ × M) in L ×ˢ 𝓟 C, _
  rw [eventually_prod_principal_iff]
  filter_upwards [self_mem_nhdsWithin] with τ hτ p hp
  exact (hrep hτ hp).2.symm

/-- The actual signed finite parametrix has the Gaussian entropy limit uniformly
in the terminal time and pole of one fixed smooth metric family. The source
volume is the original `g (T-τ)` volume; the terminal face `c=b` is included. -/
theorem NormalParametrixAtlas.tendstoUniformlyOn_normalized_entropy
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    (hJ : IsOpen J) (hJ₀ : IsOpen J₀)
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J₀)
    {a c b : ℝ} (hac : a < c) (habJ : Icc a b ⊆ J) (habJ₀ : Icc a b ⊆ J₀)
    (N : ℕ) :
    TendstoUniformlyOn
      (fun τ (p : ℝ × M) =>
        (4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          ∫ y, Real.negMulLog (max 0
            (normalizedTerminalDensity (Module.finrank ℝ E)
              (atlasParametrix basis g J₀ J d N) p.2 p.1 τ y))
            ∂sliceVolume g (p.1 - τ))
      (fun _ => (Module.finrank ℝ E : ℝ) / 2)
      (𝓝[Ioc (0 : ℝ) (c - a)] 0) (Icc c b ×ˢ univ) := by
  classical
  let C (i : {i // i ∈ d.indices}) := Icc c b ×ˢ
    ((extChartAt I (d.cores i).center).symm '' (d.cores i).carrier)
  have hlim (i : {i // i ∈ d.indices}) := compact_tube_entropy_limit basis g d hJ hJ₀
    hg (d.tubes i) (by linarith [d.tube_radius i, d.radius_pos]) N hac habJ habJ₀
    (isCompact_Icc.prod ((d.cores i).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm (d.cores i).center).mono (d.cores i).subset_target)))
    (show C i ⊆ (d.tubes i).base by
      rintro ⟨t, x⟩ ⟨ht, v, hv, rfl⟩
      exact d.tube_base i t (habJ ⟨hac.le.trans ht.1, ht.2⟩) v (d.core_subset i hv))
    (show C i ⊆ Icc c b ×ˢ univ from fun _ hp => ⟨hp.1, mem_univ _⟩)
  simp_rw [Metric.tendstoUniformlyOn_iff] at hlim
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hh : ∀ᶠ τ in 𝓝[Ioc (0 : ℝ) (c - a)] 0,
      ∀ i : {i // i ∈ d.indices}, ∀ p ∈ C i,
        dist ((Module.finrank ℝ E : ℝ) / 2)
          ((4 * Real.pi * τ) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            ∫ y, Real.negMulLog (max 0
              (normalizedTerminalDensity (Module.finrank ℝ E)
                (atlasParametrix basis g J₀ J d N) p.2 p.1 τ y))
              ∂sliceVolume g (p.1 - τ)) < ε :=
    Filter.eventually_all.mpr (fun i => hlim i ε hε)
  filter_upwards [hh] with τ hτ p hp
  obtain ⟨i, hi⟩ := d.cover p.2
  exact hτ i p ⟨hp.1, hi⟩

end HeatParametrix
