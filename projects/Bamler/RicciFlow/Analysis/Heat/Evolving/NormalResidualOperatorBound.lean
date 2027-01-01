/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalCoordinateChart
import RicciFlow.Analysis.Heat.Evolving.NormalResidualIntegral
import RicciFlow.Analysis.Heat.Evolving.NormalResidualCoordinates
import RicciFlow.Analysis.Heat.ManifoldAnnularGaussianBounds
import RicciFlow.Analysis.Heat.ManifoldGaussianBounds

/-!
# A uniform finite-input bound for the actual residual operator

The conclusion concerns the actual manifold integral against the earlier metric.
Its exact normal-coordinate identity, true integrability and actual spatial jets
are derived from the retained geometric data. Constants precede every input.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Bundle Manifold MeasureTheory Filter
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace HeatParametrix
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual residual operator has a uniform O(h^N) chart estimate on every
compact pair of times, with the same finite input derivative order m. Its
constant is selected before the input; no positive lower gap is required. -/
theorem normalResidual_operator_chart_bound
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (e : Fin (Module.finrank ℝ E) → ∀ p : ℝ × M, TangentSpace I p.2)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ : Set ℝ} (hJ₀ : IsOpen J₀)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J₀ ×ˢ univ))
    (Q : ℝ → M → ℝ)
    (hQ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry Q) (J₀ ×ˢ univ))
    (ψ : ℕ → ℝ × (M × M) → ℝ)
    {D : Set (ℝ × (M × M))} (hD : IsOpen D) (hDJ : ∀ q ∈ D, q.1 ∈ J₀) (V₀ : Set (ℝ × M))
    {ρ : ℝ} (hρ : 0 < ρ) (N m : ℕ)
    (hS : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × (M × M) => (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2) D)
    (hψ : ∀ j ≤ N, ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (ψ j) D)
    (heik : ∀ q ∈ D, (g q.1).inner q.2.2
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2)
      (gradientFun (g q.1) (fun x => (riemannianEDistOf (g q.1) q.2.1 x).toReal ^ 2) q.2.2) =
        4 * (riemannianEDistOf (g q.1) q.2.1 q.2.2).toReal ^ 2)
    (heq0 : ∀ q ∈ D, coefficientTransportOperator g 0 (ψ 0) q = 0)
    (heq : ∀ j < N, ∀ q ∈ D, coefficientTransportOperator g (j + 1) (ψ (j + 1)) q =
      -coefficientHeatOperator g Q (ψ j) q)
    (hzero : ∀ q : ℝ × (M × M), (q.1, q.2.1) ∈ V₀ → q ∉ D →
      normalCutoff g D ρ =ᶠ[𝓝 q] 0)
    (hfinite : ∀ q ∈ D, riemannianEDistOf (g q.1) q.2.1 q.2.2 ≠ ⊤)
    {J : Set ℝ} (hJ : IsOpen J) (hbase : ∀ t ∈ J, ∀ y : M, (t, y) ∈ V₀)
    (α : M) {U : Set E} (hU : IsOpen U) (hUc : U ⊆ (extChartAt I α).target)
    {V : Set (ℝ × M)} (hUV : ∀ t ∈ J, ∀ x ∈ U, (t, (extChartAt I α).symm x) ∈ V)
    {r R : ℝ} (hRr : R < r) (hρR : 2 * ρ ≤ R)
    (hY : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E)) I ∞
      (fun q : (ℝ × M) × E => expMap (g q.1.1) q.1.2 (orthonormalFrameVector b e q.1 q.2))
      (V ×ˢ Metric.ball (0 : E) r))
    (hAmp₀ : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × ((ℝ × M) × E) => normalCoordinateScalarAmplitude b e g
        (fun _ => normalPrincipalResidualAmplitude g Q ψ D ρ N) z.1 z.2.1 z.2.2)
      (J ×ˢ (V ×ˢ Metric.ball (0 : E) r)))
    (hAmp₁ : ContMDiffOn (𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod I).prod 𝓘(ℝ, E))) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × ((ℝ × M) × E) => normalCoordinateScalarAmplitude b e g
        (normalAnnularAmplitude g ψ D ρ N) z.1 z.2.1 z.2.2)
      (J ×ˢ (V ×ˢ Metric.ball (0 : E) r)))
    (hImage : ∀ p ∈ V, ∀ v ∈ Metric.ball (0 : E) r,
      expMap (g p.1) p.2 (orthonormalFrameVector b e p v) ∈ (extChartAt I α).source)
    (hslice : ∀ p ∈ V, ∃ Ψ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Ψ.source = Metric.ball 0 r ∧ Ψ.target = riemannianBallOf (g p.1) p.2 r ∧
      Ψ.toFun = (fun v => expMap (g p.1) p.2 (orthonormalFrameVector b e p v)))
    (hd : ∀ p ∈ V, ∀ v ∈ Metric.ball (0 : E) r, riemannianEDistOf (g p.1) p.2
      (expMap (g p.1) p.2 (orthonormalFrameVector b e p v)) = ENNReal.ofReal ‖v‖)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hCJ : C ⊆ J ×ˢ J)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U)
    {ι : Type*} [Finite ι] (centers : ι → M) (cores : ι → Set E)
    (hcores : ∀ i, IsCompact (cores i))
    (hcoreTargets : ∀ i, cores i ⊆ (extChartAt I (centers i)).target)
    (hcover : ∀ y : M, ∃ i, y ∈ (extChartAt I (centers i)).symm '' cores i) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) m φ →
      (∀ p ∈ C, p.1 < p.2 →
        (∀ x ∈ U, Integrable
          (fun y => coefficientHeatOperator g Q (normalParametrix g ψ D ρ N p.1)
            (p.2, y, (extChartAt I α).symm x) * φ y)
          (riemannianVolumeMeasure (I := I) (M := M) (g p.1))) ∧
        ContDiffOn ℝ m (normalResidualOperator g Q ψ D ρ N p.1 p.2 φ ∘
          (extChartAt I α).symm) U) ∧
      ∀ B : ℝ, 0 ≤ B →
        (∀ i, ∀ y ∈ cores i, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (φ ∘ (extChartAt I (centers i)).symm) y‖ ≤ B) →
        ∀ p ∈ C, p.1 < p.2 → ∀ x ∈ K, ∀ q : ℕ, q ≤ m →
          ‖iteratedFDeriv ℝ q (normalResidualOperator g Q ψ D ρ N p.1 p.2 φ ∘
            (extChartAt I α).symm) x‖ ≤ D₀ * B * (p.2 - p.1) ^ N := by
  let A₀ (z : (ℝ × ℝ) × (E × E)) := normalCoordinateScalarAmplitude b e g
    (fun _ => normalPrincipalResidualAmplitude g Q ψ D ρ N) z.1.1
      (z.1.2, (extChartAt I α).symm z.2.1) z.2.2
  let A₁ (z : (ℝ × ℝ) × (E × E)) := normalCoordinateScalarAmplitude b e g
    (normalAnnularAmplitude g ψ D ρ N) z.1.1
      (z.1.2, (extChartAt I α).symm z.2.1) z.2.2
  let Y (z : (ℝ × ℝ) × (E × E)) := expMap (g z.1.2) ((extChartAt I α).symm z.2.1)
    (orthonormalFrameVector b e (z.1.2, (extChartAt I α).symm z.2.1) z.2.2)
  let L := Metric.closedBall (0 : E) R
  have hA₀ := contDiffOn_normalCoordinateScalarAmplitude_chart b e g
    (fun _ => normalPrincipalResidualAmplitude g Q ψ D ρ N) α r hUc hUV hAmp₀
  have hA₁ := contDiffOn_normalCoordinateScalarAmplitude_chart b e g
    (normalAnnularAmplitude g ψ D ρ N) α r hUc hUV hAmp₁
  have hY' := contMDiffOn_normalMap_chart b e g α r hUc hUV hY
  have hcover' : ∀ p ∈ C, ∀ x ∈ K, ∀ v ∈ L,
      ∃ i, Y (p, x, v) ∈ (extChartAt I (centers i)).symm '' cores i :=
    fun _ _ _ _ _ _ => hcover _
  have hYImage : MapsTo Y ((J ×ˢ J) ×ˢ (U ×ˢ Metric.ball (0 : E) r))
      (extChartAt I α).source :=
    fun z hz => hImage _ (hUV z.1.2 hz.1.2 z.2.1 hz.2.1) z.2.2 hz.2.2
  obtain ⟨D₀, hD₀, hbound₀⟩ := exists_uniform_gaussian_manifold_input_jet_bound
    m (hJ.prod hJ) hU Metric.isOpen_ball hC hCJ hK hKU
    (isCompact_closedBall (0 : E) R) (Metric.closedBall_subset_ball hRr) A₀ Y
    (hA₀.of_le (by simp)) (hY'.of_le (by simp)) α hYImage
    centers cores hcores hcoreTargets hcover'
  obtain ⟨H₀, hH₀⟩ := hC.exists_bound_of_continuousOn
    (show Continuous (fun p : ℝ × ℝ => p.2 - p.1) from
      continuous_snd.sub continuous_fst).continuousOn
  have hz : ∀ p ∈ C, ∀ x ∈ U, ∀ v ∈ L, ‖v‖ < ρ → A₁ (p, x, v) = 0 := by
    intro p hp x hx v hv hvr
    exact normalCoordinate_annularAmplitude_eq_zero_of_norm_lt b e g ψ hD V₀ hρ
      hS.continuousOn hzero N p.1 (p.2, (extChartAt I α).symm x) v
      (hbase p.2 (hCJ hp).2 _) (hd _ (hUV p.2 (hCJ hp).2 x hx) v
        (Metric.closedBall_subset_ball hRr hv)) hvr
  obtain ⟨D₁, hD₁, hbound₁⟩ := exists_uniform_annular_gaussian_manifold_input_jet_bound
    m (hJ.prod hJ) hU Metric.isOpen_ball hC hCJ hK hKU
    (isCompact_closedBall (0 : E) R) (Metric.closedBall_subset_ball hRr) A₁ Y
    (hA₁.of_le (by simp)) (hY'.of_le (by simp)) α hYImage
    centers cores hcores hcoreTargets hcover' hρ hz (-1) (N : ℝ) H₀
  refine ⟨D₀ + D₁, add_nonneg hD₀ hD₁, ?_⟩
  intro φ hφ
  obtain ⟨hreg₀, hnorm₀⟩ := hbound₀ φ hφ
  obtain ⟨hreg₁, hnorm₁⟩ := hbound₁ φ hφ
  let T₀ (p : ℝ × ℝ) (x : E) := gaussianSpatialAverage (p.2 - p.1)
    (L.indicator (fun v => A₀ (p, x, v) * φ (Y (p, x, v))))
  let T₁ (p : ℝ × ℝ) (x : E) := (p.2 - p.1)⁻¹ * gaussianSpatialAverage (p.2 - p.1)
    (L.indicator (fun v => A₁ (p, x, v) * φ (Y (p, x, v))))
  have hr₀ (p : ℝ × ℝ) (hp : p ∈ C) (hs : p.1 < p.2) : ContDiffOn ℝ m (T₀ p) U :=
    hreg₀ (p.2 - p.1) (sub_pos.mpr hs) p hp
  have hr₁ (p : ℝ × ℝ) (hp : p ∈ C) (hs : p.1 < p.2) : ContDiffOn ℝ m (T₁ p) U := by
    simpa only [Real.rpow_neg_one] using hreg₁ (p.2 - p.1) (sub_pos.mpr hs) p hp
  have hi (p : ℝ × ℝ) (hp : p ∈ C) (hs : p.1 < p.2) (x : E) (hx : x ∈ U) :
      Integrable (fun y => coefficientHeatOperator g Q (normalParametrix g ψ D ρ N p.1)
        (p.2, y, (extChartAt I α).symm x) * φ y)
        (riemannianVolumeMeasure (I := I) (M := M) (g p.1)) ∧
      normalResidualOperator g Q ψ D ρ N p.1 p.2 φ ((extChartAt I α).symm x) =
        (p.2 - p.1) ^ N * T₀ p x + T₁ p x := by
    obtain ⟨Ψ, hsrc, htgt, hmap⟩ := hslice (p.2, (extChartAt I α).symm x)
      (hUV p.2 (hCJ hp).2 x hx)
    exact normalResidual_integrable_and_representation b e g hJ₀ hg Q hQ ψ hD hDJ V₀ hρ N
      hS hψ heik heq0 heq hzero hfinite p.1 (p.2, (extChartAt I α).symm x) hs
      (hbase p.2 (hCJ hp).2) hRr hρR Ψ hsrc htgt hmap
      (hd _ (hUV p.2 (hCJ hp).2 x hx)) φ hφ.continuous
  have hequal (p : ℝ × ℝ) (hp : p ∈ C) (hs : p.1 < p.2) : EqOn
      (normalResidualOperator g Q ψ D ρ N p.1 p.2 φ ∘ (extChartAt I α).symm)
      (fun x => (p.2 - p.1) ^ N * T₀ p x + T₁ p x) U :=
    fun x hx => (hi p hp hs x hx).2
  constructor
  · intro p hp hs
    exact ⟨fun x hx => (hi p hp hs x hx).1,
      ((contDiffOn_const.mul (hr₀ p hp hs)).add (hr₁ p hp hs)).congr (hequal p hp hs)⟩
  · intro B hB hinput p hp hs x hx q hq
    have hh : 0 < p.2 - p.1 := sub_pos.mpr hs
    have h0 : ContDiffAt ℝ q (T₀ p) x :=
      ((hr₀ p hp hs).contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hq)
    have h1 : ContDiffAt ℝ q (T₁ p) x :=
      ((hr₁ p hp hs).contDiffAt (hU.mem_nhds (hKU hx))).of_le (by exact_mod_cast hq)
    have hn₀ : ‖iteratedFDeriv ℝ q (fun y => (p.2 - p.1) ^ N * T₀ p y) x‖ ≤
        (p.2 - p.1) ^ N * (D₀ * B) := by
      change ‖iteratedFDeriv ℝ q (fun y => (p.2 - p.1) ^ N • T₀ p y) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' h0, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hh.le N)]
      exact mul_le_mul_of_nonneg_left
        (hnorm₀ B hB hinput (p.2 - p.1) hh p hp x hx q hq) (pow_nonneg hh.le N)
    have hn₁ : ‖iteratedFDeriv ℝ q (T₁ p) x‖ ≤ D₁ * B * (p.2 - p.1) ^ N := by
      have hH : p.2 - p.1 ≤ H₀ := by
        have h := hH₀ p hp
        simpa only [Real.norm_eq_abs, abs_of_pos hh] using h
      simpa only [Real.rpow_neg_one, Real.rpow_natCast] using
        hnorm₁ B hB hinput (p.2 - p.1) hh hH p hp x hx q hq
    rw [((hequal p hp hs).eventuallyEq_of_mem (hU.mem_nhds (hKU hx))).iteratedFDeriv ℝ q
      |>.eq_of_nhds]
    change ‖iteratedFDeriv ℝ q ((fun y => (p.2 - p.1) ^ N * T₀ p y) + T₁ p) x‖ ≤ _
    rw [iteratedFDeriv_add_apply (contDiffAt_const.mul h0) h1]
    calc
      _ ≤ ‖iteratedFDeriv ℝ q (fun y => (p.2 - p.1) ^ N * T₀ p y) x‖ +
          ‖iteratedFDeriv ℝ q (T₁ p) x‖ := norm_add_le _ _
      _ ≤ (p.2 - p.1) ^ N * (D₀ * B) + D₁ * B * (p.2 - p.1) ^ N := add_le_add hn₀ hn₁
      _ = (D₀ + D₁) * B * (p.2 - p.1) ^ N := by ring

end HeatParametrix
