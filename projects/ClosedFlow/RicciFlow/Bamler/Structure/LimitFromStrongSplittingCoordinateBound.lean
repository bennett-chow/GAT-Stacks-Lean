/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingCompactness
import RicciFlow.Bamler.Structure.StrongSplittingCoordinateLp
import RicciFlow.Analysis.Heat.ParabolicInteriorChartBound
import DifferentialGeometry.Geometry.Metric.Pullback.FiniteCoefficients

/-! # Interior estimates for the slice coordinates of `Thm_limit_from_strong_splitting`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem
`Thm_limit_from_strong_splitting` (line 5331): "by standard local derivative estimates
and `Prop_properties_splitting_map`" the coordinates `yⁱ` are locally bounded in every
`C^r` at the slice time. We close `StrongSplittingSliceCoordinateBoundStatement E k`
over two named children:

* `ParabolicInteriorChartBoundStatement E` (the setting-free core, in
  `RicciFlow.Analysis.Heat.ParabolicInteriorChartBound`): heat solutions with `L²`
  bounds on chart images, in charts where the metric family is uniformly bounded in every
  `C^m` and uniformly elliptic, are bounded in every space-time `C^r` on compacta.
* `RicciFlowChartMetricFamilyBoundStatement E` (Shi's local derivative estimates and
  Hamilton's coordinate lemma, Compactness paper Lemma 2.4): along rows whose
  coordinate metrics converge in `C^∞` at one time to a smooth positive definite limit
  and whose curvature is uniformly bounded on chart images over a time window, the
  coordinate metric family is uniformly bounded in every `C^m` and uniformly elliptic
  on compacta of the open window.

## The glue (proved)

For a compact `K ⊆ c.target` pick an open `U ⊇ K` with compact closure in `c.target`.
From the curvature-radius floor (radius `r₀`) and the density floor (window `η`, floor
`c₀`) on `c.symm '' closure U`, put `ρ = min (min (r₀/2) η) (min 1 (-t/2))`. Then:

* eventually `[T + t - ρ², T + t + ρ²]` lies in the interior of the splitting band
  (`LimitRow.eventually_window_subset_band`), where `yⁱ` is smooth and solves the heat
  equation, and the curvature radius floor gives `|Rm| ≤ (r₀/2)⁻²` there;
* the limit coordinate metric `sliceMetricCoord g c` is smooth and positive definite on
  `c.target` (`sliceMetricCoord_contDiffOn`, `sliceMetricCoord_pos`);
* the Gaussian moment of Prop 12.21 (`∫ y² dν ≤ 2 (T - s)(1 + ε)`) and the density floor
  give `∫_{chart(K')} y² dg ≤ c₀⁻¹ · 4 (1 - t)` (`LimitRow.setLIntegral_sq_le`);
* the space-time bound of the core restricts to the slice `σ = 0`
  (`norm_iteratedFDeriv_slice_le`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## The Shi-type child -/

variable (E) in
/-- **Child (Shi's local derivative estimates in coordinates).** Along rows with maps
`Φᵢ : ℝ^d → Mᵢ` (`d = dim`), eventually smooth near and injective on the compact closure
of an open `U`, whose coordinate metrics at times `sᵢ` converge in `C^∞` on
`closure U × B̄ × B̄` to a smooth limit positive definite on an open `V ⊇ closure U`, and
whose curvature is uniformly bounded on `Φᵢ(closure U) × [sᵢ - ρ², sᵢ + ρ²]` (inside the
flow's domain), the coordinate metric family `gᵢ(sᵢ + σ)(dΦᵢ ·, dΦᵢ ·)` is eventually
smooth on `(-ρ², ρ²) × U × ℝ^d × ℝ^d` with eventual bounds for every derivative on
compacta, and eventually uniformly elliptic on compacta of `(-ρ², ρ²) × U`. True: `Φᵢ` is
eventually a diffeomorphism of `U` onto an open set containing `gᵢ(sᵢ)`-balls of uniform
radius around `Φᵢ(compact)`; Shi's local estimates bound every `∇^m Rm` on compacta of
the open window, and integrating `∂_σ ∂^α g = -2 ∂^α Ric` from `σ = 0` (Hamilton,
Compactness, Lemma 2.4) bounds every coordinate derivative. -/
def RicciFlowChartMetricFamilyBoundStatement : Prop :=
  ∀ (Y : ℝ) (X : ℕ → LimitRow.{u} E Y) (s : ℕ → ℝ) (ρ : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → (X i).M) (U V : Set (EuclideanSpace ℝ (Fin d)))
    (Ginf : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
      ℝ),
    d = Module.finrank ℝ E → 0 < ρ → IsOpen U → IsCompact (closure U) → IsOpen V →
    closure U ⊆ V →
    (∀ᶠ i in atTop, Icc (s i - ρ ^ 2) (s i + ρ ^ 2) ⊆ (X i).D.carrier) →
    (∀ᶠ i in atTop, ∀ z ∈ closure U, ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) z) →
    (∀ᶠ i in atTop, InjOn (Φ i) (closure U)) →
    ContDiffOn ℝ ∞ Ginf (V ×ˢ univ) →
    (∀ z ∈ V, ∀ v, v ≠ 0 → 0 < Ginf (z, v, v)) →
    (∀ p : ℕ, MapCPConvergenceOn
      (closure U ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) p
      (fun i q => ((X i).S.base.metric (s i)).inner (Φ i q.1)
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.1) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) q.1 q.2.2))
      Ginf) →
    (∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U, ∀ σ ∈ Icc (s i - ρ ^ 2) (s i + ρ ^ 2),
      Real.sqrt (normSq0S ((X i).S.base.metric σ) (Φ i z) 4
        ((X i).S.base.rm04 σ (Φ i z))) ≤ A) →
    EventuallyUniformlySmoothOn (Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ (U ×ˢ univ))
        (fun i => chartMetricFamily (X i).S.base.metric (s i) (Φ i)) ∧
      ∀ Q, IsCompact Q → Q ⊆ Ioo (-ρ ^ 2) (ρ ^ 2) ×ˢ U → ∃ lam : ℝ, 0 < lam ∧
        ∀ᶠ i in atTop, ∀ p ∈ Q, ∀ v,
          lam * ‖v‖ ^ 2 ≤ chartMetricFamily (X i).S.base.metric (s i) (Φ i) (p.1, p.2, v, v)

/-! ## Generic glue -/

/-- The slice `σ = 0` of a function smooth on `(-η, η) × W` has iterated derivatives
bounded by those of the function. -/
theorem norm_iteratedFDeriv_slice_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {W : Set V} (hW : IsOpen W) {η : ℝ} (hη : 0 < η) {F : ℝ × V → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo (-η) η ×ˢ W)) {z : V} (hz : z ∈ W) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (fun w => F (0, w)) z‖ ≤ ‖iteratedFDeriv ℝ r F (0, z)‖ := by
  set Li : V →L[ℝ] ℝ × V := ContinuousLinearMap.inr ℝ ℝ V with hLi
  have hS : IsOpen (Ioo (-η) η ×ˢ W) := isOpen_Ioo.prod hW
  have hpre : Li ⁻¹' (Ioo (-η) η ×ˢ W) = W := by
    ext w
    simp [hLi, hη]
  have hmem : Li z ∈ Ioo (-η) η ×ˢ W := by
    simp [hLi, hη, hz]
  have h1 := Li.iteratedFDerivWithin_comp_right hF hS.uniqueDiffOn
    (by rw [hpre]; exact hW.uniqueDiffOn) hmem (i := r) (by exact_mod_cast le_top)
  rw [hpre, iteratedFDerivWithin_of_isOpen r hW hz,
    iteratedFDerivWithin_of_isOpen r hS hmem] at h1
  have hcomp : (fun w => F (0, w)) = F ∘ Li := by
    funext w
    simp [hLi]
  have hLn : ‖Li‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp [hLi]
  rw [hcomp, h1]
  calc _ ≤ ‖iteratedFDeriv ℝ r F (Li z)‖ * ∏ _ : Fin r, ‖Li‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ r F (Li z)‖ * 1 := by
        gcongr
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) hLn
    _ = ‖iteratedFDeriv ℝ r F (0, z)‖ := by simp [hLi]

section LimitMetric

variable {d : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N]

/-- The coordinate expression of a smooth metric in an atlas chart is smooth. -/
theorem sliceMetricCoord_contDiffOn (g : SmoothRiemannianMetric (𝓡 d) N)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) :
    ContDiffOn ℝ ∞ (sliceMetricCoord g c) (c.target ×ˢ univ) := by
  have hP := g.contDiffOn_pullback_inner (r := ∞) (s := ∞) le_rfl (by simp) c.open_target
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc))
  have h1 := hP.comp contDiffOn_fst (fun q (hq : q ∈ c.target ×ˢ
    (univ : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))) => hq.1)
  have h2 := h1.clm_apply (contDiff_fst.comp contDiff_snd).contDiffOn
  have h3 := h2.clm_apply (contDiff_snd.comp contDiff_snd).contDiffOn
  exact h3.congr fun q _ => rfl

/-- The coordinate expression of a metric in an atlas chart is positive definite. -/
theorem sliceMetricCoord_pos (g : SmoothRiemannianMetric (𝓡 d) N)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {z : EuclideanSpace ℝ (Fin d)}
    (hz : z ∈ c.target) {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < sliceMetricCoord g c (z, v, v) := by
  have hm := IsManifold.subset_maximalAtlas (I := 𝓡 d) (n := ∞) hc
  have hs : MDifferentiableAt (𝓡 d) (𝓡 d) c.symm z :=
    (contMDiffAt_symm_of_mem_maximalAtlas hm hz).mdifferentiableAt (by simp)
  have hc' : MDifferentiableAt (𝓡 d) (𝓡 d) c (c.symm z) :=
    (contMDiffAt_of_mem_maximalAtlas hm (c.map_target hz)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z hc' hs
  have hid : mfderiv (𝓡 d) (𝓡 d) (c ∘ c.symm) z = mfderiv (𝓡 d) (𝓡 d) id z :=
    Filter.EventuallyEq.mfderiv_eq ((c.eventually_right_inverse hz).mono fun y hy => hy)
  have key : mfderiv (𝓡 d) (𝓡 d) c (c.symm z) (mfderiv (𝓡 d) (𝓡 d) c.symm z v) = v := by
    have h := congrArg (fun T => T v) hcomp
    rw [hid, mfderiv_id] at h
    exact h.symm
  apply g.pos
  intro h0
  apply hv
  rw [← key]
  exact (congrArg _ h0).trans (map_zero _)

end LimitMetric

/-! ## Row glue -/

namespace LimitRow

variable {Y : ℝ}

/-- The splitting band lies in the time domain. -/
theorem band_subset_carrier (Z : LimitRow.{u} E Y) :
    Icc (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1) ⊆ Z.D.carrier :=
  (Icc_subset_Icc le_rfl (sub_le_self _ (mul_nonneg Z.tolerance_mem.1.le (sq_nonneg _)))).trans
    Z.window

/-- Eventually a fixed window around `T + t` lies in the interior of the splitting band. -/
theorem eventually_window_subset_band {X : ℕ → LimitRow.{u} E Y}
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) {t : ℝ} (ht : t < 0) {ρ : ℝ}
    (hρ : ρ ^ 2 ≤ -t / 2) :
    ∀ᶠ i in atTop, Icc ((X i).T + t - ρ ^ 2) ((X i).T + t + ρ ^ 2) ⊆
      Ioo (splittingStart (X i).T (X i).tolerance 1) (splittingEnd (X i).T (X i).tolerance 1) := by
  have hnt : 0 < -t := neg_pos.mpr ht
  have h2t : 0 < -(2 * t) := by linarith
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hnt)),
    hlim.eventually (gt_mem_nhds (inv_pos.mpr h2t))] with i h1 h2
  have hε := (X i).tolerance_mem.1
  have h3 : -(2 * t) < (X i).tolerance⁻¹ := (lt_inv_comm₀ hε h2t).mp h2
  intro σ hσ
  simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Ioo]
  constructor <;> linarith [hσ.1, hσ.2]

/-- **Local `L²` bound from Prop 12.21 and a density floor.** -/
theorem setLIntegral_sq_le (Z : LimitRow.{u} E Y) {k : ℕ} {y : Fin k → ℝ → Z.M → ℝ}
    (hy : IsStrongSplittingMap Z.S.base.metric Z.K Z.T Z.tolerance 1 Z.p y) (a : Fin k)
    {e τ c₀ : ℝ} (he : e ∈ Ioo (0 : ℝ) 1) (hsmall : Z.tolerance ≤ e ^ 2 / 2)
    (he2 : (2 : ℝ) ≤ e⁻¹) (hτe : τ ∈ Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1))
    (hτb : τ ∈ Icc (splittingStart Z.T Z.tolerance 1) (splittingEnd Z.T Z.tolerance 1))
    {A : Set Z.M} (hA : MeasurableSet A) (hc₀ : 0 < c₀)
    (hK : ∀ x ∈ A, c₀ ≤ Z.K Z.p Z.T x τ) :
    ∫⁻ x in A, ENNReal.ofReal (y a τ x ^ 2) ∂sliceVolume Z.S.base.metric τ ≤
      ENNReal.ofReal (c₀⁻¹ * (2 * (Z.T - τ) * (1 + Z.tolerance))) := by
  have hτT : τ < Z.T :=
    hτb.2.trans_lt (splitting_time_order Z.tolerance_mem.1 Z.tolerance_mem.2 one_pos).2
  set ν := conjugateKernelMeasure Z.S.base.metric Z.K Z.T Z.p τ with hν
  set vol := sliceVolume Z.S.base.metric τ with hvol
  have hle : vol.restrict A ≤ ENNReal.ofReal c₀⁻¹ • ν := by
    rw [Measure.le_iff]
    intro B hB
    rw [Measure.restrict_apply hB, Measure.smul_apply, smul_eq_mul]
    have h1 : ENNReal.ofReal c₀ * vol (B ∩ A) ≤ ν (B ∩ A) := by
      rw [hν, conjugateKernelMeasure_of_lt _ _ hτT _, withDensity_apply _ (hB.inter hA)]
      calc ENNReal.ofReal c₀ * vol (B ∩ A) = ∫⁻ _ in B ∩ A, ENNReal.ofReal c₀ ∂vol := by
            rw [setLIntegral_const, mul_comm]
        _ ≤ _ := setLIntegral_mono' (hB.inter hA) fun x hx =>
            ENNReal.ofReal_le_ofReal (hK x hx.2)
    calc vol (B ∩ A) = ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal c₀ * vol (B ∩ A)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le),
            inv_mul_cancel₀ hc₀.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal c₀⁻¹ * ν (B ∩ A) := by gcongr
      _ ≤ ENNReal.ofReal c₀⁻¹ * ν B := by gcongr; exact inter_subset_left
  have hpr : IsProbabilityMeasure ν :=
    Z.heatKernel.isProbabilityMeasure_conjugate hτb.1 hτT.le le_rfl Z.p
  have hu : Continuous (y a τ) := (splitting_component_contMDiff (hy.smooth a) hτb).continuous
  have hint : Integrable (fun x => y a τ x ^ 2) ν :=
    integrableOn_univ.mp ((hu.pow 2).continuousOn.integrableOn_compact isCompact_univ)
  have hmom := hy.even_moment_le_on_epsilon_band (m := 1) Z.isSolutionOn Z.heatKernel
    Z.locallySmooth le_rfl le_rfl Z.regularSlab Z.band_subset_carrier Z.tolerance_mem.1 he
    hsmall one_pos hτe le_rfl (by push_cast; linarith) a
  norm_num at hmom
  calc ∫⁻ x in A, ENNReal.ofReal (y a τ x ^ 2) ∂vol
      ≤ ∫⁻ x, ENNReal.ofReal (y a τ x ^ 2) ∂(ENNReal.ofReal c₀⁻¹ • ν) :=
        lintegral_mono' hle le_rfl
    _ = ENNReal.ofReal c₀⁻¹ * ∫⁻ x, ENNReal.ofReal (y a τ x ^ 2) ∂ν :=
        lintegral_smul_measure _ _
    _ = ENNReal.ofReal c₀⁻¹ * ENNReal.ofReal (∫ x, y a τ x ^ 2 ∂ν) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun x => sq_nonneg _)]
    _ ≤ ENNReal.ofReal c₀⁻¹ * ENNReal.ofReal (2 * (Z.T - τ) * (1 + Z.tolerance)) := by
        gcongr
    _ = _ := (ENNReal.ofReal_mul (inv_nonneg.mpr hc₀.le)).symm

end LimitRow

/-! ## Chart glue -/

section Chart

variable {Y : ℝ} {X : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ} {t : ℝ} {d : ℕ} {N : Type*}
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
  {g : SmoothRiemannianMetric (𝓡 d) N}

/-- The composite charts are eventually smooth at the points of a compact set. -/
theorem SliceConvergence.eventually_chart_contMDiffAt (L : SliceConvergence X φ t g)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin d)) N) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hSt : S ⊆ c.target) (hS : IsCompact S) :
    ∀ᶠ i in atTop, ∀ z ∈ S,
      ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (fun w => L.chart i (c.symm w)) z := by
  filter_upwards [L.exhausts (c.symm '' S) (hS.image_of_continuousOn
    (c.continuousOn_symm.mono hSt))] with i hi z hz
  have h1 : ContMDiffAt (𝓡 d) (𝓡 d) ∞ c.symm z :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) (hSt hz)
  have h2 : ContMDiffAt (𝓡 d) 𝓘(ℝ, E) ∞ (L.chart i) (c.symm z) :=
    (L.chart_smooth i).contMDiffAt ((L.domain_open i).mem_nhds (hi ⟨z, hz, rfl⟩))
  exact h2.comp z h1

/-- The composite charts are eventually injective on a compact set. -/
theorem SliceConvergence.eventually_chart_injOn (L : SliceConvergence X φ t g)
    {c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d))}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSt : S ⊆ c.target) (hS : IsCompact S) :
    ∀ᶠ i in atTop, InjOn (fun w => L.chart i (c.symm w)) S := by
  filter_upwards [L.exhausts (c.symm '' S) (hS.image_of_continuousOn
    (c.continuousOn_symm.mono hSt))] with i hi w₁ hw₁ w₂ hw₂ h12
  have h1 := L.chart_injOn i (hi ⟨w₁, hw₁, rfl⟩) (hi ⟨w₂, hw₂, rfl⟩) h12
  exact c.symm.injOn (by rw [c.symm_source]; exact hSt hw₁)
    (by rw [c.symm_source]; exact hSt hw₂) h1

end Chart

/-! ## The coordinate bound -/

/-- **`StrongSplittingSliceCoordinateBoundStatement`, over the parabolic interior
estimate core and the Shi-type metric child.** -/
theorem strongSplittingSliceCoordinateBound_of_children {k : ℕ}
    (hcore : ParabolicInteriorChartBoundStatement.{u} E)
    (hshi : RicciFlowChartMetricFamilyBoundStatement.{u} E) :
    StrongSplittingSliceCoordinateBoundStatement.{u} E k := by
  intro Y X y hlim hy φ hφ t ht d N _ _ _ _ _ g hd L a c hc K hKt hK r
  have hnt : 0 < -t := neg_pos.mpr ht
  have hlimφ : Tendsto (fun i => (X (φ i)).tolerance) atTop (𝓝 0) :=
    hlim.comp hφ.tendsto_atTop
  obtain ⟨U, hUo, hKU, hUt, hUc⟩ :=
    exists_open_between_and_isCompact_closure hK c.open_target hKt
  set S : Set N := c.symm '' closure U with hSdef
  have hSc : IsCompact S := hUc.image_of_continuousOn (c.continuousOn_symm.mono hUt)
  obtain ⟨r₀, hr₀, hrad⟩ := L.radius_lower S hSc
  obtain ⟨ηd, hηd, c₀, hc₀, hdens⟩ := L.density_lower S hSc
  -- the radius of the window
  set ρ : ℝ := min (min (r₀ / 2) ηd) (min 1 (-t / 2)) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min (half_pos hr₀) hηd) (lt_min one_pos (by linarith))
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hρt : ρ ≤ -t / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hρr : ρ ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hρη : ρ ≤ ηd := (min_le_left _ _).trans (min_le_right _ _)
  have hsq : ρ ^ 2 ≤ ρ := by nlinarith
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have hρsqt : ρ ^ 2 ≤ -t / 2 := hsq.trans hρt
  have hρsqr : ρ ^ 2 ≤ (r₀ / 2) ^ 2 := pow_le_pow_left₀ hρ.le hρr 2
  have hρsqη : ρ ^ 2 ≤ ηd := hsq.trans hρη
  -- the auxiliary band parameter of Prop 12.21
  set e : ℝ := min (1 / 2) (min (-t / 2) (-(2 * t))⁻¹) with hedef
  have h2t : 0 < -(2 * t) := by linarith
  have he0 : 0 < e := lt_min (by norm_num) (lt_min (by linarith) (inv_pos.mpr h2t))
  have he1 : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have he2 : (2 : ℝ) ≤ e⁻¹ :=
    (le_inv_comm₀ he0 (by norm_num)).mp ((min_le_left _ _).trans (by norm_num))
  have he3 : e ≤ -t / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he4 : -(2 * t) ≤ e⁻¹ :=
    (le_inv_comm₀ he0 h2t).mp ((min_le_right _ _).trans (min_le_right _ _))
  -- the chart maps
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
  -- the curvature bound on the window
  have hcurv : ∃ A : ℝ, ∀ᶠ i in atTop, ∀ z ∈ closure U,
      ∀ σ ∈ Icc ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2),
        Real.sqrt (normSq0S ((X (φ i)).S.base.metric σ) (Φ i z) 4
          ((X (φ i)).S.base.rm04 σ (Φ i z))) ≤ A := by
    refine ⟨(r₀ / 2)⁻¹ ^ 2, ?_⟩
    filter_upwards [hrad, hD] with i hi hiD z hz σ hσ
    have hz' : c.symm z ∈ S := ⟨z, hz, rfl⟩
    have hcr : IsCurvatureRadius (X (φ i)).S (L.chart i (c.symm z)) ((X (φ i)).T + t)
        (r₀ / 2) :=
      isCurvatureRadius_of_lt _ (half_pos hr₀)
        (((ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (half_lt_self hr₀)).trans_le (hi _ hz'))
    have hσ2 : |σ - ((X (φ i)).T + t)| ≤ (r₀ / 2) ^ 2 := by
      rw [abs_le]
      constructor <;> linarith [hσ.1, hσ.2]
    exact hcr.2 σ (hiD hσ) hσ2 _ ((le_of_eq (riemannianEDistOf_self _ _)).trans_lt
      (ENNReal.ofReal_pos.mpr (half_pos hr₀)))
  -- the metric family bounds
  obtain ⟨hmet, hell⟩ := hshi Y (fun i => X (φ i)) (fun i => (X (φ i)).T + t) ρ d Φ U
    c.target (sliceMetricCoord g c) hd hρ hUo hUc c.open_target hUt hD hsm hinj
    (sliceMetricCoord_contDiffOn g hc) (fun z hz v hv => sliceMetricCoord_pos g hc hz hv)
    (fun p => L.metric_converges c hc _ hUt hUc p) hcurv
  -- the heat equation on the window
  have hheat : ∀ᶠ i in atTop,
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y (φ i) a))
        (Ioo ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2) ×ˢ univ) ∧
      ∀ σ ∈ Ioo ((X (φ i)).T + t - ρ ^ 2) ((X (φ i)).T + t + ρ ^ 2), ∀ x,
        HasDerivAt (fun τ => y (φ i) a τ x)
          (sliceLaplacian (X (φ i)).S.base.metric σ (y (φ i) a σ) x) σ := by
    filter_upwards [hwin] with i hi
    refine ⟨((hy (φ i)).smooth a).mono (prod_mono
      (Ioo_subset_Icc_self.trans (hi.trans Ioo_subset_Icc_self)) subset_rfl),
      fun σ hσ x => ?_⟩
    have hσb := hi (Ioo_subset_Icc_self hσ)
    exact ((hy (φ i)).heat a σ (Ioo_subset_Icc_self hσb) x).hasDerivAt
      (Icc_mem_nhds hσb.1 hσb.2)
  -- the local `L²` bound
  have hL2 : ∀ K' ⊆ U, IsCompact K' → ∃ B : ℝ, ∀ᶠ i in atTop, ∀ σ ∈ Ioo (-ρ ^ 2) (ρ ^ 2),
      ∫⁻ x in Φ i '' K', ENNReal.ofReal (y (φ i) a ((X (φ i)).T + t + σ) x ^ 2)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).M
          ((X (φ i)).S.base.metric ((X (φ i)).T + t + σ)) ≤ ENNReal.ofReal B := by
    intro K' hK'U hK'
    refine ⟨c₀⁻¹ * (4 * (1 - t)), ?_⟩
    filter_upwards [hwin, hdens, hsm, hlimφ.eventually (ge_mem_nhds
      (show (0 : ℝ) < e ^ 2 / 2 by positivity))] with i hi hid his hie σ hσ
    set Z := X (φ i) with hZ
    have hτw : Z.T + t + σ ∈ Icc (Z.T + t - ρ ^ 2) (Z.T + t + ρ ^ 2) :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hτb := hi hτw
    have hτe : Z.T + t + σ ∈ Icc (splittingStart Z.T e 1) (splittingEnd Z.T e 1) := by
      simp only [splittingStart, splittingEnd, one_pow, mul_one, mem_Icc]
      constructor <;> linarith [hσ.1, hσ.2]
    have hcont : ContinuousOn (Φ i) K' := fun z hz =>
      (his z (subset_closure (hK'U hz))).continuousAt.continuousWithinAt
    have hA : MeasurableSet (Φ i '' K') :=
      (hK'.image_of_continuousOn hcont).isClosed.measurableSet
    have hKd : ∀ x ∈ Φ i '' K', c₀ ≤ Z.K Z.p Z.T x (Z.T + t + σ) := by
      rintro _ ⟨z, hz, rfl⟩
      exact hid σ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (c.symm z)
        ⟨z, subset_closure (hK'U hz), rfl⟩
    have h := Z.setLIntegral_sq_le (hy (φ i)) a ⟨he0, he1⟩ hie he2 hτe
      (Ioo_subset_Icc_self hτb) hA hc₀ hKd
    refine h.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hc₀.le)))
    have htol := Z.tolerance_mem
    have h1 : Z.T - (Z.T + t + σ) ≤ 1 - t := by linarith [hσ.1]
    have h2 : 0 ≤ Z.T - (Z.T + t + σ) := by linarith [hσ.2]
    have h3 : 1 + Z.tolerance ≤ 2 := by linarith [htol.2]
    nlinarith [mul_le_mul h1 h3 (by linarith [htol.1]) (by linarith)]
  -- the core
  obtain ⟨hev, hbd⟩ := hcore (fun i => (X (φ i)).M) (fun i => (X (φ i)).S.base.metric)
    (fun i => (X (φ i)).T + t) (ρ ^ 2) (fun i => y (φ i) a) d Φ U hd hUo hρ2
    (hsm.mono fun i hi z hz => (hi z (subset_closure hz)).contMDiffWithinAt)
    (fun K' hK'U _ => hinj.mono fun i hi => hi.mono (hK'U.trans subset_closure))
    hmet hell hheat hL2
  obtain ⟨C, hC⟩ := hbd ({0} ×ˢ K) (isCompact_singleton.prod hK)
    (prod_mono (singleton_subset_iff.mpr ⟨by linarith, hρ2⟩) hKU) r
  refine ⟨C, ?_⟩
  filter_upwards [hev, hC] with i hi1 hi2 z hz
  have heq : (fun w => y (φ i) a ((X (φ i)).T + t) (L.chart i (c.symm w))) =
      fun w => (fun p : ℝ × EuclideanSpace ℝ (Fin d) =>
        y (φ i) a ((X (φ i)).T + t + p.1) (Φ i p.2)) (0, w) := by
    funext w
    simp [hΦ]
  rw [heq]
  exact (norm_iteratedFDeriv_slice_le hUo hρ2 hi1 (hKU hz) r).trans (hi2 (0, z) ⟨rfl, hz⟩)

end RicciFlow.Bamler.Structure
