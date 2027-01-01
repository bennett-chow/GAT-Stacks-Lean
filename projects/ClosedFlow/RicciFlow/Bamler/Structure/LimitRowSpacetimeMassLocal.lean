/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeSlice
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingChartVolume
import RicciFlow.Bamler.Structure.LimitRowSpacetimeMassArea
import RicciFlow.Bamler.MetricFlow.SliceMeasurableEmbedding
import RicciFlow.Bamler.Spacetime.TimeIndependence
import RicciFlow.Analysis.Manifold.ParamDensityTransfer

/-! # Mass capture near one point of `ℛ*_t`

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31(a)).

`LimitRowSpacetimeMaps.exists_local_capture`: for the glued maps `ψ_k` of
`LimitRowSpacetimeMaps`, a compact `K ⊆ ℛ*_t` and `y₀ ∈ K`, there is an open `O ∋ y₀` such
that for every compact `C ⊆ K ∩ O` and `δ > 0`, eventually `ψ_k(C)` is Borel and
`ν^∞_t(C) ≤ ν^k(ψ_k(C)) + δ`.

Proof. `y₀` lies in a regular chart `c` with `t` relatively interior; take the chart `c'` of
the chart manifold at the preimage of `y₀` and a closed ball `B̄ ⊆ c'.target`. With a linear
identification `e : E ≃ ℝ^{dim}`, both `ν^∞_t(C)` and `ν^k(ψ_k(C))` are integrals over the
compact parameter set `e⁻¹(B̄ ∩ ·⁻¹ C)` (`lintegral_image_compact_eq`), with integrands
`√det G^∞ · v^∞` and `√det G^k · v_k ∘ ψ_k`. The Gram matrices converge uniformly
(`slice_metric`), so do the densities (`density_tendsto`), and `√det G^∞` is bounded below
on the compact parameter set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Elementary estimates -/

/-- **`√det` is uniformly continuous near a compact set of matrices.** -/
theorem exists_sqrtDet_close {n : ℕ} {S : Set (Fin n → Fin n → ℝ)} (hS : IsCompact S)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ P ∈ S, ∀ Q : Fin n → Fin n → ℝ,
      (∀ a b, |Q a b - P a b| ≤ ρ) →
        |Real.sqrt (Matrix.of Q).det - Real.sqrt (Matrix.of P).det| ≤ δ := by
  set Φ : (Fin n → Fin n → ℝ) → ℝ := fun P => Real.sqrt (Matrix.of P).det with hΦ
  have hc : Continuous Φ :=
    Real.continuous_sqrt.comp (Continuous.matrix_det (by exact continuous_id))
  have hS' : IsCompact (Metric.cthickening 1 S) := hS.cthickening
  obtain ⟨ρ₀, hρ₀, h⟩ := Metric.uniformContinuousOn_iff.mp
    (hS'.uniformContinuousOn_of_continuous hc.continuousOn) δ hδ
  refine ⟨min (ρ₀ / 2) 1, by positivity, fun P hP Q hQ => ?_⟩
  have hd : dist Q P ≤ min (ρ₀ / 2) 1 := by
    rw [dist_pi_le_iff (by positivity)]
    intro a
    rw [dist_pi_le_iff (by positivity)]
    intro b
    rw [Real.dist_eq]
    exact hQ a b
  have hQS : Q ∈ Metric.cthickening 1 S :=
    Metric.mem_cthickening_of_dist_le Q P 1 S hP (hd.trans (min_le_right _ _))
  have hPS : P ∈ Metric.cthickening 1 S := Metric.self_subset_cthickening S hP
  have := h Q hQS P hPS (hd.trans_lt (by
    have := min_le_left (ρ₀ / 2) 1
    linarith))
  rw [Real.dist_eq] at this
  exact this.le

/-- **The pointwise integrand comparison.** -/
theorem ofReal_mul_le_of_close {a ak b bk m Λ η δ₂ : ℝ} (hm : 0 < m) (hma : m ≤ a)
    (haΛ : a ≤ Λ) (hη : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hak : |ak - a| ≤ m * η)
    (hbk : |bk - b| < δ₂) :
    ENNReal.ofReal (1 - η) * (ENNReal.ofReal a * ENNReal.ofReal b) ≤
      ENNReal.ofReal ak * ENNReal.ofReal bk + ENNReal.ofReal (δ₂ * (2 * Λ + 1)) := by
  have ha0 : 0 ≤ a := hm.le.trans hma
  have hak1 := (abs_le.mp hak).1
  have hak2 := (abs_le.mp hak).2
  have hak0 : (1 - η) * a ≤ ak := by nlinarith
  have hak0' : 0 ≤ ak := le_trans (mul_nonneg (by linarith) ha0) hak0
  have hakΛ : ak ≤ 2 * Λ + 1 := by nlinarith
  have hb := (abs_lt.mp hbk).1
  have hbp : max b 0 ≤ max bk 0 + δ₂ := by
    have : 0 < δ₂ := lt_of_le_of_lt (abs_nonneg _) hbk
    rcases le_total b 0 with h | h
    · rw [max_eq_right h]; positivity
    · rw [max_eq_left h]; linarith [le_max_left bk 0]
  have hbkof : ENNReal.ofReal bk = ENNReal.ofReal (max bk 0) := by
    rcases le_total bk 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  have hbof : ENNReal.ofReal b = ENNReal.ofReal (max b 0) := by
    rcases le_total b 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  rw [hbkof, hbof, ← ENNReal.ofReal_mul ha0, ← ENNReal.ofReal_mul (by linarith),
    ← ENNReal.ofReal_mul hak0']
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  have hb0 : 0 ≤ max b 0 := le_max_right _ _
  have hbk0 : 0 ≤ max bk 0 := le_max_right _ _
  have hδ0 : 0 ≤ δ₂ := (abs_nonneg _).trans hbk.le
  calc (1 - η) * (a * max b 0) = ((1 - η) * a) * max b 0 := by ring
    _ ≤ ak * max b 0 := mul_le_mul_of_nonneg_right hak0 hb0
    _ ≤ ak * (max bk 0 + δ₂) := mul_le_mul_of_nonneg_left hbp hak0'
    _ = ak * max bk 0 + ak * δ₂ := by ring
    _ ≤ ak * max bk 0 + δ₂ * (2 * Λ + 1) := by nlinarith

/-- The closing `ℝ≥0∞` arithmetic: from `(1 - η) X ≤ Y + A` with `X ≤ 1`, `η ≤ δ / 2` and
`A ≤ δ / 2`, `X ≤ Y + δ`. -/
theorem le_add_ofReal_of_scaled {X Y A : ℝ≥0∞} {η δ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hηδ : η ≤ δ / 2) (hX1 : X ≤ 1) (hA : A ≤ ENNReal.ofReal (δ / 2))
    (h : ENNReal.ofReal (1 - η) * X ≤ Y + A) : X ≤ Y + ENNReal.ofReal δ := by
  have hδ : 0 ≤ δ / 2 := hη0.trans hηδ
  calc X = ENNReal.ofReal (1 - η) * X + ENNReal.ofReal η * X := by
        rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hη0, sub_add_cancel,
          ENNReal.ofReal_one, one_mul]
    _ ≤ (Y + A) + ENNReal.ofReal η * 1 := add_le_add h (mul_le_mul_right hX1 _)
    _ ≤ Y + ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := by
        rw [mul_one]
        exact add_le_add (add_le_add le_rfl hA) (ENNReal.ofReal_le_ofReal hηδ)
    _ = Y + ENNReal.ofReal δ := by
        rw [add_assoc, ← ENNReal.ofReal_add hδ hδ, add_halves]

/-! ## Left accumulation from the null complement -/

/-- Every time of a metric flow pair over `(-∞, 0]` is a left-accumulation time of its time set,
since the time set has Lebesgue-null complement in `(-∞, 0]`. -/
theorem isLeftAccumulationTime_of_pair (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (t : R.times) : IsLeftAccumulationTime R.times t := by
  intro ε hε
  by_contra h
  push Not at h
  have ht0 : (t : ℝ) ≤ 0 := R.subset t.2
  have hsub : Ioo ((t : ℝ) - ε) t ⊆ Iic 0 \ R.times := by
    intro s hs
    refine ⟨(hs.2.le.trans ht0 : s ≤ 0), fun hsR => ?_⟩
    exact absurd (h s hsR hs.1) (not_le.mpr hs.2)
  have h0 := measure_mono_null hsub R.null_compl
  rw [Real.volume_Ioo] at h0
  have : (0 : ℝ) < (t : ℝ) - ((t : ℝ) - ε) := by linarith
  exact absurd h0 (ENNReal.ofReal_pos.mpr this).ne'

/-! ## The local capture -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance (n : ℕ) : MeasurableSpace (EuclideanSpace ℝ (Fin n)) := borel _
private local instance (n : ℕ) : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩

attribute [local instance] borelOf

/-! ## Coordinate expressions under scaling -/

omit [FiniteDimensional ℝ E] in
theorem rowSliceMetricCoord_smul {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] {X : Type*} [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] (g : SmoothRiemannianMetric 𝓘(ℝ, E) X)
    (ψ : N → X) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (q v w : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    rowSliceMetricCoord g ψ c (q, s • v, s • w) = s * s * rowSliceMetricCoord g ψ c (q, v, w) := by
  have hB : ∀ (B : E →L[ℝ] E →L[ℝ] ℝ) (A : EuclideanSpace ℝ (Fin d) →L[ℝ] E)
      (x y : EuclideanSpace ℝ (Fin d)), B (A (s • x)) (A (s • y)) = s * s * B (A x) (A y) := by
    intro B A x y
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  exact hB _ _ _ _

theorem sliceMetricCoord_smul {d : ℕ} {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) N] [IsManifold (𝓡 d) ∞ N]
    (g : SmoothRiemannianMetric (𝓡 d) N) (c : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (q v w : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    sliceMetricCoord g c (q, s • v, s • w) = s * s * sliceMetricCoord g c (q, v, w) := by
  have hB : ∀ (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
      (x y : EuclideanSpace ℝ (Fin d)), B (A (s • x)) (A (s • y)) = s * s * B (A x) (A y) := by
    intro B A x y
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  exact hB _ _ _ _


namespace LimitRowSpacetimeMaps

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

/-- **Local mass capture.** Near every point `y₀` of a compact `K ⊆ ℛ*_t` there is an open set
`O` such that for compact `C ⊆ K ∩ O` and `δ > 0`, eventually `ψ_k(C)` is Borel and
`ν^∞_t(C) ≤ ν^k(ψ_k(C)) + δ`. -/
theorem exists_local_capture (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
    (t : R.times) (K : Set (R.flow.Slice t))
    (hKs : ∀ y ∈ K, (⟨t, y⟩ : R.flow.SpaceTime) ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    (y₀ : R.flow.Slice t) (hy₀ : y₀ ∈ K) :
    ∃ O : Set (R.flow.Slice t), IsOpen O ∧ y₀ ∈ O ∧ ∀ C' : Set (R.flow.Slice t),
      IsCompact C' → C' ⊆ K ∩ O → ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop,
        MeasurableSet ((fun y => D.map k ⟨t, y⟩) '' C') ∧
        (R.conjugate.probability t : Measure (R.flow.Slice t)) C' ≤
          conjugateKernelMeasure (Z (φ k)).S.base.metric (Z (φ k)).K (Z (φ k)).T
            (Z (φ k)).p ((Z (φ k)).T + t) ((fun y => D.map k ⟨t, y⟩) '' C') +
            ENNReal.ofReal δ := by
  classical
  obtain ⟨hsw, -⟩ := hKs y₀ hy₀
  obtain ⟨c, hct, p, hp⟩ := D.star_subset_regular (hKs y₀ hy₀)
  have hpt : (p.2 : ℝ) = t := congrArg (fun x : R.flow.SpaceTime => (x.time : ℝ)) hp
  have ht : (t : ℝ) ∈ c.times := hpt ▸ p.2.2
  set τ : c.times := ⟨t, ht⟩ with hτ
  have hpy : c.slice τ p.1 = y₀ := (c.eq_slice_of_toSpaceTime_eq (t := τ) (y := y₀) hp).2
  have hopen : (t : ℝ) ∈ c.openTimes := ⟨ht, hct⟩
  have hd : c.dim = Module.finrank ℝ E := D.dim_eq c p (by rw [hp]; exact hKs y₀ hy₀)
  have hacc := isLeftAccumulationTime_of_pair R t
  set z₀ := p.1 with hz₀
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) z₀ with hc'
  set q₀ := c' z₀ with hq₀
  have hq₀t : q₀ ∈ c'.target := c'.map_source (mem_chart_source _ z₀)
  have hcz : c'.symm q₀ = z₀ := c'.left_inv (mem_chart_source _ z₀)
  obtain ⟨r, hr, hrt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c'.open_target.mem_nhds hq₀t)
  set σ : EuclideanSpace ℝ (Fin c.dim) → R.flow.Slice t := fun q => c.slice τ (c'.symm q)
    with hσ
  refine ⟨c.slice τ '' (c'.symm '' Metric.ball q₀ r),
    c.isOpenMap_slice ht hacc _ (c'.isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans hrt)),
    ⟨z₀, ⟨q₀, Metric.mem_ball_self hr, hcz⟩, hpy⟩, fun C' hC' hC'KO δ hδ => ?_⟩
  have := borelSpace_borelOf c.Carrier
  -- the compact parameter set `L ⊆ c'.target` with `σ(L) = C'`
  have hσc : ContinuousOn σ (Metric.closedBall q₀ r) :=
    (c.continuous_slice τ).comp_continuousOn (c'.continuousOn_symm.mono hrt)
  set L := Metric.closedBall q₀ r ∩ σ ⁻¹' C' with hL
  have hLcl : IsClosed L :=
    hσc.preimage_isClosed_of_isClosed Metric.isClosed_closedBall hC'.isClosed
  have hLc : IsCompact L := (isCompact_closedBall q₀ r).of_isClosed_subset hLcl inter_subset_left
  have hLt : L ⊆ c'.target := inter_subset_left.trans hrt
  have hσL : σ '' L = C' := by
    apply Subset.antisymm
    · rintro _ ⟨q, hq, rfl⟩
      exact hq.2
    · intro y hy
      obtain ⟨z, ⟨q, hq, rfl⟩, rfl⟩ := (hC'KO hy).2
      exact ⟨q, ⟨Metric.ball_subset_closedBall hq, hy⟩, rfl⟩
  rcases L.eq_empty_or_nonempty with hL0 | hLne
  · refine Eventually.of_forall fun k => ?_
    rw [← hσL, hL0]
    simp
  set ι : EuclideanSpace ℝ (Fin c.dim) → R.flow.SpaceTime := fun q => c.toSpaceTime (c'.symm q, τ)
    with hι
  have hιc : ContinuousOn ι L :=
    c.isOpenEmbedding_toSpaceTime.continuous.comp_continuousOn
      ((c'.continuousOn_symm.mono hLt).prodMk continuousOn_const)
  have hιK : IsCompact (ι '' L) := hLc.image_of_continuousOn hιc
  have hιR : ι '' L ⊆ limitRowStar Z φ R C M a hI hIn hcompat := by
    rintro _ ⟨q, hq, rfl⟩
    exact hKs _ (hC'KO hq.2).1
  -- the measure preserving identification `e : E ≃ ℝ^{dim}` and the scale `s`
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim)) := by
    rw [finrank_euclideanSpace_fin, hd]
  set e : E ≃L[ℝ] EuclideanSpace ℝ (Fin c.dim) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.modelEquiv hfr with he
  have hHaar : Measure.map e (modelHaar (E := E)) =
      modelHaar (E := EuclideanSpace ℝ (Fin c.dim)) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.map_modelEquiv_modelHaar hfr
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let β := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  set sc : ℝ := (1 + ∑ i, ‖e (β i)‖)⁻¹ with hsc
  have hsc0 : 0 < sc := by positivity
  have heβ (i) : sc • e (β i) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hsc0.le, hsc,
      inv_mul_le_iff₀ (by positivity)]
    have := Finset.single_le_sum (f := fun i => ‖e (β i)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
    linarith
  set B : Set E := e ⁻¹' L with hB
  have hBc : IsCompact B := e.toHomeomorph.isCompact_preimage.mpr hLc
  have hBm : MeasurableSet B := hBc.measurableSet
  have hBfin : modelHaar (E := E) B ≠ (∞ : ℝ≥0∞) := hBc.measure_lt_top.ne
  -- the limit side, in the chart and then pulled back by `e`
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target := contMDiffOn_chart_symm
  have hci : InjOn c'.symm L := c'.symm.injOn.mono (by rw [c'.symm_source]; exact hLt)
  have hmeasL : MeasurableSet (c'.symm '' L) :=
    (hLc.image_of_continuousOn (c'.continuousOn_symm.mono hLt)).isClosed.measurableSet
  set J : EuclideanSpace ℝ (Fin c.dim) → ℝ := paramDensity (I := 𝓡 c.dim) (c.metric t) c'.symm
    with hJ
  have hX : (R.conjugate.probability t : Measure (R.flow.Slice t)) C' =
      ∫⁻ w in B, ENNReal.ofReal (J (e w)) * ENNReal.ofReal (D.densityLimit (ι (e w)))
        ∂modelHaar (E := E) := by
    have h1 := RegularChart.measure_image_slice_of_sigmaCompact ht
      (D.density_eq c t hopen hsw) hmeasL
    calc (R.conjugate.probability t : Measure (R.flow.Slice t)) C' =
        (R.conjugate.probability t : Measure (R.flow.Slice t)) (c.slice τ '' (c'.symm '' L)) := by
          rw [← hσL, image_image]
      _ = ∫⁻ y in c'.symm '' L, ENNReal.ofReal (D.densityLimit (c.toSpaceTime (y, τ)))
          ∂riemannianVolumeMeasure (𝓡 c.dim) c.Carrier (c.metric t) := h1
      _ = ∫⁻ q in L, ENNReal.ofReal (J q) * ENNReal.ofReal (D.densityLimit (ι q))
          ∂modelHaar (E := EuclideanSpace ℝ (Fin c.dim)) :=
          lintegral_image_compact_eq (c.metric t) c'.open_target hLc hLt (hcs.of_le (by simp))
            hci _
      _ = _ := by rw [← hHaar, hemb.restrict_map, hemb.lintegral_map]
  -- the kernel side, for `k` with `ι(L) ⊆ U_k`
  set fk : ∀ k, E → (Z (φ k)).M := fun k w => D.map k (ι (e w)) with hfk
  have hkernel : ∀ k, ι '' L ⊆ D.domain k →
      MeasurableSet ((fun y => D.map k ⟨t, y⟩) '' C') ∧
      conjugateKernelMeasure (Z (φ k)).S.base.metric (Z (φ k)).K (Z (φ k)).T (Z (φ k)).p
          ((Z (φ k)).T + t) ((fun y => D.map k ⟨t, y⟩) '' C') =
        ∫⁻ w in B, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E))
            ((Z (φ k)).S.base.metric ((Z (φ k)).T + t)) (fk k) w) *
          ENNReal.ofReal ((Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (fk k w) ((Z (φ k)).T + t))
          ∂modelHaar (E := E) ∧
      ∀ w ∈ B, ∀ i j, paramGramMatrix (I := 𝓘(ℝ, E))
          ((Z (φ k)).S.base.metric ((Z (φ k)).T + t)) (fk k) w i j =
        rowSliceMetricCoord ((Z (φ k)).S.base.metric ((Z (φ k)).T + t))
          (fun y => D.map k (c.toSpaceTime (y, τ))) c' (e w, e (β i), e (β j)) := by
    intro k hdom
    set W := c'.target ∩ c'.symm ⁻¹' {y | c.toSpaceTime (y, τ) ∈ D.domain k} with hW
    have hWo : IsOpen W :=
      c'.isOpen_inter_preimage_symm ((D.domain_open k).preimage (continuous_chartSlice c ht))
    have hhs : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
        (fun q => D.map k (c.toSpaceTime (c'.symm q, τ))) W :=
      (D.slice_smooth c k t ht).comp (hcs.mono inter_subset_left) (fun q hq => hq.2)
    have hfks : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fk k) (e ⁻¹' W) :=
      hhs.comp e.contDiff.contMDiff.contMDiffOn (fun w hw => hw)
    have hBW : B ⊆ e ⁻¹' W := fun w hw => ⟨hLt hw, hdom ⟨e w, hw, rfl⟩⟩
    have hinj : InjOn (fk k) B := by
      intro w₁ h₁ w₂ h₂ h12
      have h := D.injOn k _ (hdom ⟨e w₁, h₁, rfl⟩) _ (hdom ⟨e w₂, h₂, rfl⟩) rfl h12
      have h' := congrArg Prod.fst (c.injective_toSpaceTime h)
      exact e.injective (hci h₁ h₂ h')
    have himg : (fun y => D.map k ⟨t, y⟩) '' C' = fk k '' B := by
      rw [← hσL, image_image, hB, show fk k = (fun q => D.map k (ι q)) ∘ e from rfl, image_comp,
        image_preimage_eq L e.surjective]
      rfl
    have hmeas : MeasurableSet (fk k '' B) :=
      (hBc.image_of_continuousOn (hfks.continuousOn.mono hBW)).isClosed.measurableSet
    have ht0 : (Z (φ k)).T + t < (Z (φ k)).T := by linarith [hsw.2]
    refine ⟨himg ▸ hmeas, ?_, fun w hw i j => ?_⟩
    · rw [himg, conjugateKernelMeasure_of_lt _ _ ht0, withDensity_apply _ hmeas, sliceVolume]
      exact lintegral_image_compact_eq _ (hWo.preimage e.continuous) hBc hBW
        (hfks.of_le (by simp)) hinj _
    · have hw' : w ∈ e ⁻¹' W := hBW hw
      have hh : MDifferentiableAt (𝓡 c.dim) 𝓘(ℝ, E)
          (fun q => D.map k (c.toSpaceTime (c'.symm q, τ))) (e w) :=
        (hhs.contMDiffAt (hWo.mem_nhds hw')).mdifferentiableAt (by simp)
      have hem : MDifferentiableAt 𝓘(ℝ, E) (𝓡 c.dim) e w :=
        (e.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
      have hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fk k) w =
          (mfderiv (𝓡 c.dim) 𝓘(ℝ, E) (fun q => D.map k (c.toSpaceTime (c'.symm q, τ)))
            (e w)).comp (e : E →L[ℝ] EuclideanSpace ℝ (Fin c.dim)) := by
        rw [show fk k = (fun q => D.map k (c.toSpaceTime (c'.symm q, τ))) ∘ e from rfl,
          mfderiv_comp w hh hem, mfderiv_eq_fderiv, e.fderiv]
        ext v
        rfl
      rw [paramGramMatrix_apply, hd']
      rfl
  -- the limit Gram matrices, reindexed to `Fin (dim E)`
  set σi : Fin (Module.finrank ℝ E) ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin c.dim))) :=
    finCongr hfr with hσi
  have heβ' (i) : e (β i) = DifferentialGeometry.Tensor.Coordinates.chartModelBasis
      (EuclideanSpace ℝ (Fin c.dim)) (σi i) :=
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.modelEquiv_basis hfr i
  set H : E → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun w i j => paramGramMatrix (I := 𝓡 c.dim) (c.metric t) c'.symm (e w) (σi i) (σi j) with hH
  have hJH (w : E) : J (e w) = Real.sqrt (Matrix.of (H w)).det := by
    rw [hJ, paramDensity_apply, ← Matrix.det_submatrix_equiv_self σi]
    rfl
  have hHs (w : E) (i j) : H w i j = sliceMetricCoord (c.metric t) c' (e w, e (β i), e (β j)) := by
    rw [heβ', heβ']
    rfl
  have hext : ∀ q ∈ c'.target, q ∈ (extChartAt (𝓡 c.dim) z₀).target := fun q hq => by
    rw [extChartAt_target]
    exact ⟨hq, mem_range_self q⟩
  have hCc : ContinuousOn (chartCoeff (c.metric t) z₀) (extChartAt (𝓡 c.dim) z₀).target :=
    (contDiffOn_chartCoeff (c.metric t) (by simp) z₀).continuousOn
  have hHc : ContinuousOn H B := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have h1 : ContinuousOn (fun w => chartCoeff (c.metric t) z₀ (e w)) B :=
      hCc.comp e.continuous.continuousOn (fun w hw => hext _ (hLt hw))
    exact (h1.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hSc : IsCompact (H '' B) := hBc.image_of_continuousOn hHc
  -- bounds for `J` on `L`
  have hJc : ContinuousOn J c'.target :=
    continuousOn_paramDensity (c.metric t) c'.open_target (hcs.of_le (by simp))
  have hJpos : ∀ q ∈ c'.target, 0 < J q := fun q hq =>
    RicciFlow.Analysis.Manifold.ParamDensityTransfer.paramDensity_pos_of_injective _ _
      (injective_mfderiv_extChartAt_symm (I := 𝓡 c.dim) z₀ (hext q hq))
  obtain ⟨q₁, hq₁, hmin⟩ := hLc.exists_isMinOn hLne (hJc.mono hLt)
  set m := J q₁ with hmdef
  have hm : 0 < m := hJpos q₁ (hLt hq₁)
  obtain ⟨Λ, hΛ⟩ := hLc.exists_bound_of_continuousOn (hJc.mono hLt)
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ q₁ hq₁)
  -- the parameters
  set η : ℝ := min (δ / 2) (1 / 2) with hηdef
  have hη0 : 0 ≤ η := by positivity
  obtain ⟨ρ, hρ, hρc⟩ := exists_sqrtDet_close hSc (δ := m * η) (by positivity)
  set HB : ℝ := (modelHaar (E := E) B).toReal with hHB
  have hHB0 : 0 ≤ HB := ENNReal.toReal_nonneg
  set δ₂ : ℝ := δ / (2 * (2 * Λ + 1) * (HB + 1)) with hδ₂
  have hδ₂0 : 0 < δ₂ := by positivity
  obtain ⟨k0, hk0⟩ := D.slice_metric c t ht c' (chart_mem_atlas _ z₀) L hLt hLc
    (fun z hz => hιR ⟨z, hz, rfl⟩) 0 (ρ * (sc * sc)) (by positivity)
  filter_upwards [D.exhausts _ hιK hιR, eventually_ge_atTop k0,
    D.density_tendsto _ hιK hιR δ₂ hδ₂0] with k hdom hk hdens
  obtain ⟨hmeas, hY, hP⟩ := hkernel k hdom
  refine ⟨hmeas, ?_⟩
  have hpt : ∀ w ∈ B, ENNReal.ofReal (1 - η) *
      (ENNReal.ofReal (J (e w)) * ENNReal.ofReal (D.densityLimit (ι (e w)))) ≤
      ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E))
          ((Z (φ k)).S.base.metric ((Z (φ k)).T + t)) (fk k) w) *
        ENNReal.ofReal ((Z (φ k)).K (Z (φ k)).p (Z (φ k)).T (fk k w) ((Z (φ k)).T + t)) +
      ENNReal.ofReal (δ₂ * (2 * Λ + 1)) := by
    intro w hw
    have hwL : e w ∈ L := hw
    refine ofReal_mul_le_of_close hm (hmin hwL) ((le_abs_self _).trans (hΛ _ hwL)) hη0
      (min_le_right _ _) ?_ (hdens _ ⟨e w, hw, rfl⟩)
    rw [hJH w, paramDensity_apply]
    refine hρc (H w) ⟨w, hw, rfl⟩ _ fun i j => ?_
    have hPw := hP w hw i j
    rw [paramGramMatrix_apply] at hPw
    rw [hPw, hHs w i j]
    have h1 := hk0 k hk 0 le_rfl (e w, sc • e (β i), sc • e (β j)) ⟨hwL, heβ i, heβ j⟩
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    rw [rowSliceMetricCoord_smul, sliceMetricCoord_smul, ← mul_sub, abs_mul,
      abs_of_pos (by positivity)] at h1
    have hss : 0 < sc * sc := by positivity
    nlinarith
  have hint := setLIntegral_mono' (μ := modelHaar (E := E)) hBm hpt
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right' _ aemeasurable_const,
    setLIntegral_const, ← hX] at hint
  rw [hY]
  refine le_add_ofReal_of_scaled hη0 (by linarith [min_le_right (δ / 2) (1 / 2)])
    (min_le_left _ _) prob_le_one ?_ hint
  rw [← ENNReal.ofReal_toReal hBfin, ← hHB, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hδ₂, div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hδ (by linarith : (0 : ℝ) < 2 * Λ + 1)]

end LimitRowSpacetimeMaps

end RicciFlow.Bamler.Structure
