/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingGram
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaFormula
import DifferentialGeometry.Geometry.Metric.Approximation.FiniteMetric.Smoothing

/-! # Volume lower bound for the chart images of a slice convergence

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of Theorem
`Thm_limit_from_strong_splitting` (line 5331), "the chart volumes converge".

We prove `SliceChartVolumeLowerStatement` (the volume child of
`RicciFlow.Bamler.Structure.LimitFromStrongSplittingGram`).

Proof. Take the chart `c` of `N` at `z₀` and a linear identification `e : E ≃ ℝ^d`
(`d = dim E`), scaled so that it maps the model basis `β` of `E` into the unit ball. The
limit Gram matrix `Q₀ = [g_{c}(q₀)(e βₐ, e β_b)]` at `q₀ = c z₀` is positive definite, so
by continuity of `det` there is `ε > 0` with `det P ≥ det Q₀ / 2` whenever the entries
of `P` are `ε`-close to those of `Q₀`. The chart coefficients of `g` are continuous, so on
a small closed ball `K` around `q₀` they are `ε / 2`-close to `Q₀`; by the `C⁰`
convergence of the pulled back metrics, eventually the row coefficients are `ε / 2`-close
to those of `g` on `K`. For `f = chartᵢ ∘ c.symm ∘ e`, injective and smooth on
`B = e⁻¹ K`, the area formula (`riemannianVolumeMeasure_image_eq`) gives
`vol(f B) = ∫_B √det(Gram of f) ≥ √(det Q₀ / 2) · Leb(B) > 0`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.MetricSmoothing
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Matrix facts -/

/-- Near a matrix of positive determinant, the determinant is at least half of it. -/
theorem exists_half_det_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : 0 < Q.det) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Matrix (Fin n) (Fin n) ℝ,
      (∀ a b, |P a b - Q a b| ≤ ε) → Q.det / 2 ≤ P.det := by
  have hc : Continuous (fun P : Fin n → Fin n → ℝ => (Matrix.of P).det) :=
    Continuous.matrix_det (by exact continuous_id)
  obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp hc (Matrix.of.symm Q) (Q.det / 2)
    (by positivity)
  refine ⟨δ / 2, by positivity, fun P hP => ?_⟩
  have hd : dist (Matrix.of.symm P) (Matrix.of.symm Q) < δ := by
    rw [dist_pi_lt_iff hδ]
    intro a
    rw [dist_pi_lt_iff hδ]
    intro b
    rw [Real.dist_eq]
    have := hP a b
    simp only [Matrix.of_symm_apply]
    linarith
  have h2 := h _ hd
  simp only [Equiv.apply_symm_apply, Real.dist_eq] at h2
  have := (abs_lt.mp h2).1
  linarith

/-- The Gram matrix of a positive definite symmetric form on a basis has positive
determinant. -/
theorem det_gram_pos_of_basis {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (b : Module.Basis (Fin n) ℝ V) (C : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ v w, C v w = C w v)
    (hp : ∀ v, v ≠ 0 → 0 < C v v) :
    0 < (Matrix.of fun a c => C (b a) (b c)).det := by
  have h := (LinearMap.BilinForm.posDef_toQuadraticMap_iff_matrix b C ⟨hs⟩).mp
    (fun v hv => by simpa [LinearMap.BilinMap.toQuadraticMap_apply] using hp v hv)
  have heq : LinearMap.BilinForm.toMatrix b C = Matrix.of fun a c => C (b a) (b c) := by
    ext a c
    simp [LinearMap.BilinForm.toMatrix_apply]
  rw [← heq]
  exact h.det_pos

/-! ## The volume child -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- **The chart images of a slice convergence have volume bounded below.** -/
theorem sliceChartVolumeLower : SliceChartVolumeLowerStatement.{u} E := by
  intro Y X φ t d N _ _ _ _ _ g hd L z₀ V hV
  classical
  set c := chartAt (EuclideanSpace ℝ (Fin d)) z₀ with hc
  set q₀ : EuclideanSpace ℝ (Fin d) := c z₀ with hq₀
  have hq₀t : q₀ ∈ c.target := c.map_source (mem_chart_source _ z₀)
  have hq₀t' : q₀ ∈ (extChartAt (𝓡 d) z₀).target := mem_extChartAt_target z₀
  have hcz : c.symm q₀ = z₀ := c.left_inv (mem_chart_source _ z₀)
  have hS (q v w : EuclideanSpace ℝ (Fin d)) :
      sliceMetricCoord g c (q, v, w) = chartCoeff g z₀ q v w := rfl
  -- the scaled linear identification `e : E ≃ ℝ^d`
  have hfr : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin, hd]
  let e₀ : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) := ContinuousLinearEquiv.ofFinrankEq hfr
  let β := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E
  set lam : ℝ := (1 + ∑ a, ‖e₀ (β a)‖)⁻¹ with hlam
  have hlam0 : 0 < lam := by positivity
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    e₀.trans (LinearEquiv.smulOfNeZero ℝ _ lam hlam0.ne').toContinuousLinearEquiv
  have he (v : E) : e v = lam • e₀ v := rfl
  have heβ (a) : e (β a) ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [mem_closedBall_zero_iff, he, norm_smul, Real.norm_of_nonneg hlam0.le, hlam,
      inv_mul_le_iff₀ (by positivity)]
    have := Finset.single_le_sum (f := fun a => ‖e₀ (β a)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ a)
    linarith
  -- the limit Gram matrix
  let Q₀ : Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
    Matrix.of fun a b => chartCoeff g z₀ q₀ (e (β a)) (e (β b))
  have hQ₀ : 0 < Q₀.det := by
    let C := chartCoeff g z₀ q₀
    let Cb : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun v w => C v w) (fun _ _ _ => by simp) (fun _ _ _ => by simp)
        (fun _ _ _ => by simp) (fun _ _ _ => by simp)
    have h := det_gram_pos_of_basis (β.map e.toLinearEquiv) Cb
      (fun v w => by simpa [Cb] using chartCoeff_symm g z₀ q₀ v w)
      (fun v hv => by simpa [Cb] using chartCoeff_pos g z₀ hq₀t' hv)
    convert h using 2
    ext a b
    simp [Q₀, Cb, C]
  obtain ⟨ε, hε, hdet⟩ := exists_half_det_le Q₀ hQ₀
  -- continuity of the chart coefficients of `g` at `q₀`
  have hCc : ContinuousAt (chartCoeff g z₀) q₀ :=
    (contDiffOn_chartCoeff g (by simp) z₀).continuousOn.continuousAt
      ((isOpen_extChartAt_target z₀).mem_nhds hq₀t')
  have hent : ∀ᶠ q in 𝓝 q₀, ∀ a b,
      |chartCoeff g z₀ q (e (β a)) (e (β b)) - Q₀ a b| ≤ ε / 2 := by
    simp only [eventually_all]
    intro a b
    have h1 : ContinuousAt (fun q => chartCoeff g z₀ q (e (β a)) (e (β b))) q₀ :=
      (hCc.clm_apply continuousAt_const).clm_apply continuousAt_const
    filter_upwards [h1.preimage_mem_nhds (Metric.closedBall_mem_nhds _ (half_pos hε))]
      with q hq
    simpa [Q₀, Real.dist_eq] using hq
  have hO : ∀ᶠ q in 𝓝 q₀, q ∈ c.target ∧ c.symm q ∈ V ∧ ∀ a b,
      |chartCoeff g z₀ q (e (β a)) (e (β b)) - Q₀ a b| ≤ ε / 2 := by
    refine (c.open_target.eventually_mem hq₀t).and (Filter.Eventually.and ?_ hent)
    exact (c.continuousAt_symm hq₀t).preimage_mem_nhds (by rw [hcz]; exact hV)
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hO
  set Kc := Metric.closedBall q₀ r with hKc
  have hKcc : IsCompact Kc := isCompact_closedBall _ _
  have hKct : Kc ⊆ c.target := fun q hq => (hrO hq).1
  have hKcom : IsCompact (c.symm '' Kc) :=
    hKcc.image_of_continuousOn (c.continuousOn_symm.mono hKct)
  obtain ⟨k0, hk0⟩ := L.metric_converges c (chart_mem_atlas _ z₀) Kc hKct hKcc 0 (ε / 2)
    (half_pos hε)
  -- the parameter set `B = e⁻¹ K`
  set B : Set E := e ⁻¹' Kc with hB
  have hBc : IsCompact B := e.toHomeomorph.isCompact_preimage.mpr hKcc
  have hBpos : 0 < modelHaar (E := E) B := by
    have hop : IsOpen (e ⁻¹' Metric.ball q₀ r) := Metric.isOpen_ball.preimage e.continuous
    have hne : (e ⁻¹' Metric.ball q₀ r).Nonempty := ⟨e.symm q₀, by simp [hr]⟩
    exact (hop.measure_pos _ hne).trans_le
      (measure_mono (preimage_mono Metric.ball_subset_closedBall))
  have hBfin : modelHaar (E := E) B ≠ (∞ : ℝ≥0∞) := hBc.measure_lt_top.ne
  set s := Real.sqrt (Q₀.det / 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  refine ⟨s * (modelHaar (E := E) B).toReal,
    mul_pos hs0 (ENNReal.toReal_pos hBpos.ne' hBfin), ?_⟩
  filter_upwards [L.exhausts _ hKcom, eventually_ge_atTop k0] with i hiK hik
  set G := (X (φ i)).S.base.metric ((X (φ i)).T + t) with hG
  let f : E → (X (φ i)).M := fun w => L.chart i (c.symm (e w))
  set W : Set (EuclideanSpace ℝ (Fin d)) := c.target ∩ c.symm ⁻¹' L.domain i with hW
  have hWo : IsOpen W := c.isOpen_inter_preimage_symm (L.domain_open i)
  have hhs : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (fun q => L.chart i (c.symm q)) W :=
    (L.chart_smooth i).comp (contMDiffOn_chart_symm.mono inter_subset_left) (fun q hq => hq.2)
  have hfs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f (e ⁻¹' W) :=
    hhs.comp e.contDiff.contMDiff.contMDiffOn (fun w hw => hw)
  have hBW : B ⊆ e ⁻¹' W := fun w hw => ⟨hKct hw, hiK ⟨e w, hw, rfl⟩⟩
  have hinj : InjOn f B := by
    intro w₁ hw₁ w₂ hw₂ h12
    have h1 := L.chart_injOn i (hiK ⟨e w₁, hw₁, rfl⟩) (hiK ⟨e w₂, hw₂, rfl⟩) h12
    exact e.injective (c.symm.injOn (by rw [c.symm_source]; exact hKct hw₁)
      (by rw [c.symm_source]; exact hKct hw₂) h1)
  have hUo : IsOpen (e ⁻¹' W) := hWo.preimage e.continuous
  have hvol := riemannianVolumeMeasure_image_eq (I := 𝓘(ℝ, E)) G hUo hBc.measurableSet hBW
    (hfs.of_le (by simp)) hinj
  -- the Gram entries of `f` are the row coordinate metric
  have hP (w : E) (hw : w ∈ e ⁻¹' W) (a b) :
      paramGramMatrix (I := 𝓘(ℝ, E)) G f w a b =
        rowSliceMetricCoord G (L.chart i) c (e w, e (β a), e (β b)) := by
    have hh : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) (fun q => L.chart i (c.symm q)) (e w) :=
      (hhs.contMDiffAt (hWo.mem_nhds hw)).mdifferentiableAt (by simp)
    have hem : MDifferentiableAt 𝓘(ℝ, E) (𝓡 d) e w :=
      (e.contDiff (n := 1)).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    have hd' : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f w =
        (mfderiv (𝓡 d) 𝓘(ℝ, E) (fun q => L.chart i (c.symm q)) (e w)).comp
          (e : E →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
      rw [show f = (fun q => L.chart i (c.symm q)) ∘ e from rfl, mfderiv_comp w hh hem,
        mfderiv_eq_fderiv, e.fderiv]
      ext v
      rfl
    rw [paramGramMatrix_apply, hd']
    rfl
  have hdens (w : E) (hw : w ∈ B) : s ≤ paramDensity (I := 𝓘(ℝ, E)) G f w := by
    rw [paramDensity_apply, hs]
    refine Real.sqrt_le_sqrt (hdet _ fun a b => ?_)
    have h1 := hk0 i hik 0 le_rfl (e w, e (β a), e (β b)) ⟨hw, heβ a, heβ b⟩
    simp only [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have h2 := (hrO hw).2.2 a b
    rw [← hS] at h2
    rw [hP w (hBW hw)]
    calc _ ≤ |rowSliceMetricCoord G (L.chart i) c (e w, e (β a), e (β b)) -
            sliceMetricCoord g c (e w, e (β a), e (β b))| +
          |sliceMetricCoord g c (e w, e (β a), e (β b)) - Q₀ a b| := abs_sub_le _ _ _
      _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
      _ = ε := add_halves ε
  have hvol' : sliceVolume (X (φ i)).S.base.metric ((X (φ i)).T + t) (f '' B) =
      ∫⁻ w in B, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) G f w) ∂modelHaar (E := E) :=
    hvol
  refine ⟨f '' B, (hBc.image_of_continuousOn (hfs.continuousOn.mono hBW)).isClosed.measurableSet,
    ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨c.symm (e w), (hrO hw).2.1, rfl⟩
  · rw [hvol']
    calc ENNReal.ofReal (s * (modelHaar (E := E) B).toReal)
        = ∫⁻ _ in B, ENNReal.ofReal s ∂modelHaar (E := E) := by
          rw [setLIntegral_const, ENNReal.ofReal_mul hs0.le, ENNReal.ofReal_toReal hBfin]
      _ ≤ ∫⁻ w in B, ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) G f w)
            ∂modelHaar (E := E) :=
          setLIntegral_mono' hBc.measurableSet fun w hw =>
            ENNReal.ofReal_le_ofReal (hdens w hw)

end RicciFlow.Bamler.Structure
