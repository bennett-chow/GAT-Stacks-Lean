/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartKernelFloorProof
import RicciFlow.Bamler.Structure.CentredFlatWindowLocalGeometryProof
import RicciFlow.Geometry.Metric.DiracMoment
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.AreaInequality
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # The pole mass in the unit chart ball, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7111–7116, citing `HKCenterConstantRmBound`), i.e. Bamler I,
arXiv:2008.07093v3, `Prop_Var_location_Ric_bound`, `HK08-arxiv-3.tex` lines 1907–1912.

`centredChartPoleMass` proves `CentredChartPoleMassStatement`
(`CentredChartKernelFloorProof.lean`) outright, in three steps.

* **Kernel location** (`conjugateKernelMeasure_edistBall_ge`). On a Ricci flow with a kernel
  on a slab containing `[T - 1, T + 1]`, regular there, if `|Ric| ≤ 1` on `[T - 1/8, T]` at
  the points of the time-`T` ball `B(p, T, 1/4)`, then the terminal worldline moment bound
  (`kernel_terminal_worldline_moment_le`) gives `∫ d_{T-θ}(p, ·) dν_{p,T;T-θ} ≤ C √θ`, and
  Markov's inequality gives `ν_{p,T;T-θ}(B(p, T - θ, 1/4)) ≥ 3/4` once `C √θ ≤ 1/16`.
* **Chart area inequality** (`setLIntegral_image_le_of_pullback_le`). If `χ^* g ≤ λ δ` on a
  set `B` of `ℝ⁴`, then `∫_{χ(B)} φ dvol_g ≤ λ² ∫_B φ ∘ χ dz` (area inequality, the density
  bound `paramDensity_le_rpow_mul_sqrt_det` and the normalization of the model Haar measure).
* **Assembly.** The local geometry of the flat window (`centredFlatWindowLocalGeometry'`) gives
  `|Ric| ≤ 1` near the pole; its uniform slices give `½ δ ≤ χᵢ^* g(Tᵢ - θ) ≤ (6/5) δ` on
  `B̄(0, 1)` eventually; the ball capture (`chartBallCapture'`) puts `B(pᵢ, Tᵢ - θ, 1/4)` inside
  `χᵢ(B(0, 1))`; so `3/4 ≤ (36/25) ∫_{B(0,1)} K(pᵢ, Tᵢ; χᵢ z, Tᵢ - θ) dz`.

The curvature radius hypothesis of the statement is not used: flat window convergence on
regular rows already bounds `|Ric|` near the pole. No `hCharts`, Prop 17.3, Cor 17.2,
Nash-transfer, limit-flow or `hBoot` input is used.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff ENNReal NNReal Topology

local notation "E4" => EuclideanSpace ℝ (Fin 4)

universe u uE
namespace RicciFlow.Bamler.Structure

/-! ## Kernel location -/

/-- The constant of the terminal worldline moment bound over the backward time `1/8`, with
`|Ric| ≤ 1` on balls of radius `1/4`. -/
def poleMassConstant (n : ℕ) : ℝ :=
  localKernelLocationConstant n ((1 / 4) / Real.sqrt (1 / 8)) (1 * (1 / 8))

theorem poleMassConstant_nonneg (n : ℕ) : 0 ≤ poleMassConstant n :=
  (localKernelLocationConstant_pos n (by positivity)).le

section Generic

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Kernel location under a local Ricci bound** (`Prop_Var_location_Ric_bound` with
Markov's inequality). If `|Ric| ≤ 1` on `[T - 1/8, T]` at the points of `B(p, T, 1/4)` and
`C √θ ≤ 1/16`, then the conjugate kernel measure based at `(p, T)` gives mass at least `3/4`
at time `T - θ` to the ball `B(p, T - θ, 1/4)`. -/
theorem conjugateKernelMeasure_edistBall_ge {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    {T : ℝ} (ha : a ≤ T - 1) (hb : T + 1 ≤ b) (hreg : Icc (T - 1) (T + 1) ⊆ D.regular)
    {p : M} (hRic : ∀ s ∈ Icc (T - 1 / 8) T, ∀ y : M,
      riemannianEDistOf (S.base.metric T) p y < ENNReal.ofReal (1 / 4) →
        Real.sqrt (normSq0S (S.base.metric s) y 2 (S.ricciAt s y)) ≤ 1)
    {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (1 / 8))
    (hC : poleMassConstant (Module.finrank ℝ E) * Real.sqrt θ ≤ 1 / 16) :
    ENNReal.ofReal (3 / 4) ≤ conjugateKernelMeasure S.base.metric K T p (T - θ)
      {y | riemannianEDistOf (S.base.metric (T - θ)) p y < ENNReal.ofReal (1 / 4)} := by
  let g := S.base.metric
  have hgT := hS.smoothMetric.locallySmoothOn_of_subset_regular hreg
  have hK' : IsEvolvingHeatKernel g (T - 1 / 2) (T + 1) K :=
    hK.restrict_of_collar hgT ha (by linarith) (by linarith) hb
  have hreg2 : Icc (T - 1 / 2) (T + 1) ⊆ D.regular :=
    fun s hs => hreg ⟨by linarith [hs.1], hs.2⟩
  have hg' : MetricFamilyLocallySmoothOn g (T - 1 / 2) (T + 1) :=
    hS.smoothMetric.locallySmoothOn_of_subset_regular hreg2
  have hcar : Icc (T - 1 / 2) (T + 1) ⊆ D.carrier := hreg2.trans D.regular_subset
  have hreg' : Ioo (T - 1 / 2) (T + 1) ⊆ D.regular := Ioo_subset_Icc_self.trans hreg2
  have ht : T - θ ∈ Icc (T - 1 / 8) T := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hmom := kernel_terminal_worldline_moment_le S hS (a₀ := T - 1 / 2) (b₀ := T + 1)
    (θ := T - 1 / 8) (b := T) (R := 1 / 4) (Λ := 1) (by linarith) (by norm_num) zero_le_one
    hcar hreg' hg' (by linarith) (by linarith) p hRic K hK' (T - θ) ht
  rw [show T - (T - 1 / 8) = 1 / 8 by ring, show T - (T - θ) = θ by ring,
    riemannianWassersteinOne_comm, riemannianWassersteinOne_dirac_toReal_eq_integral,
    coe_conjugateKernelProbability] at hmom
  have hint := hmom.trans hC
  set ν := conjugateKernelMeasure g K T p (T - θ) with hν
  have : IsProbabilityMeasure ν :=
    hK'.isProbabilityMeasure_conjugate (by linarith [ht.1]) ht.2 (by linarith) p
  set f : M → ℝ := fun y => (riemannianEDistOf (g (T - θ)) p y).toReal with hf
  have hfc : Continuous f := continuous_riemannianEDistOf_toReal _ p
  have hfi : Integrable f ν :=
    hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun y => (ENNReal.toReal_nonneg : 0 ≤ f y)) hfi (1 / 4)
  set A : Set M := {y | riemannianEDistOf (g (T - θ)) p y < ENNReal.ofReal (1 / 4)}
  set B : Set M := {y | 1 / 4 ≤ f y}
  have hB : (ν B).toReal ≤ 1 / 4 := by
    have h := hmk.trans hint
    rw [measureReal_def] at h
    linarith
  have hAB : univ ⊆ A ∪ B := by
    intro y _
    by_cases hy : y ∈ A
    · exact Or.inl hy
    · refine Or.inr ?_
      have hy' : ¬ riemannianEDistOf (g (T - θ)) p y < ENNReal.ofReal (1 / 4) := hy
      have hle : ENNReal.ofReal (1 / 4) ≤ riemannianEDistOf (g (T - θ)) p y := not_lt.mp hy'
      exact (ENNReal.ofReal_le_iff_le_toReal (riemannianEDistOf_ne_top _ p y)).mp hle
  have h1 : (1 : ℝ≥0∞) ≤ ν A + ν B :=
    measure_univ.symm.le.trans ((measure_mono hAB).trans (measure_union_le A B))
  have h2 : 1 ≤ (ν A).toReal + (ν B).toReal := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
      measure_ne_top _ _⟩) h1
    rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at h
  exact ENNReal.ofReal_le_of_le_toReal (by linarith)

end Generic

/-! ## The chart area inequality -/

section Area

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Chart area inequality.** If the pulled-back metric `χ^* g` is at most `λ δ` on a
measurable set `B ⊆ ℝ⁴` inside the open domain of the `C¹` map `χ`, then
`∫_{χ(B)} φ dvol_g ≤ λ² ∫_B φ ∘ χ dz` for every `φ ≥ 0`. -/
theorem setLIntegral_image_le_of_pullback_le (hdim : Module.finrank ℝ E = 4)
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {χ : E4 → M} {U B : Set E4} (hU : IsOpen U)
    (hB : MeasurableSet B) (hBU : B ⊆ U) (hχ : ContMDiffOn 𝓘(ℝ, E4) 𝓘(ℝ, E) 1 χ U)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hup : ∀ z ∈ B, ∀ v : E4, g.inner (χ z) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ z v)
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ z v) ≤ lam * ‖v‖ ^ 2)
    (φ : M → ℝ≥0∞) :
    ∫⁻ y in χ '' B, φ y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g ≤
      ENNReal.ofReal (lam ^ 2) * ∫⁻ z in B, φ (χ z) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  set b : OrthonormalBasis (Fin 4) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  set e : E ≃ₗᵢ[ℝ] E4 := b.repr
  set e' : E ≃L[ℝ] E4 := e.toContinuousLinearEquiv
  set B' : Set E := e' ⁻¹' B with hB'def
  have hU' : IsOpen (e' ⁻¹' U) := hU.preimage e'.continuous
  have hB' : MeasurableSet B' := hB.preimage e'.continuous.measurable
  have hBU' : B' ⊆ e' ⁻¹' U := preimage_mono hBU
  have hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 (χ ∘ e') (e' ⁻¹' U) :=
    hχ.comp e'.contDiff.contMDiff.contMDiffOn (fun x hx => hx)
  have himg : (χ ∘ e') '' B' = χ '' B := by
    rw [image_comp, hB'def, e'.surjective.image_preimage]
  have h1 := lintegral_image_le_lintegral_paramDensity_mul (I := 𝓘(ℝ, E)) g hU' hB' hBU' hF φ
  rw [himg] at h1
  -- the density bound
  obtain ⟨D, hD⟩ : ∃ D : ℝ,
      D = Real.sqrt (LinearMap.BilinForm.toMatrix (chartModelBasis E) (innerₗ E)).det :=
    ⟨_, rfl⟩
  have hpd : ∀ x ∈ B', paramDensity (I := 𝓘(ℝ, E)) g (χ ∘ e') x ≤ lam ^ 2 * D := by
    intro x hx
    refine (paramDensity_le_rpow_mul_sqrt_det (I := 𝓘(ℝ, E)) g (χ ∘ e') x
      (B := innerₗ E) (fun u v => real_inner_comm v u) hlam (fun v => ?_)).trans_eq ?_
    · have hd : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (χ ∘ e') x v =
          mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E) χ (e' x) (e' v) :=
        RicciFlow.Analysis.Manifold.PulledBackTests.mfderiv_comp_comp_equiv χ id e' x v
      have hnorm : innerₗ E v v = ‖e' v‖ ^ 2 := by
        rw [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
        exact (congrArg (· ^ 2) (e.norm_map v)).symm
      rw [hd, hnorm]
      exact hup (e' x) hx (e' v)
    · have hexp : (Module.finrank ℝ E : ℝ) / 2 = 2 := by rw [hdim]; norm_num
      rw [hD, hexp, Real.rpow_two]
  -- the normalization of the model Haar measure
  have hvol : (volume : Measure E) = ENNReal.ofReal D • modelHaar (E := E) := by
    have h := addHaar_withDensity_sqrt_det_gramMatrix_eq_volume (chartModelBasis E)
    have hm : LinearMap.BilinForm.toMatrix (chartModelBasis E) (innerₗ E) =
        Matrix.of fun i j => inner ℝ (chartModelBasis E i) (chartModelBasis E j) := by
      ext i j
      rw [LinearMap.BilinForm.toMatrix_apply, innerₗ_apply_apply, Matrix.of_apply]
    rw [hD, hm, ← h, modelHaar, withDensity_const]
  have hD0 : 0 ≤ D := hD ▸ Real.sqrt_nonneg _
  have hmp : MeasurePreserving e (volume : Measure E) (volume : Measure E4) :=
    e.measurePreserving
  calc ∫⁻ y in χ '' B, φ y ∂riemannianVolumeMeasure 𝓘(ℝ, E) M g
      ≤ ∫⁻ x in B', ENNReal.ofReal (paramDensity (I := 𝓘(ℝ, E)) g (χ ∘ e') x) *
          φ ((χ ∘ e') x) ∂modelHaar (E := E) := h1
    _ ≤ ∫⁻ x in B', ENNReal.ofReal (lam ^ 2) * (ENNReal.ofReal D * φ (χ (e x)))
          ∂modelHaar (E := E) := by
        refine setLIntegral_mono' hB' fun x hx => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hpd x hx)) (by positivity)
    _ = ENNReal.ofReal (lam ^ 2) * ∫⁻ x in B', φ (χ (e x)) ∂(volume : Measure E) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hvol, Measure.restrict_smul,
          lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (lam ^ 2) * ∫⁻ z in B, φ (χ z) := by
        congr 1
        exact hmp.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
          (fun z => φ (χ z)) B

end Area

/-! ## The assembly -/

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The arithmetic of the threshold `θ₀ = min(1/8, 1/(16 C + 16))²`. -/
theorem poleMass_threshold {C θ : ℝ} (hC : 0 ≤ C)
    (hθ : θ ∈ Ioc (0 : ℝ) (min (1 / 8) (1 / (16 * C + 16)) ^ 2)) :
    θ ∈ Ioc (0 : ℝ) (1 / 8) ∧ C * Real.sqrt θ ≤ 1 / 16 := by
  set m := min (1 / 8 : ℝ) (1 / (16 * C + 16)) with hm
  have hm0 : 0 ≤ m := le_min (by norm_num) (by positivity)
  have hm8 : m ≤ 1 / 8 := min_le_left _ _
  have hmC : m ≤ 1 / (16 * C + 16) := min_le_right _ _
  refine ⟨⟨hθ.1, hθ.2.trans ?_⟩, ?_⟩
  · nlinarith
  · have hs : Real.sqrt θ ≤ m := by
      calc Real.sqrt θ ≤ Real.sqrt (m ^ 2) := Real.sqrt_le_sqrt hθ.2
        _ = m := Real.sqrt_sq hm0
    have h16 : C * (1 / (16 * C + 16)) ≤ 1 / 16 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    exact (mul_le_mul_of_nonneg_left (hs.trans hmC) hC).trans h16

/-- **The pole mass in the unit chart ball**, proved. -/
theorem centredChartPoleMass : CentredChartPoleMassStatement.{u} E := by
  intro hdim X T p hreg hks htime _ U χ hch hflat
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  set C := poleMassConstant (Module.finrank ℝ E) with hCdef
  have hC0 : 0 ≤ C := poleMassConstant_nonneg _
  refine ⟨min (1 / 8) (1 / (16 * C + 16)) ^ 2, by positivity, fun θ hθ => ?_⟩
  obtain ⟨hθ8, hCθ⟩ := poleMass_threshold hC0 hθ
  have hgeo := centredFlatWindowLocalGeometry' hdim X T p U χ hreg hch hflat 0
  have hsl := hflat.uniform_slice hreg hch (by norm_num) (by norm_num)
    (isCompact_closedBall (0 : E4) 1) 0 (by norm_num : (0 : ℝ) < 1 / 5)
  filter_upwards [hgeo, hsl] with i hgi hsi
  obtain ⟨hKU, hsl⟩ := hsi
  set g := (X i).data.S.base.metric with hgdef
  set s : ℝ := T i - θ with hsdef
  have hp0 : χ i 0 = p i := (hch.1 i).2.2
  -- `|Ric| ≤ 1` near the pole
  have hRic : ∀ r ∈ Icc (T i - 1 / 8) (T i), ∀ y : (X i).data.M,
      riemannianEDistOf (g (T i)) (p i) y < ENNReal.ofReal (1 / 4) →
        Real.sqrt (normSq0S (g r) y 2 ((X i).data.S.ricciAt r y)) ≤ 1 := by
    intro r hr y hy
    refine (hgi 0 (mem_closedBall_self le_rfl)).2 (T i) ⟨by linarith, by linarith⟩ r
      ⟨hr.1, by linarith [hr.2]⟩ y ?_
    rwa [hp0]
  have hmass := conjugateKernelMeasure_edistBall_ge (X i).data.S (X i).data.isSolution
    (X i).isKernel (hks i) (htime i) (hreg i) hRic hθ8 hCθ
  -- the pulled-back metric at time `s` on `B̄(0, 1)`
  have hs : s ∈ Icc (T i + -1 / 8) (T i + 1 / 8) :=
    ⟨by linarith [hθ8.2], by linarith [hθ8.1]⟩
  have hC0' : ∀ z ∈ closedBall (0 : E4) 1, ∀ u : E4, ‖u‖ ≤ 1 →
      |pullbackMetricCoefficients (g s) (χ i) z u u - ‖u‖ ^ 2| ≤ 1 / 5 := by
    intro z hz u hu
    have h := hsl s hs z hz u u hu hu
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, real_inner_self_eq_norm_sq] at h
    rw [pullbackMetricCoefficients_apply]
    exact h
  have hlow : ∀ z ∈ closedBall (0 : E4) 1, ∀ v : E4,
      1 / 2 * ‖v‖ ^ 2 ≤ pullbackMetricCoefficients (g s) (χ i) z v v := by
    intro z hz v
    refine le_bilin_of_unit _ (fun u hu => ?_) v
    have h := (abs_le.mp (hC0' z hz u hu.le)).1
    rw [hu] at h
    linarith
  have hup : ∀ z ∈ closedBall (0 : E4) 1, ∀ v : E4,
      pullbackMetricCoefficients (g s) (χ i) z v v ≤ 6 / 5 * ‖v‖ ^ 2 := by
    intro z hz v
    refine RicciFlow.Analysis.Manifold.bilin_apply_self_le_of_unit _ (fun u hu => ?_) v
    have h := (abs_le.mp (hC0' z hz u hu)).2
    have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu
    linarith
  -- the ball `B(pᵢ, s, 1/4)` lies in `χᵢ(B(0, 1))`
  have hcap : {y | riemannianEDistOf (g s) (p i) y < ENNReal.ofReal (1 / 4)} ⊆
      χ i '' ball (0 : E4) 1 := by
    intro y hy
    have hq : (1 / 4 : ℝ) ≤ Real.sqrt (1 / 2) * (1 / 2) := by
      have : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    have hhalf : closedBall (0 : E4) (1 / 2) ⊆ closedBall (0 : E4) 1 :=
      closedBall_subset_closedBall (by norm_num)
    obtain ⟨w, hw, hwy⟩ := RicciFlow.Geometry.chartBallCapture'.{u} E 4 (X i).data.M
      (g s) (χ i) (U i) 0 (1 / 2) (1 / 2) hdim.symm (hch.1 i).1 (hch.2.2 i).1 (by norm_num)
      (hhalf.trans hKU) (fun z hz v => hlow z (hhalf hz) v) y
      (by rw [hp0]; exact (show _ < _ from hy).trans_le (ENNReal.ofReal_le_ofReal hq))
    refine ⟨w, ?_, hwy⟩
    rw [mem_ball, dist_zero_right]
    have := mem_closedBall_zero_iff.mp hw
    linarith
  -- the kernel column and its continuity
  have hsT : s < T i := by linarith [hθ8.1]
  have hks' : (X i).kernelStart ≤ s := by linarith [hks i, hθ8.2]
  have htT : T i ≤ (X i).time := by linarith [htime i]
  have hKc : Continuous fun y => (X i).kernel (p i) (T i) y s :=
    ((X i).isKernel.smooth.contMDiff_spatial hks' hsT htT).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hKpos : ∀ y, 0 < (X i).kernel (p i) (T i) y s :=
    fun y => (X i).isKernel.positive s (T i) hks' hsT htT (p i) y
  have hχc : ContinuousOn (χ i) (closedBall (0 : E4) 1) :=
    (hch.2.2 i).1.continuousOn.mono hKU
  have hint : IntegrableOn (fun z => (X i).kernel (p i) (T i) (χ i z) s) (ball (0 : E4) 1) :=
    ((hKc.comp_continuousOn hχc).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  -- mass in the chart image
  have : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace _
  have hν : conjugateKernelMeasure g (X i).kernel (T i) (p i) s (χ i '' ball (0 : E4) 1) =
      ∫⁻ y in χ i '' ball (0 : E4) 1, ENNReal.ofReal ((X i).kernel (p i) (T i) y s)
        ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X i).data.M (g s) := by
    rw [conjugateKernelMeasure_of_lt g (X i).kernel hsT (p i), withDensity_apply']
    rfl
  have harea := setLIntegral_image_le_of_pullback_le hdim (g s) (hch.1 i).1
    measurableSet_ball (ball_subset_closedBall.trans hKU)
    ((hch.2.2 i).1.of_le (by exact_mod_cast le_top)) (by norm_num : (0 : ℝ) ≤ 6 / 5)
    (fun z hz v => by
      rw [← pullbackMetricCoefficients_apply]
      exact hup z (ball_subset_closedBall hz) v)
    (fun y => ENNReal.ofReal ((X i).kernel (p i) (T i) y s))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z => (hKpos (χ i z)).le), ← ENNReal.ofReal_mul (by norm_num)] at harea
  have hfin := hmass.trans ((measure_mono hcap).trans (hν.le.trans harea))
  have hI0 : 0 ≤ ∫ z in ball (0 : E4) 1, (X i).kernel (p i) (T i) (χ i z) s :=
    setIntegral_nonneg measurableSet_ball fun z _ => (hKpos (χ i z)).le
  have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfin
  nlinarith

end RicciFlow.Bamler.Structure
