/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceKernelMassFloorProof
import RicciFlow.Analysis.Manifold.PullbackSegmentDistance
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.InjectiveAreaInequality
import DifferentialGeometry.Analysis.Integration.Measure.Parametric.DensityComparison
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-! # The backward slice ball volume floor (hVol, J417): proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2009.03244v2, Theorem 9.31 (smooth convergence on `ℛ*`).

* (V-1) `LimitRowChartUpperStatement`, proved by `limitRowChartUpper`: the upper analogue of
  `LimitRowSpacetimeMapsAlong'.chartLower`: eventually `(Ψ_k^σ)^* g_k(T_k + σ)(v, v) ≤ Λ |v|²`
  on `B̄(w, 3ε/2)` when `B(w, 2ε)` lies in the chart region of `ℛ*`.
* (V-2) `CoordBallImageVolumeFloorStatement`, proved by `coordBallImageVolumeFloor`: a map `Φ`
  of a coordinate ball `B(z, r)` of `ℝ^d`, `d = dim E`, smooth and injective on it with
  `Φ^* g ≥ λ |·|²`, has `|Φ(B(z, r))|_g ≥ v(d, λ, r) > 0`, with `v` independent of `Φ`, `g` and
  `z` (injective area inequality and the lower density comparison).
* `limitRowBackwardBallVolumeFloor_of_children`: the child
  `LimitRowBackwardBallVolumeFloorStatement` of `WeakBckwdsDevRowSliceKernelMassFloorProof.lean`
  over (V-1), (V-2). As in the proved
  `limitRowBackwardBallChartCapture`: the atlas chart `c'` at `q₀`, a coordinate ball
  `B(w₀, 2ε₀)` in the chart region of the exhaustion set `U_{k₀} ∋ c(q₀, t₀)`, `λ` (`chartLower`)
  and `Λ` (V-1); `ρ₀ = ε₀ / 8`, `r = min (ε₀ / 4) (ρ / (2 √Λ))`; the worldline step writes
  `p m = Ψ_m(σ, z')`; the slice read `Ψ_m^σ` is injective on `B(z', r)` (`injOn` of the glued
  maps, the charts are injective), so (V-2) gives `|Ψ_m^σ(B(z', r))| ≥ v`, and the image lies
  in `B_σ(p m, ρ)` since the image of a segment is short
  (`riemannianEDistOf_le_of_pullbackMetric_segment`, `√Λ r ≤ ρ / 2`).
* `limitRowBackwardBallVolumeFloor` and `weakBckwdsDevRowSliceKernelMassFloor'`: hVol and the
  frozen `WeakBckwdsDevRowSliceKernelMassFloorStatement'`, with no children.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death nor the static-limit times clause is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Child (V-1): uniform upper bound of the pulled back row metrics on a coordinate ball.**
The upper analogue of the proved `LimitRowSpacetimeMapsAlong'.chartLower`: for glued maps `D`
along `κ`, a regular chart `c`, an atlas chart `c'` and `B(w, 2ε)` in the chart region of `ℛ*`,
there are `Λ > 0` and `k₀` with `(Ψ_k^σ)^* g_k(T_k + σ)(v, v) ≤ Λ |v|²` on `B̄(w, 3ε/2)` for
`k ≥ k₀`.

*Why true.* The proof of `chartLower` with the inequality reversed: the limit chart metric
`(c'⁻¹)^* g^∞_σ` is continuous on the compact `B̄(w, 3ε/2)`, hence bounded by some `C` on unit
vectors; `joint_metric` (order `0`, tolerance `1`) on `B̄(w, 3ε/2) × B̄(0, 1)²` gives
`(Ψ_k^σ)^* g_k(u, u) ≤ C + 1` for `|u| ≤ 1`, eventually, and `bilin_apply_self_le_of_unit`
scales it to `Λ |v|²` with `Λ = C + 1`. About 80 lines. -/
def LimitRowChartUpperStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
    {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
    {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))} {M : ℕ} {a : ℝ}
    {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
    {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
    {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}
    (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ)
    (c : R.flow.RegularChart) {c' : OpenPartialHomeomorph c.Carrier (EuclideanSpace ℝ (Fin c.dim))},
    c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier →
    ∀ (w : ℝ × EuclideanSpace ℝ (Fin c.dim)) {ε : ℝ}, 0 < ε →
    Metric.ball w (2 * ε) ⊆ lrstChartRegion₀ c c' (limitRowStar Z φ R C M a hI hIn hcompat) →
    ∃ Lam : ℝ, 0 < Lam ∧ ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∀ q ∈ Metric.closedBall w (3 * ε / 2),
      ∀ hq : q.1 ∈ c.times, ∀ v : EuclideanSpace ℝ (Fin c.dim),
        pullbackMetricCoefficients ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
          (lrstSliceRead (D.map k) c c' q.1 hq) q.2 v v ≤ Lam * ‖v‖ ^ 2

variable (E) in
/-- **Child (V-2): the image of a coordinate ball under a coercive injective map has a volume
floor.** For `d = dim E`, `λ > 0` and `r > 0` there is `v > 0` such that for every Riemannian
manifold `(M, g)` modelled on `E` and every `Φ : ℝ^d → M`, smooth on an open `U ⊇ B(z, r)`,
injective on `B(z, r)` with `λ |w|² ≤ Φ^* g(w, w)` there: `|Φ(B(z, r))|_g ≥ v`.

*Why true.* With a linear isometry `e : E ≃ ℝ^d`, `F = Φ ∘ e` is smooth on `e⁻¹ U` and injective
on `e⁻¹ B(z, r) = B(e⁻¹ z, r)`; the injective area inequality
(`lintegral_paramDensity_mul_le_lintegral_image`, `φ = 1`) gives
`|Φ(B(z, r))|_g ≥ ∫_{B(e⁻¹z, r)} paramDensity g F`, and the lower density comparison
(`rpow_mul_sqrt_det_le_paramDensity`, `B = ⟪·, ·⟫_E`, `c = λ`) gives
`paramDensity g F ≥ λ^{d/2} √det G > 0` (`G` the Gram matrix of `⟪·, ·⟫_E` in
`chartModelBasis E`, positive definite). Hence `v = λ^{d/2} √det G · modelHaar(B(0, r))`,
positive and finite (`modelHaar` is an additive Haar measure, translation invariant). About
60-80 lines. -/
def CoordBallImageVolumeFloorStatement : Prop :=
  ∀ (d : ℕ), d = Module.finrank ℝ E → ∀ (lam r : ℝ), 0 < lam → 0 < r → ∃ v : ℝ, 0 < v ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      [T2Space M] [SigmaCompactSpace M]
      (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (Φ : EuclideanSpace ℝ (Fin d) → M)
      (U : Set (EuclideanSpace ℝ (Fin d))) (z : EuclideanSpace ℝ (Fin d)),
      IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U → Metric.ball z r ⊆ U →
      InjOn Φ (Metric.ball z r) →
      (∀ y ∈ Metric.ball z r, ∀ w,
        lam * ‖w‖ ^ 2 ≤ pullbackMetricCoefficients g Φ y w w) →
      ENNReal.ofReal v ≤
        Integral.Measure.riemannianVolumeMeasure 𝓘(ℝ, E) M g (Φ '' Metric.ball z r)

/-- **(V-1) proved: uniform upper bound of the pulled back row metrics on a coordinate ball**
(`LimitRowChartUpperStatement`; the proof of `chartLower` with the inequality reversed). -/
theorem limitRowChartUpper : LimitRowChartUpperStatement.{u} E := by
  intro _ Y Z φ R C M a hI hIn hcompat κ D c c' hc' w ε hε hball
  classical
  set Star := limitRowStar Z φ R C M a hI hIn hcompat with hStar
  set Kb : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := Metric.closedBall w (3 * ε / 2) with hKb
  have hKbc : IsCompact Kb := isCompact_closedBall w _
  have hKbs : Kb ⊆ lrstChartRegion₀ c c' Star :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  -- a slab of chart times around the times of `K_b`
  have hmemt : ∀ s : ℝ, |s - w.1| < 2 * ε → s ∈ c.times := by
    intro s hs
    have hb : (s, w.2) ∈ Metric.ball w (2 * ε) := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
      exact max_lt hs (by linarith)
    exact interior_subset (hball hb).1
  set lo : ℝ := w.1 - 7 * ε / 4 with hlo
  set hi : ℝ := w.1 + 7 * ε / 4 with hhi
  have hlot : lo ∈ c.times := hmemt _ (by rw [abs_lt]; constructor <;> linarith)
  have hhit : hi ∈ c.times := hmemt _ (by rw [abs_lt]; constructor <;> linarith)
  have hslab : Icc lo hi ⊆ c.times := c.ordConnected_times.out hlot hhit
  have hlohi : lo < hi := by linarith
  have hSol := c.isRicciFlowOn.isSolutionOn_closed hlohi hslab
  have hcs : ContMDiffOn (𝓡 c.dim) (𝓡 c.dim) ∞ c'.symm c'.target :=
    contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc')
  have hP : ContDiffOn ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin c.dim) =>
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2) (Ioo lo hi ×ˢ c'.target) :=
    ChartScalar.contDiffOn_joint_pullbackMetricCoefficients hSol.smoothMetric isOpen_Ioo
      (fun t ht => ht) c'.open_target hcs
  have hKbP : Kb ⊆ Ioo lo hi ×ˢ c'.target := by
    intro q hq
    have h1 : |q.1 - w.1| ≤ 3 * ε / 2 := by
      have h2 := Metric.mem_closedBall.1 hq
      rw [Prod.dist_eq] at h2
      rw [← Real.dist_eq]
      exact (le_max_left _ _).trans h2
    obtain ⟨h3, h4⟩ := abs_le.1 h1
    exact ⟨⟨by linarith, by linarith⟩, (hKbs hq).2.1⟩
  -- a bound of the limit chart metrics on `K_b`
  obtain ⟨Cb, hCb⟩ := hKbc.exists_bound_of_continuousOn (hP.continuousOn.mono hKbP)
  -- `C⁰` convergence of the pulled back row metrics on `K_b × B̄ × B̄`
  set S4 : Set (ℝ × EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim)) :=
    (fun p : (ℝ × EuclideanSpace ℝ (Fin c.dim)) ×
        (EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) =>
      (p.1.1, p.1.2, p.2.1, p.2.2)) ''
      (Kb ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1)) with hS4
  have hS4c : IsCompact S4 :=
    (hKbc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))).image
      (by fun_prop)
  have hS4s : S4 ⊆ lrstChartRegion c c' Star := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(hKbs hp.1).1, (hKbs hp.1).2.1, (hKbs hp.1).2.2⟩
  obtain ⟨k₀, hk₀⟩ := D.joint_metric c c' hc' S4 hS4c hS4s 0 1 one_pos
  refine ⟨max Cb 0 + 1, by positivity, k₀, ?_⟩
  intro k hk q hq hq1 v
  refine RicciFlow.Analysis.Manifold.bilin_apply_self_le_of_unit _ (fun u hu => ?_) v
  have hu1 : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin c.dim)) 1 :=
    mem_closedBall_zero_iff.2 hu
  have hm : ((q.1, q.2, u, u) : ℝ × EuclideanSpace ℝ (Fin c.dim) ×
      EuclideanSpace ℝ (Fin c.dim) × EuclideanSpace ℝ (Fin c.dim)) ∈ S4 :=
    ⟨((q.1, q.2), (u, u)), ⟨hq, hu1, hu1⟩, rfl⟩
  have hb := hk₀ k hk 0 le_rfl _ hm
  simp only [CheegerGromovCompactness.mapDerivNorm, norm_iteratedFDeriv_zero,
    Real.norm_eq_abs] at hb
  have he1 : lrstRowMetricCoord (Z (φ (κ k))).S.base.metric (Z (φ (κ k))).T (D.map k) c c'
      (q.1, q.2, u, u) = pullbackMetricCoefficients
        ((Z (φ (κ k))).S.base.metric ((Z (φ (κ k))).T + q.1))
        (lrstSliceRead (D.map k) c c' q.1 hq1) q.2 u u := by
    simp only [lrstRowMetricCoord, hq1, ↓reduceDIte]
    rfl
  have he2 : lrstChartMetricCoord c c' (q.1, q.2, u, u) =
      pullbackMetricCoefficients (c.metric q.1) c'.symm q.2 u u := rfl
  rw [he1, he2] at hb
  have h1 := (pullbackMetricCoefficients (c.metric q.1) c'.symm q.2).le_opNorm₂ u u
  have h2 := hCb q hq
  have h3 : ‖u‖ * ‖u‖ ≤ 1 := by nlinarith [norm_nonneg u]
  have h4 := mul_le_mul_of_nonneg_left h3
    (norm_nonneg (pullbackMetricCoefficients (c.metric q.1) c'.symm q.2))
  have h5 := le_abs_self (pullbackMetricCoefficients (c.metric q.1) c'.symm q.2 u u)
  rw [← Real.norm_eq_abs] at h5
  linarith [(abs_le.1 hb).2, le_max_left Cb 0]

section ImageVolume

private local instance instMeasurableSpaceModelJ417 : MeasurableSpace E := borel E
private local instance instBorelSpaceModelJ417 : BorelSpace E := ⟨rfl⟩

/-- **(V-2) proved: the image of a coordinate ball under a coercive injective map has a volume
floor** (`CoordBallImageVolumeFloorStatement`; see its docstring). -/
theorem coordBallImageVolumeFloor : CoordBallImageVolumeFloorStatement.{u} E := by
  intro d hd lam r hlam hr
  subst hd
  set n := Module.finrank ℝ E with hn
  set b := DifferentialGeometry.Tensor.Coordinates.chartModelBasis E with hb
  set G := LinearMap.BilinForm.toMatrix b (innerₗ E) with hG
  have hGpos : 0 < G.det := by
    have hGg : G = Matrix.gram ℝ b := by
      ext i j
      rw [hG, LinearMap.BilinForm.toMatrix_apply]
      rfl
    rw [hGg]
    exact (Matrix.posDef_gram_of_linearIndependent b.linearIndependent).det_pos
  set μr := (Integral.Measure.modelHaar (E := E)) (Metric.ball 0 r) with hμr
  have hμr0 : 0 < μr.toReal := ENNReal.toReal_pos
    (Metric.isOpen_ball.measure_pos _ ⟨0, Metric.mem_ball_self hr⟩).ne' measure_ball_lt_top.ne
  set α := lam ^ ((n : ℝ) / 2) * Real.sqrt G.det with hα
  have hα0 : 0 < α := mul_pos (Real.rpow_pos_of_pos hlam _) (Real.sqrt_pos.2 hGpos)
  refine ⟨α * μr.toReal, mul_pos hα0 hμr0, ?_⟩
  intro M _ _ _ _ _ g Φ U z hU hΦ hzU hinj hlow
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := (stdOrthonormalBasis ℝ E).repr
  set F : E → M := Φ ∘ e with hF
  set K : Set E := e ⁻¹' Metric.ball z r with hK
  have hKball : K = Metric.ball (e.symm z) r := by
    ext x
    simp only [hK, mem_preimage, Metric.mem_ball]
    rw [← e.dist_map x (e.symm z), e.apply_symm_apply]
  have hU' : IsOpen (e ⁻¹' U) := hU.preimage e.continuous
  have hKU : K ⊆ e ⁻¹' U := fun x hx => hzU hx
  have hKm : MeasurableSet K := (Metric.isOpen_ball.preimage e.continuous).measurableSet
  have he_s : ContMDiff 𝓘(ℝ, E) (𝓡 n) 1 e := contMDiff_iff_contDiff.2 e.contDiff
  have hΦ1 : ContMDiffOn (𝓡 n) 𝓘(ℝ, E) 1 Φ U := hΦ.of_le (by norm_num)
  have hFs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 F (e ⁻¹' U) :=
    hΦ1.comp he_s.contMDiffOn (fun x hx => hx)
  have hFi : InjOn F K := hinj.comp e.injective.injOn (fun x hx => hx)
  have himg : F '' K = Φ '' Metric.ball z r := by
    rw [hF, image_comp, hK, Set.image_preimage_eq _ e.surjective]
  have harea := Integral.Measure.lintegral_paramDensity_mul_le_lintegral_image g hU' hKm hKU hFs
    hFi (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, setLIntegral_one] at harea
  rw [himg] at harea
  have hpt : ∀ x ∈ K, ENNReal.ofReal α ≤
      ENNReal.ofReal (Integral.Measure.paramDensity g F x) := by
    intro x hx
    refine ENNReal.ofReal_le_ofReal ?_
    have hxU : e x ∈ U := hzU hx
    have hΦd : MDifferentiableAt (𝓡 n) 𝓘(ℝ, E) Φ (e x) :=
      ((hΦ1 (e x) hxU).contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt one_ne_zero
    have hed : MDifferentiableAt 𝓘(ℝ, E) (𝓡 n) e x :=
      mdifferentiableAt_iff_differentiableAt.2 e.differentiableAt
    have hd : ∀ v, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) F x v = mfderiv (𝓡 n) 𝓘(ℝ, E) Φ (e x) (e v) := by
      intro v
      rw [hF, mfderiv_comp (x := x) hΦd hed, mfderiv_eq_fderiv, e.fderiv]
      rfl
    refine Integral.Measure.rpow_mul_sqrt_det_le_paramDensity g F x (B := innerₗ E)
      (fun v w => real_inner_comm w v) (fun v => real_inner_self_nonneg) hlam.le (fun v => ?_)
    rw [hd v, innerₗ_apply_apply, real_inner_self_eq_norm_sq, ← e.norm_map v]
    exact hlow (e x) hx (e v)
  calc ENNReal.ofReal (α * μr.toReal) = ENNReal.ofReal α * μr := by
        rw [ENNReal.ofReal_mul hα0.le, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
    _ = ∫⁻ _ in K, ENNReal.ofReal α ∂(Integral.Measure.modelHaar (E := E)) := by
        rw [setLIntegral_const, hKball, Measure.addHaar_ball_center]
    _ ≤ ∫⁻ x in K, ENNReal.ofReal (Integral.Measure.paramDensity g F x)
          ∂(Integral.Measure.modelHaar (E := E)) := setLIntegral_mono' hKm hpt
    _ ≤ _ := harea

end ImageVolume

/-- **The backward slice ball volume floor over (V-1), (V-2)** (`LimitRowBackwardBallVolumeFloor
Statement`; see the module docstring). -/
theorem limitRowBackwardBallVolumeFloor_of_children
    (hup : LimitRowChartUpperStatement.{u} E)
    (hvol : CoordBallImageVolumeFloorStatement.{u} E) :
    LimitRowBackwardBallVolumeFloorStatement.{u} E := by
  intro _ Y Z _ φ R C _ M w _ hI hIn hcompat Dg c q₀ t₀ ht₀ _ V' hV' ε hε Q _ hQs hVQ κ hκ s p
    hs hcap
  classical
  set P₀ := c.toSpaceTime (q₀, ⟨t₀, interior_subset ht₀⟩) with hP₀
  have hP : P₀ ∈ limitRowStar Z φ R C M w hI hIn hcompat :=
    hQs (hVQ q₀ (mem_of_mem_nhds hV') t₀ (interior_subset ht₀)
      (by rw [sub_self, abs_zero]; exact hε.le))
  obtain ⟨k0, hk0⟩ := (Dg.exhausts {P₀} isCompact_singleton
    (singleton_subset_iff.mpr hP)).exists
  have hk0' : P₀ ∈ Dg.domain k0 := hk0 rfl
  have hn : c.dim = Module.finrank ℝ E := Dg.dim_eq c _ hP
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) q₀ with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ q₀
  have hsrc : q₀ ∈ c'.source := mem_chart_source _ q₀
  set z₀ : EuclideanSpace ℝ (Fin c.dim) := c' q₀ with hz₀
  set w₀ : ℝ × EuclideanSpace ℝ (Fin c.dim) := (t₀, z₀) with hw₀
  set O : Set (ℝ × EuclideanSpace ℝ (Fin c.dim)) := lrstChartRegion₀ c c' (Dg.domain k0) with hO
  have hOo : IsOpen O := isOpen_lrstChartRegion₀ c c' (Dg.domain_open k0)
  have hw₀O : w₀ ∈ O := by
    refine ⟨ht₀, c'.map_source hsrc, fun h => ?_⟩
    rw [c'.left_inv hsrc]
    exact hk0'
  obtain ⟨r₁, hr₁, hr₁O⟩ := Metric.isOpen_iff.mp hOo w₀ hw₀O
  set ε₀ : ℝ := r₁ / 2 with hε₀def
  have hε₀ : 0 < ε₀ := half_pos hr₁
  have hball : Metric.ball w₀ (2 * ε₀) ⊆
      lrstChartRegion₀ c c' (limitRowStar Z φ R C M w hI hIn hcompat) := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := hr₁O (Metric.ball_subset_ball (show 2 * ε₀ ≤ r₁ by linarith) hq)
    exact ⟨h1, h2, fun h => Dg.domain_subset k0 (h3 h)⟩
  obtain ⟨lam, hlam, k₁, hlower⟩ := Dg.chartLower c hc' w₀ hε₀ hball
  obtain ⟨Lam, hLam, k₂, hupper⟩ := hup Dg c hc' w₀ hε₀ hball
  have hsL : 0 < Real.sqrt Lam := Real.sqrt_pos.mpr hLam
  have hVn : c'.source ∩ c' ⁻¹' Metric.ball z₀ (ε₀ / 8) ∈ 𝓝 q₀ :=
    inter_mem (c'.open_source.mem_nhds hsrc)
      ((c'.continuousAt hsrc).preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity)))
  refine ⟨ε₀ / 8, by positivity, fun ρ hρ => ?_⟩
  set r : ℝ := min (ε₀ / 4) (ρ / (2 * Real.sqrt Lam)) with hrdef
  have hr : 0 < r := lt_min (by positivity) (div_pos hρ.1 (by positivity))
  have hr4 : r ≤ ε₀ / 4 := min_le_left _ _
  have hrL : Real.sqrt Lam * r ≤ ρ / 2 := by
    calc Real.sqrt Lam * r ≤ Real.sqrt Lam * (ρ / (2 * Real.sqrt Lam)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hsL.le
      _ = ρ / 2 := by field_simp
  obtain ⟨v, hv, hV⟩ := hvol c.dim hn lam r hlam hr
  refine ⟨v, hv, ?_⟩
  filter_upwards [hcap _ hVn,
    hκ.tendsto_atTop.eventually (Dg.chartField c hc' w₀ hε₀ hball (δ := 1 / 2) (by norm_num)),
    eventually_ge_atTop (max k0 (max k₁ k₂)),
    hs.eventually (Metric.closedBall_mem_nhds t₀ (show 0 < ε₀ / 8 by positivity))]
    with m hpm hkF hm hsm
  obtain ⟨q', ⟨hq'src, hq'b⟩, hsc, hpq⟩ := hpm
  obtain ⟨Xf, Kf, hXL, hX⟩ := hkF
  have hj : max k0 (max k₁ k₂) ≤ κ m := hm.trans (hκ.id_le m)
  have hj0 : k0 ≤ κ m := (le_max_left _ _).trans hj
  have hj1 : k₁ ≤ κ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  have hj2 : k₂ ≤ κ m := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
  have hsm' : |s m - t₀| ≤ ε₀ / 8 := by
    rw [← Real.dist_eq]
    exact Metric.mem_closedBall.1 hsm
  have hq'b' : dist (c' q') z₀ < ε₀ / 8 := hq'b
  intro σ hσ
  have hσs : |σ - s m| ≤ ε₀ / 4 := by
    rw [abs_le]
    constructor <;> linarith [hσ.1, hσ.2, hρ.2]
  have hσt : |σ - t₀| ≤ ε₀ / 4 := by
    have h := abs_le.1 hsm'
    rw [abs_le]
    constructor <;> linarith [hσ.1, hσ.2, hρ.2]
  -- the worldline of `p m` from the time `s m` to the time `σ`
  have hstart : ((s m, c' q') : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈
      Metric.ball w₀ (ε₀ / 2) := by
    rw [Metric.mem_ball, Prod.dist_eq, hw₀, Real.dist_eq]
    refine max_lt (by linarith) ?_
    change dist (c' q') z₀ < ε₀ / 2
    linarith
  obtain ⟨z', -, hz'd, hΨz'⟩ := iws_worldline_of_small_field (q := (s m, c' q'))
    (σ := σ - s m) hε₀ (by norm_num) le_rfl hXL hX hstart hσs
  have e : ((s m, c' q') : ℝ × EuclideanSpace ℝ (Fin c.dim)).1 + (σ - s m) = σ := by
    change s m + (σ - s m) = σ
    ring
  rw [e] at hΨz'
  have hz'd' : dist z' (c' q') ≤ ε₀ / 6 := by
    have h : dist z' (c' q') ≤ 1 / 2 * (ε₀ / 3) := hz'd
    linarith
  -- chart points at the time `σ` near `z₀`
  have hinO : ∀ y ∈ Metric.ball z₀ ε₀, ((σ, y) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ O := by
    intro y hy
    apply hr₁O
    rw [Metric.mem_ball, Prod.dist_eq, hw₀, Real.dist_eq]
    refine max_lt (by linarith) ?_
    have := Metric.mem_ball.1 hy
    change dist y z₀ < r₁
    linarith
  have hσc : σ ∈ c.times := interior_subset (hinO z₀ (Metric.mem_ball_self hε₀)).1
  have hcen : lrstSliceRead (Dg.map (κ m)) c c' σ hσc z' = p m := by
    have h1 := hΨz'
    rw [iws_read _ _ c c' hσc, iws_read _ _ c c' hsc, c'.left_inv hq'src] at h1
    exact h1.trans hpq.symm
  have hsmooth : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (lrstSliceRead (Dg.map (κ m)) c c' σ hσc) (Metric.ball z₀ ε₀) :=
    (Dg.slice_smooth c (κ m) σ hσc).comp
      (contMDiffOn_chart_symm.mono fun y hy => (hinO y hy).2.1)
      fun y hy => Dg.domain_mono hj0 ((hinO y hy).2.2 hσc)
  have hsub : Metric.ball z' r ⊆ Metric.ball z₀ ε₀ := by
    intro y hy
    rw [Metric.mem_ball]
    have := Metric.mem_ball.1 hy
    linarith [dist_triangle y z' z₀, dist_triangle z' (c' q') z₀]
  have hinj : InjOn (lrstSliceRead (Dg.map (κ m)) c c' σ hσc) (Metric.ball z' r) := by
    intro y₁ hy₁ y₂ hy₂ h
    have h1 := hinO y₁ (hsub hy₁)
    have h2 := hinO y₂ (hsub hy₂)
    have h3 := c.injective_toSpaceTime (Dg.injOn (κ m)
      (c.toSpaceTime (c'.symm y₁, ⟨σ, hσc⟩)) (Dg.domain_mono hj0 (h1.2.2 hσc))
      (c.toSpaceTime (c'.symm y₂, ⟨σ, hσc⟩)) (Dg.domain_mono hj0 (h2.2.2 hσc)) rfl h)
    have h4 : c'.symm y₁ = c'.symm y₂ := congrArg Prod.fst h3
    calc y₁ = c' (c'.symm y₁) := (c'.right_inv h1.2.1).symm
      _ = c' (c'.symm y₂) := by rw [h4]
      _ = y₂ := c'.right_inv h2.2.1
  have hclosed : ∀ y ∈ Metric.ball z₀ ε₀,
      ((σ, y) : ℝ × EuclideanSpace ℝ (Fin c.dim)) ∈ Metric.closedBall w₀ (3 * ε₀ / 2) := by
    intro y hy
    rw [Metric.mem_closedBall, Prod.dist_eq, hw₀, Real.dist_eq]
    have := Metric.mem_ball.1 hy
    refine max_le (by linarith) ?_
    change dist y z₀ ≤ 3 * ε₀ / 2
    linarith
  have hlow : ∀ y ∈ Metric.ball z' r, ∀ u,
      lam * ‖u‖ ^ 2 ≤ pullbackMetricCoefficients
        ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + σ))
        (lrstSliceRead (Dg.map (κ m)) c c' σ hσc) y u u :=
    fun y hy u => hlower (κ m) hj1 (σ, y) (hclosed y (hsub hy)) hσc u
  have hvolm := hV (Z (φ (κ m))).M ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + σ))
    (lrstSliceRead (Dg.map (κ m)) c c' σ hσc) (Metric.ball z₀ ε₀) z' Metric.isOpen_ball
    hsmooth hsub hinj hlow
  have himg : lrstSliceRead (Dg.map (κ m)) c c' σ hσc '' Metric.ball z' r ⊆
      (Z (φ (κ m))).sliceBall (p m) σ ρ := by
    rintro _ ⟨y, hy, rfl⟩
    have hseg : segment ℝ z' y ⊆ Metric.ball z₀ ε₀ :=
      ((convex_ball z' r).segment_subset (Metric.mem_ball_self hr) hy).trans hsub
    have hd := RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment
      ((Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + σ)) Metric.isOpen_ball
      (hsmooth.of_le (by norm_num)) hseg hLam.le
      (fun x hx => hupper (κ m) hj2 (σ, x) (hclosed x (hseg hx)) hσc (y - z'))
    change riemannianEDistOf _ (p m) _ < ENNReal.ofReal ρ
    rw [← hcen]
    refine hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ.1).2 ?_)
    have hyz : ‖y - z'‖ < r := by
      rw [← dist_eq_norm]
      exact Metric.mem_ball.1 hy
    linarith [mul_lt_mul_of_pos_left hyz hsL, hρ.1]
  exact hvolm.trans (measure_mono himg)

/-- **The conjugate kernel mass floor on small slice balls over (V-1), (V-2)** (the frozen
`WeakBckwdsDevRowSliceKernelMassFloorStatement'`). -/
theorem weakBckwdsDevRowSliceKernelMassFloor'_of_volumeChildren
    (hup : LimitRowChartUpperStatement.{u} E)
    (hvol : CoordBallImageVolumeFloorStatement.{u} E) :
    WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E :=
  weakBckwdsDevRowSliceKernelMassFloor'_of_volume
    (limitRowBackwardBallVolumeFloor_of_children hup hvol)

/-- **The backward slice ball volume floor over (V-2) alone** ((V-1) is `limitRowChartUpper`). -/
theorem limitRowBackwardBallVolumeFloor_of_imageVolume
    (hvol : CoordBallImageVolumeFloorStatement.{u} E) :
    LimitRowBackwardBallVolumeFloorStatement.{u} E :=
  limitRowBackwardBallVolumeFloor_of_children limitRowChartUpper hvol

/-- **The conjugate kernel mass floor on small slice balls over (V-2) alone.** -/
theorem weakBckwdsDevRowSliceKernelMassFloor'_of_imageVolume
    (hvol : CoordBallImageVolumeFloorStatement.{u} E) :
    WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E :=
  weakBckwdsDevRowSliceKernelMassFloor'_of_volume
    (limitRowBackwardBallVolumeFloor_of_imageVolume hvol)

/-- **hVol proved**: `LimitRowBackwardBallVolumeFloorStatement` with no children. -/
theorem limitRowBackwardBallVolumeFloor : LimitRowBackwardBallVolumeFloorStatement.{u} E :=
  limitRowBackwardBallVolumeFloor_of_imageVolume coordBallImageVolumeFloor

/-- **The conjugate kernel mass floor on small slice balls, unconditionally** (the frozen
`WeakBckwdsDevRowSliceKernelMassFloorStatement'`). -/
theorem weakBckwdsDevRowSliceKernelMassFloor' :
    WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E :=
  weakBckwdsDevRowSliceKernelMassFloor'_of_volume limitRowBackwardBallVolumeFloor

end RicciFlow.Bamler.Structure
