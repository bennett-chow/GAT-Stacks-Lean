/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.ParabolicInteriorChartBound
import RicciFlow.Bamler.Structure.LimitFromStrongSplittingSecondChart

/-! # Parabolic interior estimates in chart coordinates: reduction to Euclidean children

We prove `ParabolicInteriorChartBoundStatement E` and
`ParabolicInteriorChartBoundConjugateStatement E` (the setting-free core used for Bamler III,
arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proofs of `Thm_limit_from_strong_splitting`,
line 5331, and `Thm_limit_from_almost_cone`, lines 5742–5830) over named children:

* `EuclideanParabolicInteriorStatement d` (generic, Euclidean): a family of solutions of
  `∂_σ w = ε Δ_{G} w + c w` on `(-η, η) × U ⊆ ℝ × ℝ^d`, with `Δ_G` the Laplace–Beltrami
  operator of a symmetric coordinate metric `G` in non-divergence form
  `G^{ab} (∂_a ∂_b w - Γ^k_ab ∂_k w)` (`jetLaplacian`), the metric family and the potential
  `c` eventually uniformly smooth and `G` eventually uniformly elliptic on compacta, and a
  uniform `L^p` bound (`p ≥ 1`) on compact time-space slabs, is eventually uniformly smooth.
  This is classical: local `L^p ⇒ L^∞` (Moser iteration) and interior Schauder estimates (or
  differentiating the equation), the constants depending only on the coefficient bounds.
* `SliceChartLaplacianFormulaStatement E` (from
  `RicciFlow.Bamler.Structure.LimitFromStrongSplittingSecondChart`, proved elsewhere): the
  Laplacian read through a smooth map `Ψ : ℝ^d → M` with invertible pulled back metric.
* `ChartVolumeLowerStatement E`: the area formula with the bound `√det G ≥ λ^{d/2}`, i.e.
  `λ^{d/2} ∫_K f ∘ Φ ≤ ∫_{Φ K} f dvol_g` when `Φ` is smooth and injective on the compact `K`
  and `Φ^* g ≥ λ` on `K`.
* `ChartScalarUniformlySmoothStatement E` (conjugate case only): the scalar curvature read
  through the charts is eventually uniformly smooth (it is a universal polynomial in `G^{-1}`
  and the first two coordinate derivatives of `G`).

The glue: `u ∘ Φᵢ` is smooth on the window; on each compact subset the pulled back metric is
positive definite, so the Laplacian formula turns the heat equation into the Euclidean
equation with `ε = 1, c = 0` (resp. `ε = -1, c = R`); the volume child turns the `L²`
(resp. `L¹`) hypothesis into a Lebesgue bound on each slab `[-a, a] × K`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Analysis.Heat.ParabolicInterior

/-! ## The children -/

/-- **Child (Euclidean parabolic interior estimate, variable coefficients).** Let
`B i σ z` be symmetric bilinear forms on `ℝ^d` (a coordinate metric `G`), eventually
uniformly smooth on `(-η, η) × U × ℝ^d × ℝ^d` and eventually uniformly elliptic on compacta,
`c i` eventually uniformly smooth on `(-η, η) × U`, `ε ≠ 0`, `1 ≤ p`. If `w i` is eventually
smooth on `(-η, η) × U`, solves `∂_σ w = ε G^{ab} (∂_a∂_b w - Γ^k_ab ∂_k w) + c w` on each
compact subset (eventually), and has uniform `L^p` bounds on the slabs `[-a, a] × K`, then
`w i` is eventually uniformly smooth on `(-η, η) × U`. -/
def EuclideanParabolicInteriorStatement (d : ℕ) : Prop :=
  ∀ (B : ℕ → ℝ → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (c w : ℕ → ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (η ε p : ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen U → 0 < η → ε ≠ 0 → 1 ≤ p →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i (q : ℝ × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) => B i q.1 q.2.1 q.2.2.1 q.2.2.2) →
    (∀ᶠ i in atTop, ∀ σ z v v', B i σ z v v' = B i σ z v' v) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
      ∀ q ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ B i q.1 q.2 v v) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ U) c →
    (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (w i) (Ioo (-η) η ×ˢ U)) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∀ᶠ i in atTop, ∀ q ∈ Q,
      HasDerivAt (fun τ => w i (τ, q.2))
        (ε * jetLaplacian (coordJet (B i q.1) (fun z => w i (q.1, z)) q.2) + c i q * w i q)
        q.1) →
    (∀ K ⊆ U, IsCompact K → ∀ a : ℝ, 0 < a → a < η → ∃ C : ℝ, ∀ᶠ i in atTop,
      ∀ σ ∈ Icc (-a) a, ∫⁻ z in K, ENNReal.ofReal (|w i (σ, z)| ^ p) ≤ ENNReal.ofReal C) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ U) w

variable (E : Type uE) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child (chart volume lower bound).** Area formula through a map `Φ : ℝ^d → M`
(`d = dim M`) smooth on an open `U ⊇ K` and injective on the compact `K`, with pulled back
metric `≥ λ` on `K`: the Jacobian `√det G` is at least `λ^{d/2}`, so
`λ^{d/2} ∫_K f ∘ Φ ≤ ∫_{Φ K} f dvol_g` for measurable `f ≥ 0`. -/
def ChartVolumeLowerStatement : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (d : ℕ) (Φ : EuclideanSpace ℝ (Fin d) → M)
    (U K : Set (EuclideanSpace ℝ (Fin d))) (lam : ℝ) (f : M → ℝ≥0∞),
    d = Module.finrank ℝ E → IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U → K ⊆ U →
    IsCompact K → InjOn Φ K → 0 < lam →
    (∀ z ∈ K, ∀ v, lam * ‖v‖ ^ 2 ≤
      h.inner (Φ z) (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z v) (mfderiv (𝓡 d) 𝓘(ℝ, E) Φ z v)) →
    Measurable f →
    ENNReal.ofReal (Real.sqrt lam ^ d) * ∫⁻ z in K, f (Φ z) ≤
      ∫⁻ x in Φ '' K, f x ∂riemannianVolumeMeasure 𝓘(ℝ, E) M h

/-- **Child (scalar curvature through the charts).** Under the chart hypotheses of
`ParabolicInteriorChartBoundStatement`, the scalar curvature `R_{gᵢ(sᵢ + σ)}(Φᵢ z)` is
eventually uniformly smooth on `(-η, η) × U`: `Φᵢ` is a local diffeomorphism there, and `R`
is a universal polynomial in `G^{-1}` and the first two coordinate derivatives of `G`. -/
def ChartScalarUniformlySmoothStatement : Prop :=
  ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
    [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)]
    (g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)) (s : ℕ → ℝ) (η : ℝ) (d : ℕ)
    (Φ : ∀ i, EuclideanSpace ℝ (Fin d) → M i) (U : Set (EuclideanSpace ℝ (Fin d))),
    d = Module.finrank ℝ E → IsOpen U → 0 < η →
    (∀ᶠ i in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (Φ i) U) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ (U ×ˢ univ))
      (fun i => chartMetricFamily (g i) (s i) (Φ i)) →
    (∀ Q, IsCompact Q → Q ⊆ Ioo (-η) η ×ˢ U → ∃ lam : ℝ, 0 < lam ∧ ∀ᶠ i in atTop,
      ∀ p ∈ Q, ∀ v, lam * ‖v‖ ^ 2 ≤ chartMetricFamily (g i) (s i) (Φ i) (p.1, p.2, v, v)) →
    EventuallyUniformlySmoothOn (Ioo (-η) η ×ˢ U)
      (fun i p => metricScalarAt (g i (s i + p.1)) (Φ i p.2))

/-! ## Glue lemmas -/

/-- The zero family is eventually uniformly smooth. -/
theorem eventuallyUniformlySmoothOn_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (W : Set V) :
    EventuallyUniformlySmoothOn W (fun _ _ => (0 : ℝ)) :=
  ⟨Eventually.of_forall fun _ => contDiffOn_const, fun _ _ _ _ =>
    ⟨0, Eventually.of_forall fun _ _ _ => by simp⟩⟩

section Glue

variable {E}
variable {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A time slice of a jointly smooth function is smooth. -/
theorem contMDiff_slice {f : ℝ → M → ℝ} {T : Set ℝ}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f) (T ×ˢ univ))
    {t : ℝ} (ht : t ∈ T) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (f t) :=
  hf.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ => ⟨ht, mem_univ _⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The chart expression `(σ, z) ↦ f (s + σ) (Φ z)` is smooth on `(-η, η) × U`. -/
theorem contDiffOn_chartExpression {d : ℕ} {f : ℝ → M → ℝ} {s η : ℝ}
    {Φ : EuclideanSpace ℝ (Fin d) → M} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry f)
      (Ioo (s - η) (s + η) ×ˢ univ))
    (hΦ : ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ Φ U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin d) => f (s + p.1) (Φ p.2))
      (Ioo (-η) η ×ˢ U) := by
  have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) => (s + p.1, Φ p.2)) (Ioo (-η) η ×ˢ U) :=
    (contMDiffOn_const.add contMDiffOn_fst).prodMk
      (hΦ.comp contMDiffOn_snd fun _ hp => hp.2)
  have h := hf.comp hmap fun p hp =>
    ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  exact h.contDiffOn

end Glue

/-- A slab `[-a, a] × K` of a compact `K ⊆ U` lies in the window, `a < η`. -/
theorem Icc_prod_subset_window {d : ℕ} {U K : Set (EuclideanSpace ℝ (Fin d))} {a η : ℝ}
    (hKU : K ⊆ U) (haη : a < η) : Icc (-a) a ×ˢ K ⊆ Ioo (-η) η ×ˢ U :=
  fun _ hp => ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hKU hp.2⟩

/-- From `κ X ≤ B` with `κ > 0`, `X ≤ B / κ`. -/
theorem le_ofReal_div_of_mul_le {X : ℝ≥0∞} {κ B : ℝ} (hκ : 0 < κ)
    (h : ENNReal.ofReal κ * X ≤ ENNReal.ofReal B) : X ≤ ENNReal.ofReal (B / κ) := by
  rw [ENNReal.ofReal_div_of_pos hκ, ENNReal.le_div_iff_mul_le
    (Or.inl (ENNReal.ofReal_pos.mpr hκ).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h

/-! ## The two statements -/

/-- **Parabolic interior estimates in charts, heat equation**, over the Euclidean interior
estimate, the chart Laplacian formula and the chart volume lower bound. -/
theorem parabolicInteriorChartBound_of_children
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (hLap : SliceChartLaplacianFormulaStatement.{u} E)
    (hVol : ChartVolumeLowerStatement.{u} E) :
    ParabolicInteriorChartBoundStatement.{u} E := by
  intro M _ _ _ _ _ _ _ g s η u d Φ U hd hU hη hΦ hinj hG hell hu hL2
  refine hEuc d (fun i σ => pullbackMetricCoefficients (g i (s i + σ)) (Φ i))
    (fun _ _ => 0) (fun i p => u i (s i + p.1) (Φ i p.2)) η 1 2 U hU hη one_ne_zero
    one_le_two hG ?_ hell (eventuallyUniformlySmoothOn_zero _) ?_ ?_ ?_
  · exact Eventually.of_forall fun i σ z v v' => (g i (s i + σ)).symm (Φ i z)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z v) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z v')
  · filter_upwards [hu, hΦ] with i hui hΦi
    exact contDiffOn_chartExpression hui.1 hΦi
  · intro Q hQ hQs
    obtain ⟨lam, hlam, hev⟩ := hell Q hQ hQs
    filter_upwards [hu, hΦ, hev] with i hui hΦi hevi q hq
    have hqs := hQs hq
    have ht : s i + q.1 ∈ Ioo (s i - η) (s i + η) :=
      ⟨by linarith [hqs.1.1], by linarith [hqs.1.2]⟩
    have hder := (hui.2 (s i + q.1) ht (Φ i q.2)).comp_const_add (s i) q.1
    have hdet : (coordJet (pullbackMetricCoefficients (g i (s i + q.1)) (Φ i))
        (fun z => u i (s i + q.1) (Φ i z)) q.2).1.det ≠ 0 :=
      coordJet_det_ne_zero fun v hv => lt_of_lt_of_le
        (mul_pos hlam (pow_pos (norm_pos_iff.mpr hv) 2)) (hevi q hq v)
    have hformula := hLap (M i) (g i (s i + q.1)) d (Φ i) (u i (s i + q.1)) q.2 hd
      (hΦi.contMDiffAt (hU.mem_nhds hqs.2)) (contMDiff_slice hui.1 ht) hdet
    convert hder using 1
    change _ = laplacian (LeviCivita (g i (s i + q.1))) (g i (s i + q.1))
      (u i (s i + q.1)) (Φ i q.2)
    rw [hformula]
    ring
  · intro K hKU hK a ha haη
    obtain ⟨lam, hlam, hev⟩ := hell _ (isCompact_Icc.prod hK) (Icc_prod_subset_window hKU haη)
    obtain ⟨C, hC⟩ := hL2 K hKU hK
    have hκ : 0 < Real.sqrt lam ^ d := pow_pos (Real.sqrt_pos.mpr hlam) d
    refine ⟨C / Real.sqrt lam ^ d, ?_⟩
    filter_upwards [hu, hΦ, hev, hC, hinj K hKU hK] with i hui hΦi hevi hCi hinji σ hσ
    have hση : σ ∈ Ioo (-η) η := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have ht : s i + σ ∈ Ioo (s i - η) (s i + η) :=
      ⟨by linarith [hση.1], by linarith [hση.2]⟩
    have hcont := (contMDiff_slice hui.1 ht).continuous
    have hvol := hVol (M i) (g i (s i + σ)) d (Φ i) U K lam
      (fun x => ENNReal.ofReal (u i (s i + σ) x ^ 2)) hd hU hΦi hKU hK hinji hlam
      (fun z hz v => hevi (σ, z) ⟨hσ, hz⟩ v) (hcont.pow 2).measurable.ennreal_ofReal
    refine le_ofReal_div_of_mul_le hκ ?_
    have hrw : (fun z => ENNReal.ofReal (|u i (s i + σ) (Φ i z)| ^ (2 : ℝ))) =
        fun z => ENNReal.ofReal (u i (s i + σ) (Φ i z) ^ 2) := by
      funext z
      rw [Real.rpow_two, sq_abs]
    simp only [hrw]
    exact hvol.trans (hCi σ hση)

/-- **Parabolic interior estimates in charts, conjugate heat equation**, over the
Euclidean interior estimate, the chart Laplacian formula, the chart volume lower bound and
the chart scalar curvature bounds. -/
theorem parabolicInteriorChartBoundConjugate_of_children
    (hEuc : ∀ d : ℕ, EuclideanParabolicInteriorStatement d)
    (hLap : SliceChartLaplacianFormulaStatement.{u} E)
    (hVol : ChartVolumeLowerStatement.{u} E)
    (hScal : ChartScalarUniformlySmoothStatement.{u} E) :
    ParabolicInteriorChartBoundConjugateStatement.{u} E := by
  intro M _ _ _ _ _ _ _ g s η v d Φ U hd hU hη hΦ hinj hG hell hv hL1
  refine hEuc d (fun i σ => pullbackMetricCoefficients (g i (s i + σ)) (Φ i))
    (fun i p => metricScalarAt (g i (s i + p.1)) (Φ i p.2))
    (fun i p => v i (s i + p.1) (Φ i p.2)) η (-1) 1 U hU hη (by norm_num) le_rfl hG ?_ hell
    (hScal M g s η d Φ U hd hU hη hΦ hG hell) ?_ ?_ ?_
  · exact Eventually.of_forall fun i σ z v v' => (g i (s i + σ)).symm (Φ i z)
      (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z v) (mfderiv (𝓡 d) 𝓘(ℝ, E) (Φ i) z v')
  · filter_upwards [hv, hΦ] with i hvi hΦi
    exact contDiffOn_chartExpression hvi.1 hΦi
  · intro Q hQ hQs
    obtain ⟨lam, hlam, hev⟩ := hell Q hQ hQs
    filter_upwards [hv, hΦ, hev] with i hvi hΦi hevi q hq
    have hqs := hQs hq
    have ht : s i + q.1 ∈ Ioo (s i - η) (s i + η) :=
      ⟨by linarith [hqs.1.1], by linarith [hqs.1.2]⟩
    have hder := (hvi.2 (s i + q.1) ht (Φ i q.2)).comp_const_add (s i) q.1
    have hdet : (coordJet (pullbackMetricCoefficients (g i (s i + q.1)) (Φ i))
        (fun z => v i (s i + q.1) (Φ i z)) q.2).1.det ≠ 0 :=
      coordJet_det_ne_zero fun w hw => lt_of_lt_of_le
        (mul_pos hlam (pow_pos (norm_pos_iff.mpr hw) 2)) (hevi q hq w)
    have hformula := hLap (M i) (g i (s i + q.1)) d (Φ i) (v i (s i + q.1)) q.2 hd
      (hΦi.contMDiffAt (hU.mem_nhds hqs.2)) (contMDiff_slice hvi.1 ht) hdet
    convert hder using 1
    change _ = -laplacian (LeviCivita (g i (s i + q.1))) (g i (s i + q.1))
      (v i (s i + q.1)) (Φ i q.2) + _
    rw [hformula]
    ring
  · intro K hKU hK a ha haη
    obtain ⟨lam, hlam, hev⟩ := hell _ (isCompact_Icc.prod hK) (Icc_prod_subset_window hKU haη)
    obtain ⟨C, hC⟩ := hL1 K hKU hK
    have hκ : 0 < Real.sqrt lam ^ d := pow_pos (Real.sqrt_pos.mpr hlam) d
    refine ⟨C / Real.sqrt lam ^ d, ?_⟩
    filter_upwards [hv, hΦ, hev, hC, hinj K hKU hK] with i hvi hΦi hevi hCi hinji σ hσ
    have hση : σ ∈ Ioo (-η) η := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have ht : s i + σ ∈ Ioo (s i - η) (s i + η) :=
      ⟨by linarith [hση.1], by linarith [hση.2]⟩
    have hcont := (contMDiff_slice hvi.1 ht).continuous
    have hvol := hVol (M i) (g i (s i + σ)) d (Φ i) U K lam
      (fun x => ENNReal.ofReal |v i (s i + σ) x|) hd hU hΦi hKU hK hinji hlam
      (fun z hz w => hevi (σ, z) ⟨hσ, hz⟩ w) hcont.abs.measurable.ennreal_ofReal
    refine le_ofReal_div_of_mul_le hκ ?_
    simp only [Real.rpow_one]
    exact hvol.trans (hCi σ hση)

end RicciFlow.Analysis.Heat.ParabolicInterior
