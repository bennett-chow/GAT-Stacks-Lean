/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569TransportLeaves
import RicciFlow.Bamler.Structure.LimitChartJetTimeContinuity
import RicciFlow.Geometry.Operator.Gradient.FamilyRegularity

/-! # Theorem 15.69, (15.71): the transport field (T-F), proved; (T-G) split (J728)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof of (15.71), l.5615–5716.

* (T-F) `thm1569PotentialGradientFieldSmooth : Thm1569PotentialGradientFieldSmoothStatement`,
  proved: on `O = interior c.times ∩ (-∞, 𝔱(x₀))` the chart metric is jointly smooth
  (`limitChartJetTimes_metric_contMDiffOn`) and so is the chart potential
  (`limitChartPotential_contMDiffOn`, Bamler II Theorem 9.12(f): `K(x₀; ·)` jointly smooth and
  positive before `𝔱(x₀)`); the gradient of a jointly smooth function for a jointly smooth metric
  family is a jointly smooth section (`contMDiffOn_gradient_family`).
* (T-G) over one generic child: `timeDepTransportExists_of_characteristic`, (T-G) over (T-G-E)
  `TimeDepTransportCharacteristicStatement` (a jointly smooth `W` with `W(·, s₀) = v`, supports in
  one compact set, constant along characteristics `γ' = -V`); the transport law follows from the
  chain rule `hasDerivAt_time_of_eventually_const_along` (proved).
* (K-W-T) `thm1569ReproducedTransportExists_of_transport` (over (T-G)) and
  `thm1569ReproducedTransportExists_of_characteristic` (over (T-G-E)): the J719 glue
  `thm1569ReproducedTransportExists_of_children` with (T-F) discharged.

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, unproved (g)-type Statement, SC, SC-a, FX,
WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport`, `Thm1569TensorStatement`, `pointedNashBasicProperties_on_interval`,
`Thm1569PoleNashConvergenceStatement`, `Thm1569PoleTopSingularNullStatement`, CSR, `hDevWA`, spine
box, `d_s|ℛ = d_g` or time-shift invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open Bamler Bamler.MetricFlowPair Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Leaf (T-F), proved: the gradient field of the potential is jointly smooth before `𝔱(x₀)`.**
On `O = interior c.times ∩ (-∞, 𝔱(x₀))` the chart metric and the chart potential are jointly
smooth (Bamler II Theorem 9.12(f)), so `(h, p) ↦ ∇_{g_h} f(c(·, h))(p)` is a smooth section. -/
theorem thm1569PotentialGradientFieldSmooth :
    Thm1569PotentialGradientFieldSmoothStatement.{u} := by
  intro I₀ P hI hIl n x₀ c s hs hsx
  let O : Set ℝ := interior c.times ∩ Iio x₀.time
  have hOJ : O ⊆ limitChartJetTimes c x₀ := fun t ht =>
    ⟨⟨⟨interior_subset ht.1,
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht.1)⟩, ht.2⟩, ht.1⟩
  refine ⟨O, isOpen_interior.inter isOpen_Iio, ⟨hs, hsx⟩,
    fun t ht => interior_subset ht.1, ?_⟩
  have hgrad := RicciFlow.Geometry.Metric.Family.contMDiffOn_gradient_family c.metric
    ((limitChartJetTimes_metric_contMDiffOn c x₀).mono (prod_mono hOJ subset_rfl))
    ((limitChartPotential_contMDiffOn P hI hIl n x₀ c).mono (prod_mono hOJ subset_rfl))
  refine hgrad.congr ?_
  rintro ⟨t, p⟩ ⟨ht, -⟩
  have hct : t ∈ c.times := interior_subset ht.1
  have hf : c.chartValue (thm1569Potential P.flow n x₀) t =
      limitChartPotential P.flow n x₀ c t := by
    rw [limitChartPotential_of_mem P.flow n x₀ c hct]
    exact funext fun q => c.chartValue_of_mem _ hct q
  simp only [hf]

/-! ## (T-G) over its characteristic child (T-G-E) -/

/-- **Child (T-G-E), generic: a jointly smooth solution constant along characteristics.** For a
time-dependent field `V` jointly smooth on `O₀ × M` (`O₀` open, `s₀ ∈ O₀`) and a smooth compactly
supported `v`, there is `W` with `W(·, s₀) = v`, jointly smooth on `O × M` for an open `O ∋ s₀`,
with supports of `W(·, h)` in one compact set for `h` near `s₀`, and such that for `h` near `s₀`
every `p` lies on a characteristic: a curve `γ` with `γ(h) = p`, `γ'(h) = -V(h, p)` and
`σ ↦ W(σ, γ(σ))` constant near `h`.

*Why true.* Method of characteristics: `γ' = -V(σ, γ)` has jointly smooth local flows
(`exists_smooth_timeDependent_localFlow_fd`, applied to `-V`); cover the compact `supp v` by
finitely many flow boxes at time `s₀`; for `|h - s₀| < δ` the characteristics from `supp v`
stay in a compact `L`, and `W(p, h) = v(γ_{p,h}(s₀))` on the flow-box image, `0` off it, is well
defined (uniqueness of integral curves), jointly smooth (the image of `[s₀ - δ', s₀ + δ'] ×
supp v` is compact, hence closed, and `W` vanishes off it), and constant along the
characteristics; through a point off the image the local characteristic stays off it, where
`W = 0`. -/
def TimeDepTransportCharacteristicStatement : Prop :=
  ∀ (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]
    [IsManifold (𝓡 d) ∞ M] [T2Space M] (V : ℝ → (x : M) → TangentSpace (𝓡 d) x)
    (O₀ : Set ℝ) (s₀ : ℝ), IsOpen O₀ → s₀ ∈ O₀ →
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) ((𝓡 d).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin d))) ∞
      (fun z : ℝ × M => (⟨z.2, V z.1 z.2⟩ : TangentBundle (𝓡 d) M)) (O₀ ×ˢ univ) →
    ∀ v : M → ℝ, ContMDiff (𝓡 d) 𝓘(ℝ, ℝ) ∞ v → HasCompactSupport v →
    ∃ W : ℝ → M → ℝ, W s₀ = v ∧
      (∃ O : Set ℝ, IsOpen O ∧ s₀ ∈ O ∧
        ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => W q.1 q.2)
          (O ×ˢ univ)) ∧
      (∃ L : Set M, IsCompact L ∧ ∀ᶠ h in 𝓝 s₀, tsupport (W h) ⊆ L) ∧
      ∀ᶠ h in 𝓝 s₀, ∀ p, ∃ γ : ℝ → M, γ h = p ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ h ((1 : ℝ →L[ℝ] ℝ).smulRight (-V h p)) ∧
        ∀ᶠ σ in 𝓝 h, W σ (γ σ) = W h p

/-- **Chain rule along a characteristic.** If `(σ, q) ↦ W(σ, q)` is differentiable at
`(h, γ(h))`, `γ'(h) = -X` and `σ ↦ W(σ, γ(σ))` is constant near `h`, then
`∂_h W(h, γ(h)) = dW_h(X)`. -/
theorem hasDerivAt_time_of_eventually_const_along {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]
    {W : ℝ → M → ℝ} {h : ℝ} {γ : ℝ → M} {X : EuclideanSpace ℝ (Fin d)}
    (hW : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × M => W q.1 q.2) (h, γ h))
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 d) γ h ((1 : ℝ →L[ℝ] ℝ).smulRight (-X)))
    (hc : ∀ᶠ σ in 𝓝 h, W σ (γ σ) = W h (γ h)) :
    HasDerivAt (fun σ => W σ (γ h)) (mvfderiv (𝓡 d) (W h) (γ h) X) h := by
  let F : ℝ × M → ℝ := fun q => W q.1 q.2
  let L : ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) F (h, γ h)
  have hF : HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ) F (h, γ h) L := hW.hasMFDerivAt
  have h1' : HasDerivAt (fun σ => W σ (γ σ)) (L ((1 : ℝ), -X)) h := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine (hasMFDerivAt_iff_hasFDerivAt.1
      (hF.comp h ((hasMFDerivAt_id h).prodMk hγ))).congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change L ((ContinuousLinearMap.id ℝ ℝ).prod ((1 : ℝ →L[ℝ] ℝ).smulRight (-X)) 1) =
      (ContinuousLinearMap.toSpanSingleton ℝ (L ((1 : ℝ), -X))) 1
    simp
  have hz : L ((1 : ℝ), -X) = 0 :=
    h1'.unique ((hasDerivAt_const h (W h (γ h))).congr_of_eventuallyEq hc)
  have h2' : HasDerivAt (fun σ => W σ (γ h)) (L ((1 : ℝ), 0)) h := by
    rw [hasDerivAt_iff_hasFDerivAt]
    refine (hasMFDerivAt_iff_hasFDerivAt.1
      (hF.comp h ((hasMFDerivAt_id h).prodMk (hasMFDerivAt_const (γ h) h)))).congr_fderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change L ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)) 1) =
      (ContinuousLinearMap.toSpanSingleton ℝ (L ((1 : ℝ), 0))) 1
    simp
  have h3 := (hF.comp (γ h) ((hasMFDerivAt_const h (γ h)).prodMk
    (hasMFDerivAt_id (γ h)))).mfderiv
  have h3' : mvfderiv (𝓡 d) (W h) (γ h) X = L (0, X) := by
    change mfderiv (𝓡 d) 𝓘(ℝ, ℝ) (F ∘ Prod.mk h) (γ h) X = L (0, X)
    rw [h3]
    rfl
  have hadd : L ((1 : ℝ), 0) = L ((1 : ℝ), -X) + L (0, X) := by
    rw [← map_add]
    congr 1
    simp
  rw [h3']
  rwa [hadd, hz, zero_add] at h2'

/-- **(T-G) over (T-G-E)**: the transport law `∂_h W = dW(V)` from constancy along
characteristics (`hasDerivAt_time_of_eventually_const_along`). -/
theorem timeDepTransportExists_of_characteristic
    (hE : TimeDepTransportCharacteristicStatement.{u}) : TimeDepTransportExistsStatement.{u} := by
  intro d M _ _ _ _ V O₀ s₀ hO₀ hs₀ hV v hv hvc
  obtain ⟨W, h0, ⟨O, hO, hsO, hWs⟩, hL, hch⟩ := hE d M V O₀ s₀ hO₀ hs₀ hV v hv hvc
  refine ⟨W, h0, ⟨O, hO, hsO, hWs⟩, hL, ?_⟩
  filter_upwards [hch, hO.mem_nhds hsO] with h hh hhO p
  obtain ⟨γ, rfl, hγ, hc⟩ := hh p
  have hdiff : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 d)) 𝓘(ℝ, ℝ)
      (fun q : ℝ × M => W q.1 q.2) (h, γ h) :=
    (hWs.contMDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hhO, mem_univ _⟩)).mdifferentiableAt
      (by simp)
  exact hasDerivAt_time_of_eventually_const_along hdiff hγ hc

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **(K-W-T) over (T-G) alone**: the J719 glue with (T-F) proved. -/
theorem thm1569ReproducedTransportExists_of_transport
    (hG : TimeDepTransportExistsStatement.{u}) :
    Thm1569ReproducedTransportExistsStatement.{u} E :=
  thm1569ReproducedTransportExists_of_children thm1569PotentialGradientFieldSmooth hG

/-- **(K-W-T) over (T-G-E) alone.** -/
theorem thm1569ReproducedTransportExists_of_characteristic
    (hE : TimeDepTransportCharacteristicStatement.{u}) :
    Thm1569ReproducedTransportExistsStatement.{u} E :=
  thm1569ReproducedTransportExists_of_transport (timeDepTransportExists_of_characteristic hE)

end RicciFlow.Bamler.Structure
