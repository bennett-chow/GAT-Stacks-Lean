/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjOnChildren

/-! # Coincidence rigidity with the dimension hypothesis (primed sibling)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, TeX line
~7147 (`N = ℝⁿ`, so the developing charts are injective).

**OFF-ROUTE: `PullbackCoincidenceRigidityStatement`** (child 5 of
`centredPastFlatChartsInjOn_of_children`, in `CentredPastFlatChartsInjOnChildren.lean`). It is
false as stated, because it lacks `Module.finrank ℝ E = 4`. Counterexample at `finrank ℝ E = 5`:
flat tori `ℝ⁵/(Lᵢℤ)⁵` with `Lᵢ → ∞` and `χᵢ(x) = π(cos x₁, sin x₁, x₂, x₃, x₄)`. Each `χᵢ` is an
isometric immersion of `ℝ⁴`, so the pulled-back coefficients equal `δ`. `exp` is injective on
balls of radius `Lᵢ/2 → ∞`, but `χᵢ` is not injective on any ball of radius `> 2π`. The parent
has `hdim` but did not pass it to child 5. The statement is superseded by the primed sibling
`PullbackCoincidenceRigidityStatement'` below, which is the original with
`Module.finrank ℝ E = 4 →` as its first hypothesis. The original file is left unchanged.

* `PullbackCoincidenceRigidityStatement'`: the corrected child 5.
* `centredPastFlatChartsInjOn_of_children'`: the assembly of `CentredPastFlatChartsInjOnStatement`
  from the original children 1–4 and the corrected child 5. It copies the original assembly and
  passes `hdim` to child 5.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 5′: coincidence rigidity in dimension `4`** (generic Riemannian geometry, the step
`N = ℝⁿ ⇒ the charts are injective` of TeX line ~7147). This is
`PullbackCoincidenceRigidityStatement` with `Module.finrank ℝ E = 4` added as its first
hypothesis; all other binders are unchanged. Smooth maps `χᵢ` from open sets exhausting `ℝ⁴`
into the `4`-manifolds `Mᵢ`, whose pulled-back coefficients `χᵢ^* gᵢ` converge in `C²` on
compact sets to `δ`, such that for every `ρ` eventually `exp` of `gᵢ` is injective on the
`ρ`-ball at every point `χᵢ x`, `x ∈ B(0, ρ)`, are eventually injective on every ball
`B(0, R)`.

*Deviation.* The unprimed statement omits the dimension hypothesis and is false (refute
verdict): at `finrank ℝ E = 5`, the maps `χᵢ(x) = π(cos x₁, sin x₁, x₂, x₃, x₄)` into the flat
tori `ℝ⁵/(Lᵢℤ)⁵`, `Lᵢ → ∞`, are isometric immersions whose `exp` is injective on the
`Lᵢ/2`-balls, but they are not injective on balls of radius `> 2π`. With `finrank ℝ E = 4`,
an isometric immersion is a local isometry, so chart geodesics map to geodesics.

*Why true.* The domain is identified isometrically with the model space `E`, giving `Fᵢ : E → Mᵢ`.
Suppose `Fᵢ x = Fᵢ x'` with `x ≠ x'`. A rescaled LFR09 argument joins `x, x'` by a short chart
geodesic of `Fᵢ^* gᵢ`. Its image is a geodesic loop shorter than the injectivity radius, and
G10b (`eq_of_pullback_geodesic_loop`) makes it constant. -/
def PullbackCoincidenceRigidityStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  Module.finrank ℝ E = 4 →
  ∀ [NeZero (Module.finrank ℝ E)] (X : ℕ → ClosedUnitRicciSource.{u} E) (t : ℕ → ℝ)
    (U : ℕ → Set (EuclideanSpace ℝ (Fin 4)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin 4) → (X i).data.M),
  (∀ i, IsOpen (U i)) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) →
  (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) ∞ (χ i) (U i)) →
  (∀ K : Set (EuclideanSpace ℝ (Fin 4)), IsCompact K → MapCPConvergenceOn K 2
    (fun i => DifferentialGeometry.Geometry.pullbackMetricCoefficients
      ((X i).data.S.base.metric (t i)) (χ i))
    (fun _ => (innerSL ℝ :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ))) →
  (∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ,
    InjOn (DifferentialGeometry.Geometry.Riemannian.Exponential.expMap
        ((X i).data.S.base.metric (t i)) (χ i x))
      {v | Real.sqrt (((X i).data.S.base.metric (t i)).inner (χ i x) v v) < ρ}) →
  ∀ R : ℝ, ∀ᶠ i in atTop, InjOn (χ i) (Metric.ball 0 R)

/-- **`CentredPastFlatChartsInjOnStatement` over children 1–4 and the corrected child 5′.** The
assembly of `centredPastFlatChartsInjOn_of_children`, with `hdim` passed to child 5′. Child 4
gives the coefficient convergence and the distance bound; children 1–3 give, for every `ρ`,
eventually the injectivity of `exp` on the `ρ`-ball at every chart image `χᵢ x`, `x ∈ B(0, ρ)`;
child 5′ concludes. -/
theorem centredPastFlatChartsInjOn_of_children'
    (h1 : PastSliceBallCurvatureDecayStatement.{u} E)
    (h2 : PastSliceEntropyShiftStatement.{u} E)
    (h3 : SliceExpInjectivityOfEntropyStatement.{u} E)
    (h4 : FlatWindowSliceCoefficientsStatement.{u} E)
    (h5' : PullbackCoincidenceRigidityStatement'.{u} E) :
    CentredPastFlatChartsInjOnStatement.{u} E := by
  intro hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN hrad
    hsplit hstat hfloor φ hφ U χ hdev hflat
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  have hwin : ∀ i, Icc ((z (φ i)).time - 1 / 8) ((z (φ i)).time - 1 / 16) ⊆
      (X (φ i)).domain.regular := fun i =>
    pastWindow_subset_regular (X (φ i)) (hδ (φ i)) (hδ' (φ i)) (hreg (φ i))
  obtain ⟨hcoef, hdist⟩ := h4 (fun i => X (φ i)) (fun i => (z (φ i)).time)
    (fun i => p (φ i)) U χ hwin hdev hflat
  have hdec := h1 hdim hWA A X e y w T₀ L z p B δ D hδ hδ0 hδ' hD hB hreg hks hkt hy hyh hN
    hrad hsplit hstat hfloor
  obtain ⟨C₀, hC₀⟩ := h2 hdim
  obtain ⟨ι, hι, hexp⟩ := h3 (A + C₀)
  refine h5' hdim (fun i => X (φ i)) (fun i => (z (φ i)).time - 1 / 8) U χ
    (fun i => (hdev.1 i).1) hdev.2.1 hdev.2.2 hcoef ?_
  intro ρ
  set ρ₀ : ℝ := max ρ 1
  have hρ₀1 : 1 ≤ ρ₀ := le_max_right _ _
  have hdiv : 0 ≤ ρ₀ / ι := div_nonneg (by linarith) hι.le
  set ρ' : ℝ := ρ₀ / ι + 2 * ρ₀ with hρ'
  have hρ'1 : 1 ≤ ρ' := by linarith
  have hρ'2 : 2 * ρ₀ ≤ ρ' := by linarith
  have hρ'sq : 1 ≤ ρ' ^ 2 := by nlinarith
  have hιρ' : ρ₀ ≤ ι * ρ' := by
    have h : ι * ρ' = ρ₀ + ι * (2 * ρ₀) := by
      rw [hρ', mul_add, mul_div_cancel₀ _ hι.ne']
    rw [h]
    have : 0 ≤ ι * (2 * ρ₀) := mul_nonneg hι.le (by linarith)
    linarith
  set c : ℝ := (200 * ρ' ^ 2 + 1)⁻¹ with hc
  have hcpos : 0 < c := by positivity
  have hδsmall : ∀ᶠ i in atTop, δ (φ i) ∈ Iic c :=
    (hδ0.comp hφ.tendsto_atTop) (Iic_mem_nhds hcpos)
  have hcurv := hφ.tendsto_atTop.eventually (hdec (2 * ρ') 0 (ρ'⁻¹ ^ 2) (by positivity))
  filter_upwards [hδsmall, hcurv, hdist ρ₀ (by linarith)] with i hi hci hdi x hx
  have hinvδ : 200 * ρ' ^ 2 + 1 ≤ (δ (φ i))⁻¹ := by
    have h := inv_anti₀ (hδ (φ i)) hi
    rwa [hc, inv_inv] at h
  have hss : splittingStart (z (φ i)).time (δ (φ i)) 1 = (z (φ i)).time - (δ (φ i))⁻¹ := by
    simp only [splittingStart, one_pow, mul_one]
  have hent := hC₀ (X (φ i)) (p (φ i)) (splittingStart (z (φ i)).time (δ (φ i)) 1)
    (z (φ i)).time A (hks (φ i)) (by linarith) (hreg (φ i)) (hkt (φ i)) (hN (φ i))
    (hrad (φ i))
  have hxρ₀ : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ₀ :=
    Metric.ball_subset_ball (le_max_left _ _) hx
  have hmem : χ i x ∈ riemannianBallOf
      ((X (φ i)).data.S.base.metric ((z (φ i)).time - 1 / 8)) (p (φ i)) ρ' :=
    lt_of_lt_of_le (hdi x hxρ₀) (ENNReal.ofReal_le_ofReal hρ'2)
  have hInj := hexp (X (φ i)) (p (φ i)) (splittingStart (z (φ i)).time (δ (φ i)) 1)
    ((splittingStart (z (φ i)).time (δ (φ i)) 1 + ((z (φ i)).time - 1 / 8)) / 2)
    ((z (φ i)).time - 1 / 8) ρ' (hks (φ i))
    ((Icc_subset_Icc le_rfl (by linarith)).trans (hreg (φ i))) (by linarith [hkt (φ i)])
    hρ'1 (by linarith) (by linarith) hent (fun q hq => hci q hq _ (mem_singleton _))
    (χ i x) hmem
  refine hInj.mono fun v hv => ?_
  have hv' : Real.sqrt (((X (φ i)).data.S.base.metric ((z (φ i)).time - 1 / 8)).inner
      (χ i x) v v) < ρ := hv
  exact hv'.trans_le ((le_max_left ρ 1).trans hιρ')

end RicciFlow.Bamler.Structure
