/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowChartBoxShared
import RicciFlow.Bamler.Structure.Thm1569RowTensorBandProof
import RicciFlow.Bamler.Structure.Thm1569ChartSliceBracketProof
import RicciFlow.Bamler.Structure.Thm1569ChartSlicePotentialC2Proof
import RicciFlow.Bamler.Structure.Thm1569ChartSliceDensityJacobianProof

/-! # Theorem 15.69, (T-2-box): the two tensor leaves of the shared chart box (J730)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph, "Passing these properties to the
limit" (l.5612–5613), with Perelman's formula (`eq_ddt_2_NN`, l.1864–1866) and Bamler II
(arXiv:2008.09298v2) Theorem 9.31 (a).

The two leaves of J716's `thm1569TensorChartBox_of_shared` (`LimitRowChartBoxShared.lean`):

* (T-2-box-m) `thm1569RowTensorMeasurability : Thm1569RowTensorMeasurabilityStatement E`,
  PROVED. Eventually (tolerances `→ 0`) the row contains `[T - 2|a|, T]`; there the row potential
  is smooth (`kernelPotential_contMDiff`), so the frame defect is `ofReal` of the continuous tensor
  norm (`thm1569FrameDefect_eq_ofReal_normSq`); and the slice integral at chart time `t` is the
  row inner defect at `τ = -t`, which is `-(d𝒲/dτ)` (J698's
  `thm1569Row_wEntropy_hasDerivWithinAt`), hence a.e. equal to the measurable
  `t ↦ ofReal (-(deriv 𝒲)(-t))` (`measurable_deriv`). No joint measurability is needed.
* (T-2-box-c) `Thm1569ChartSliceFrameDefectConvStatement`: closed here
  (`thm1569ChartSliceFrameDefectConv_of_c12`) over ONE generic child,
  (T-c12) `FrameDefectChartC2TendstoStatement`: the frame-defect analogue of the proved (c12)
  `PerelmanBracketChartC2TendstoStatement`. The glue is J670's (Sc-i-c) glue verbatim, with the
  proved (c3) `thm1569ChartSlicePotentialC2_of_densityLimit` (J644) and `D.slice_metric`.

Consumers: `thm1569TensorChartBox_of_c12` ((T-2-box) over (T-c12)),
`thm1569TensorLimitPassage_of_c12` ((T-2) over (T-c12) and (T-2-C)), and
`thm1569_four_coneALE_noCSR_frameC12` (Theorem 15.69 at `Δ = 4` over (T-c12), (T-2-C), `hK`, `hP`,
(ER-fwd); (T-1a) filled by the proved `thm1569RowTensorBand`).

No `hstar`, `NashRowOriginalRadius*`, `hessTensorAt`, unproved (g)-type Statement, SC, SC-a, FX,
WC1, WC2, PW-*, K′, D, D-K, K1, K1-a, `LemWeakBckwdsPseudo`, `CurvBall` lemma,
`Box216BridgeTransport` (only transitively, through the frozen (T-2-box) host),
`Thm1569TensorStatement`, `pointedNashBasicProperties_on_interval`,
`Thm1569PoleNashConvergenceStatement`, `Thm1569PoleTopSingularNullStatement`, CSR, `hDevWA`,
spine box, `d_s|ℛ = d_g` or time-shift invariance is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff ENNReal Topology
universe u uE

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

/-! ## (T-2-box-m): row measurability -/

/-- On a row containing `[T - A, T]`, the row tensor integrand at chart time `t`, `-t ∈ (0, A]`,
is measurable: it is `ofReal (2τ) · ofReal |Ric + ∇²f - g/(2τ)|²` with a smooth potential. -/
theorem thm1569RowTensorSliceIntegrand_measurable {Y : ℝ} (X : LimitRow.{u} E Y) {A t : ℝ}
    (hA : 0 < A) (hslab : Icc (X.T - A) X.T ⊆ X.D.carrier) (ht : -t ∈ Ioc 0 A) :
    Measurable (thm1569RowTensorSliceIntegrand X t) := by
  have hlt : X.T - A < X.T := sub_lt_self _ hA
  have hK := X.kernel _ _ hlt hslab
  have has : X.T - A ≤ X.T - -t := by linarith [ht.2]
  have hst : X.T - -t < X.T := by linarith [ht.1]
  have hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
      (kernelPotential X.S.base.metric X.K (X.T - -t) X.T X.p) :=
    kernelPotential_contMDiff hK has hst le_rfl X.p
  have hc := thm1569SolitonNormSq_continuous (X.S.base.metric (X.T - -t)) hf (1 / (2 * -t))
  have heq : thm1569RowTensorSliceIntegrand X t = fun x => ENNReal.ofReal (2 * -t) *
      ENNReal.ofReal (thm1569SolitonNormSq (X.S.base.metric (X.T - -t)) hf (1 / (2 * -t)) x) := by
    funext x
    unfold thm1569RowTensorSliceIntegrand
    rw [thm1569FrameDefect_eq_ofReal_normSq _ hf]
  rw [heq]
  exact measurable_const.mul hc.measurable.ennreal_ofReal

variable (E) in
/-- **(T-2-box-m) PROVED.** Eventually the row tensor integrand is measurable at every chart time
of `(a, b)`, and the slice integrals are a.e.-measurable in time: on `(a, b)` they are
`ofReal (-(d𝒲/dτ)(-t))`. -/
theorem thm1569RowTensorMeasurability : Thm1569RowTensorMeasurabilityStatement.{u} E := by
  intro _ Y X hX a b hab hb0
  have hA : 0 < 2 * -a := by linarith
  filter_upwards [thm1569_eventually_slab hX hA] with k hslab
  have hτ : ∀ t ∈ Ioo a b, -t ∈ Ioc 0 (2 * -a) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t ht => thm1569RowTensorSliceIntegrand_measurable (X k) hA hslab (hτ t ht), ?_⟩
  set w : ℝ → ℝ := fun r => densityWEntropy ((X k).S.base.metric ((X k).T - r)) r
    (fun x => (X k).K (X k).p (X k).T x ((X k).T - r)) with hw
  have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (-(deriv w (-t))) :=
    ((measurable_deriv w).comp measurable_neg).neg.ennreal_ofReal
  refine hmeas.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  obtain ⟨hd, hfin⟩ := thm1569Row_wEntropy_hasDerivWithinAt (X k) hA hslab (hτ t ht)
  have hd' : HasDerivAt w (-(thm1569RowInnerDefect (X k) (-t)).toReal) (-t) :=
    hd.hasDerivAt (Ioc_mem_nhds (by linarith [ht.2]) (by linarith [ht.1]))
  change ENNReal.ofReal (-(deriv w (-t))) = thm1569RowInnerDefect (X k) (-t)
  rw [hd'.deriv, neg_neg, ENNReal.ofReal_toReal hfin]

/-! ## (T-2-box-c): the generic child and the glue -/

variable (E) in
/-- **(T-c12) `C²` convergence in a chart gives convergence of the frame defect** (generic; the
frame-defect analogue of the proved (c12) `PerelmanBracketChartC2TendstoStatement`). Same setting
as (c12): `N` modelled on `ℝ^d`, `d = dim E`, metric `g`, `f` smooth at `p`; rows `Mₖ` with
metrics `gₖ`, `fₖ` smooth at `ψₖ p`, `ψₖ` eventually smooth on an open `U ∋ p`; a chart `c'` at
`p`, a compact neighbourhood `K ⊆ c'.target` of `c' p`, `gₖ(dψₖ v, dψₖ w) → g(v, w)` and
`fₖ ∘ ψₖ → f` in `C²` on `K`. Then for every constant `κ` the frame defect
`|Ric + ∇²fₖ - κ gₖ|²_{gₖ}` at `ψₖ p` tends to `|Ric + ∇²f - κ g|²_g` at `p`.

*Why true.* As (c12): by the proved (c0) `perelmanBracketChartLocalImmersion`, `c'⁻¹` and
eventually `ψₖ ∘ c'⁻¹` are immersions on one neighbourhood `U'` of `c' p`, hence local isometries
from the pulled back metrics; the frame defect is isometry invariant and, at `y₀ = c' p`, equals
`ofReal (G^{ia} G^{jb} A_{ij} A_{ab})`, with
`A_{ij} = Ric_{ij}(j²G) + ∂ᵢ∂ⱼF - Γᵏᵢⱼ(j¹G) ∂ₖF - κ G_{ij}`
(`ricciTensor_pull_eq_ricciJetFormula` for `Ric`; `thm1569FrameDefect_eq_ofReal_frameNormSq`
and the Gram identity `∑ A(eⱼ, eₖ)² = tr((G⁻¹A)²)` for an orthonormal frame), a continuous
function of the `2`-jets where `G` is invertible; the proved (c2)
`perelmanBracketChartJetTendsto` gives the convergence of those jets.
*Model:* `Mₖ = N = ℝ^d`, `ψₖ = id + εₖ B`: both sides are polynomial in the jets.
*Size:* 200–300; next split: (T-c1) jet naturality of the frame defect (as (c1)), plus
continuity of the jet formula (as `bracketJet_continuousAt`); (c0), (c2) are proved. -/
def FrameDefectChartC2TendstoStatement : Prop :=
  ∀ {d : ℕ} {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N]
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace E (M k)]
    [∀ k, IsManifold 𝓘(ℝ, E) ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, SigmaCompactSpace (M k)]
    (g : SmoothRiemannianMetric (𝓡 d) N) (f : N → ℝ)
    (gk : ∀ k, SmoothRiemannianMetric 𝓘(ℝ, E) (M k)) (fk : ∀ k, M k → ℝ)
    (ψ : ∀ k, N → M k) (κ : ℝ) (c' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin d)))
    (K : Set (EuclideanSpace ℝ (Fin d))) (U : Set N) (p : N),
    d = Module.finrank ℝ E →
    c' ∈ atlas (EuclideanSpace ℝ (Fin d)) N → p ∈ c'.source →
    IsCompact K → K ⊆ c'.target → K ∈ 𝓝 (c' p) →
    IsOpen U → p ∈ U → (∀ᶠ k in atTop, ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ (ψ k) U) →
    ContMDiffAt (𝓡 d) 𝓘(ℝ, ℝ) ∞ f p →
    (∀ᶠ k in atTop, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fk k) (ψ k p)) →
    MapCPConvergenceOn
      (K ×ˢ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) 2
      (fun k => rowSliceMetricCoord (gk k) (ψ k) c') (sliceMetricCoord g c') →
    MapCPConvergenceOn K 2 (fun k z => fk k (ψ k (c'.symm z))) (fun z => f (c'.symm z)) →
    Tendsto (fun k => thm1569FrameDefect (gk k) (fk k) κ (ψ k p)) atTop
      (𝓝 (thm1569FrameDefect g f κ p))

/-- **(T-2-box-c) `Thm1569ChartSliceFrameDefectConvStatement`** over (T-c12): J670's (Sc-i-c)
glue with the proved (c3). -/
theorem thm1569ChartSliceFrameDefectConv_of_c12
    (hJ : FrameDefectChartC2TendstoStatement.{u} E) :
    Thm1569ChartSliceFrameDefectConvStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c s hs hsa p
  have hP := thm1569ChartSlicePotentialC2_of_densityLimit E (thm1569ChartSliceDensityLimit E)
  -- `c(p, s) ∈ ℛ ⊆ ℛ*`
  have hreg : c.toSpaceTime (p, ⟨s, hs.1⟩) ∈ R.flow.regularPart :=
    ⟨c, hs.2, ⟨(p, ⟨s, hs.1⟩), rfl⟩⟩
  have hstar : c.toSpaceTime (p, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    ⟨hsa, limitRowRegularStar E Y Z hlim φ R C hZ a M hS hI hIn hcompat
      (limitRowWindowPoint_mem_regularPart Z φ R hZ.2.1 M a (c.times_subset hs.1) hsa
        (c.slice ⟨s, hs.1⟩ p) hreg)⟩
  have hev : ∀ᶠ k in atTop, c.toSpaceTime (p, ⟨s, hs.1⟩) ∈ D.domain k :=
    (D.exhausts _ isCompact_singleton (singleton_subset_iff.2 hstar)).mono
      fun k hk => hk (mem_singleton _)
  obtain ⟨k₀, hk₀⟩ := hev.exists
  have hdim : c.dim = Module.finrank ℝ E := D.dim_eq c (p, ⟨s, hs.1⟩) hstar
  -- the chart ball `K`
  set c' := chartAt (EuclideanSpace ℝ (Fin c.dim)) p with hc'def
  have hc' : c' ∈ atlas (EuclideanSpace ℝ (Fin c.dim)) c.Carrier := chart_mem_atlas _ p
  have hp : p ∈ c'.source := mem_chart_source _ p
  set O := thm1569ChartSliceDomain D c hs.1 k₀ with hOdef
  have hO : IsOpen O := isOpen_thm1569ChartSliceDomain D c hs.1 k₀
  have hpO : p ∈ O := hk₀
  have hT : IsOpen (c'.target ∩ c'.symm ⁻¹' O) := c'.isOpen_inter_preimage_symm hO
  have hpT : c' p ∈ c'.target ∩ c'.symm ⁻¹' O :=
    ⟨c'.map_source hp, by simpa [c'.left_inv hp] using hpO⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hT (c' p) hpT
  set K := Metric.closedBall (c' p) (r / 2) with hKdef
  have hKT : K ⊆ c'.target ∩ c'.symm ⁻¹' O :=
    (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hKt : K ⊆ c'.target := fun z hz => (hKT hz).1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKn : K ∈ 𝓝 (c' p) := Metric.closedBall_mem_nhds _ (by linarith)
  have hKstar : ∀ z ∈ K,
      c.toSpaceTime (c'.symm z, ⟨s, hs.1⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat :=
    fun z hz => D.domain_subset k₀ (hKT hz).2
  obtain ⟨hf, hfk, hconv⟩ :=
    hP Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat D x₀ hx₀ c s hs hsa c' hc' K hKt hK hKstar
  have hmet := D.slice_metric c s hs.1 c' hc' K hKt hK hKstar 2
  have hsm : ∀ᶠ k in atTop, ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞
      (fun y => D.map k (c.toSpaceTime (y, ⟨s, hs.1⟩))) O := by
    filter_upwards [eventually_ge_atTop k₀] with k hk
    exact (D.slice_smooth c k s hs.1).mono fun y hy => D.domain_mono hk hy
  have key := hJ (M := fun k => (Z (φ k)).M) (c.metric s)
    (fun y => thm1569Potential R.flow (Module.finrank ℝ E) x₀ (c.toSpaceTime (y, ⟨s, hs.1⟩)))
    (fun k => (Z (φ k)).S.base.metric ((Z (φ k)).T + s))
    (fun k => kernelPotential (Z (φ k)).S.base.metric (Z (φ k)).K ((Z (φ k)).T + s)
      (Z (φ k)).T (Z (φ k)).p)
    (fun k y => D.map k (c.toSpaceTime (y, ⟨s, hs.1⟩))) (1 / (2 * -s)) c' K O p hdim hc' hp hK
    hKt hKn hO hpO hsm (hf p hstar) (hfk.mono fun k hk => hk.contMDiffAt) hmet hconv
  simp only [hx₀, zero_sub, sub_neg_eq_add]
  refine key.congr' ?_
  filter_upwards [hev] with k hk
  have hmap : thm1569ChartSliceMap D c hs.1 k p = D.map k (c.toSpaceTime (p, ⟨s, hs.1⟩)) := by
    unfold thm1569ChartSliceMap Set.piecewise
    exact ite_eq_left hk
  rw [hmap]

/-! ## Consumers -/

/-- **(T-2-box) `Thm1569TensorChartBoxStatement` over (T-c12) alone**: J716's
`thm1569TensorChartBox_of_shared` with (T-2-box-c) from (T-c12) and the proved (T-2-box-m). -/
theorem thm1569TensorChartBox_of_c12 (hJ : FrameDefectChartC2TendstoStatement.{u} E) :
    Thm1569TensorChartBoxStatement.{u} E :=
  thm1569TensorChartBox_of_shared (thm1569ChartSliceFrameDefectConv_of_c12 hJ)
    (thm1569RowTensorMeasurability E)

/-- **(T-2) `Thm1569TensorLimitPassageStatement` over (T-c12) and (T-2-C).** -/
theorem thm1569TensorLimitPassage_of_c12 (hJ : FrameDefectChartC2TendstoStatement.{u} E)
    (hcont : Thm1569ChartFrameDefectTimeContinuityStatement.{u}) :
    Thm1569TensorLimitPassageStatement.{u} E :=
  thm1569TensorLimitPassage_of_box (thm1569TensorChartBox_of_c12 hJ) hcont

/-- **Theorem 15.69 at `Δ = 4` in every dimension over (T-c12), (T-2-C), `hK`, `hP`, (ER-fwd)**:
J711's `thm1569_four_coneALE_noCSR_tensorBox` with (T-1a) the proved `thm1569RowTensorBand` and
(T-2-box) from `thm1569TensorChartBox_of_c12`. -/
theorem thm1569_four_coneALE_noCSR_frameC12
    (hJ : ∀ (n : ℕ) [NeZero n],
      FrameDefectChartC2TendstoStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hcont : Thm1569ChartFrameDefectTimeContinuityStatement.{0})
    (hK : ∀ (n : ℕ) [NeZero n], Thm1569KernelStatement.{0} (EuclideanSpace ℝ (Fin n)))
    (hP : ∀ (n : ℕ) [NeZero n], Thm1569StructureStatement.{0} (EuclideanSpace ℝ (Fin n)) n 4)
    (hF : ∀ (n : ℕ) [NeZero n],
      Thm1569SlabRadiusForwardExistenceStatement'.{0} (EuclideanSpace ℝ (Fin n)) n 4) :
    ∀ (n : ℕ) [NeZero n], Thm1569Statement.{0, 0} (EuclideanSpace ℝ (Fin n)) n 4 :=
  thm1569_four_coneALE_noCSR_tensorBox (fun _ _ => thm1569RowTensorBand _)
    (fun n _ => thm1569TensorChartBox_of_c12 (hJ n)) hcont hK hP hF

end RicciFlow.Bamler.Structure
