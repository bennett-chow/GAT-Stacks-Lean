/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569ChartSliceWeightsProof

/-! # Theorem 15.69, (Sc-i-w), (w3): change of variables for the chart slice maps, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 15.69
(`Thm_limit_from_selfsimilar`, l.5581), proof second paragraph (l.5612–5613); Bamler II
(arXiv:2008.09298v2, `synthflow31-arxiv-2.tex`) Theorem 9.31 (`Thm_smooth_convergence`,
l.5430–5445).

`Thm1569ChartSliceJacobianMapStatement` (`Thm1569ChartSliceWeightsProof.lean`, frozen) is closed
here (`thm1569ChartSliceJacobianMap_of_children`) over two generic children about the Riemannian
Jacobian `riemannianChartJacobian g h ψ p = √(det(ψ^* h)/det g)` read in `chartAt p` (the body of
`thm1569ChartSliceJacobian`, which is this function by `rfl`):

* (w3a) `RiemannianChartJacobianContinuousOnStatement`: for `ψ` smooth on an open `U`, the
  Jacobian is continuous on `U` (chart independence of the ratio of Gram determinants);
* (w3b) `RiemannianChartJacobianImageStatement`: the Riemannian area formula: for `ψ` smooth and
  injective on an open `U` (equal dimensions), `vol_h (ψ B) = ∫_B J dvol_g` for Borel `B ⊆ U`.

(w3b) is further reduced (`riemannianChartJacobianImage_of_local`, proved) to
(w3b-loc) `RiemannianChartJacobianImageLocalStatement`, the same identity on Borel subsets of a
chart neighbourhood of each point; `thm1569ChartSliceJacobianMap_of_local` closes (w3) over (w3a)
and (w3b-loc).

Proved here: the glue (measurability of `1_{Uₖ'} Jₖ` from (w3a); the push-forward bound from
(w3b), the empty-domain case, `D.dim_eq`, and injectivity from `D.injOn`) and the countable-cover
globalization (w3b-loc) ⇒ (w3b).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE uN uM

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## The Riemannian Jacobian of a map -/

section Generic

variable {d : ℕ} {N : Type uN} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
  [IsManifold (𝓡 d) ∞ N] {M : Type uM} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The Riemannian Jacobian** of `ψ : N → M` relative to metrics `g` on `N` and `h` on `M`:
`√(det(ψ^* h)/det g)` at `p`, both Gram matrices read in the chart `chartAt p` in the standard
basis. -/
def riemannianChartJacobian (g : SmoothRiemannianMetric (𝓡 d) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (ψ : N → M) (p : N) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt
    ((Matrix.of fun i j : Fin d => rowSliceMetricCoord h ψ
        (chartAt (EuclideanSpace ℝ (Fin d)) p)
        (chartAt (EuclideanSpace ℝ (Fin d)) p p, EuclideanSpace.single i 1,
          EuclideanSpace.single j 1)).det /
      (Matrix.of fun i j : Fin d => sliceMetricCoord g
        (chartAt (EuclideanSpace ℝ (Fin d)) p)
        (chartAt (EuclideanSpace ℝ (Fin d)) p p, EuclideanSpace.single i 1,
          EuclideanSpace.single j 1)).det))

end Generic

/-! ## Children -/

variable (E) in
/-- **(w3a) The Riemannian Jacobian of a smooth map is continuous.** For `ψ : N → M` smooth on an
open `U`, `riemannianChartJacobian g h ψ` is continuous on `U`.

*Why true.* For a chart `c'` at `p` with transition `T = d(c' ∘ (chartAt p)⁻¹)` at `chartAt p p`,
the chain rule (`ψ` differentiable at `p`, `U` open) gives `G'_ψ = Tᵀ⁻¹ G_ψ T⁻¹` and
`G'_g = Tᵀ⁻¹ G_g T⁻¹` for the Gram matrices of `ψ^* h` and `g`, so the ratio of determinants is
the same in every chart. Near `a ∈ U` it is therefore read in the fixed chart `chartAt a`, where
the Gram entries are continuous (`h`, `g` smooth, `ψ` is `C¹`) and `det g > 0`.
*Size:* 120–180 lines; next split: chart independence of the ratio (algebra as in
`homothetyChartGram`, `RiemannianVolumeHomothetyImageProof.lean`), continuity in a fixed chart. -/
def RiemannianChartJacobianContinuousOnStatement : Prop :=
  ∀ (d : ℕ) (N : Type uN) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] (M : Type uM) [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] (g : SmoothRiemannianMetric (𝓡 d) N)
    (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : Set N) (ψ : N → M),
    IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ ψ U →
      ContinuousOn (riemannianChartJacobian g h ψ) U

variable (E) in
/-- **(w3b) The Riemannian area formula.** For `ψ : N → M` smooth and injective on an open `U`,
`dim N = dim M`, and a Borel `B ⊆ U`: `ψ B` is Borel and `vol_h (ψ B) = ∫_B J dvol_g`,
`J = riemannianChartJacobian g h ψ`.

*Why true.* Cover `U` by countably many open `W` with `W` in a chart `x` of `N` and `ψ W` in a
chart `y` of `M`; on `W`, with `Φ̃ = y ∘ ψ ∘ x⁻¹`, `vol_h (ψ B) = ∫_{Φ̃(x B)} √det H ∘ y⁻¹`
(`chartVolume_image_eq` for the model `𝓘(ℝ, E)`), Mathlib's change of variables for injective
differentiable maps (`lintegral_image_eq_lintegral_abs_det_fderiv_mul`,
`measurable_image_of_fderivWithin`) turns this into `∫_{x B} |det DΦ̃| √det H(Φ̃)`, and
`|det DΦ̃| √det H(Φ̃) = √det(ψ^* h)_x = J ∘ x⁻¹ · √det G_x` (chart independence of `J`, as in
(w3a)); `= ∫_B J dvol_g`. Disjointed pieces and injectivity on `U` globalize (as in
`riemannianVolume_homothety_image_measurableSet`). No immersion is needed: the Euclidean area
formula holds for injective differentiable maps.
*Size:* 200–300 lines; next split: (local) the identity on Borel `B ⊆ W` for a chart
neighbourhood `W` of each point; (global) the countable-cover globalization. -/
def RiemannianChartJacobianImageStatement : Prop :=
  ∀ (d : ℕ) (N : Type uN) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N] (M : Type uM) [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 d) N) (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : Set N)
    (ψ : N → M), Module.finrank ℝ E = d → IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ ψ U →
      InjOn ψ U → ∀ B ⊆ U, MeasurableSet B →
        MeasurableSet (ψ '' B) ∧
          riemannianVolumeMeasure 𝓘(ℝ, E) M h (ψ '' B) =
            ∫⁻ x in B, riemannianChartJacobian g h ψ x ∂(riemannianVolumeMeasure (𝓡 d) N g)

variable (E) in
/-- **(w3b-loc) The local Riemannian area formula.** For `ψ : N → M` smooth and injective on an
open `U`, `dim N = dim M`: every `a ∈ U` has an open neighbourhood `W ⊆ U` such that for Borel
`B ⊆ W`, `ψ B` is Borel and `vol_h (ψ B) = ∫_B J dvol_g`, `J = riemannianChartJacobian g h ψ`.

*Why true.* Take `W ⊆ U ∩ (chartAt a).source ∩ ψ⁻¹((chartAt (ψ a)).source)` open (`ψ` continuous
on `U`); then the chart computation of (w3b) (`chartVolume_image_eq` for both manifolds,
`lintegral_image_eq_lintegral_abs_det_fderiv_mul`, `|det DΦ̃| √det H(Φ̃) = J ∘ x⁻¹ √det G_x`).
*Size:* 150–250 lines; the model of `M` is `𝓘(ℝ, E)` (finrank `d`), not `𝓡 d`, so
`chartVolume_image_eq` needs its `𝓘(ℝ, E)` analogue; the pointwise identity is the
`homothetyChartJacobian` computation with `λ g₁` replaced by `ψ^* h`. -/
def RiemannianChartJacobianImageLocalStatement : Prop :=
  ∀ (d : ℕ) (N : Type uN) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin d)) N]
    [IsManifold (𝓡 d) ∞ N] [T2Space N] [SigmaCompactSpace N] (M : Type uM) [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (𝓡 d) N) (h : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : Set N)
    (ψ : N → M), Module.finrank ℝ E = d → IsOpen U → ContMDiffOn (𝓡 d) 𝓘(ℝ, E) ∞ ψ U →
      InjOn ψ U → ∀ a ∈ U, ∃ W : Set N, IsOpen W ∧ a ∈ W ∧ W ⊆ U ∧
        ∀ B ⊆ W, MeasurableSet B → MeasurableSet (ψ '' B) ∧
          riemannianVolumeMeasure 𝓘(ℝ, E) M h (ψ '' B) =
            ∫⁻ x in B, riemannianChartJacobian g h ψ x ∂(riemannianVolumeMeasure (𝓡 d) N g)

variable (E) in
/-- **(w3b) from (w3b-loc)**: a countable subcover, disjointed pieces and injectivity on `U`
(as in `riemannianVolume_homothety_image_measurableSet`). -/
theorem riemannianChartJacobianImage_of_local
    (hL : RiemannianChartJacobianImageLocalStatement.{uE, uN, uM} E) :
    RiemannianChartJacobianImageStatement.{uE, uN, uM} E := by
  intro d N _ _ _ _ _ M _ _ _ _ _ g h U ψ hdim hU hsm hinj D hDV hD
  have : BorelSpace N := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  have : BorelSpace M := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  choose W hWo hmem hWV hWB using hL d N M g h U ψ hdim hU hsm hinj
  let W' : U → Set N := fun a => W a a.2
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin d)) N
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W' (fun a => hWo a a.2)
  rcases D.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hUW : U ⊆ ⋃ a ∈ T, W' a := by
    intro x hx
    rw [hTU]
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hmem x hx⟩
  have hTne : T.Nonempty := by
    obtain ⟨a, haT, -⟩ := mem_iUnion₂.1 (hUW (hDV hx₀))
    exact ⟨a, haT⟩
  obtain ⟨e, rfl⟩ := hTc.exists_eq_range hTne
  let Wn : ℕ → Set N := fun k => W' (e k)
  have hcov : D ⊆ ⋃ k, Wn k := by
    intro x hx
    obtain ⟨a, ⟨k, rfl⟩, hxa⟩ := mem_iUnion₂.1 (hUW (hDV hx))
    exact mem_iUnion.2 ⟨k, hxa⟩
  let Dk : ℕ → Set N := fun k => D ∩ disjointed Wn k
  have hDm : ∀ k, MeasurableSet (Dk k) := fun k =>
    hD.inter (MeasurableSet.disjointed (fun j => (hWo _ (e j).2).measurableSet) k)
  have hDd : Pairwise (Function.onFun Disjoint Dk) := fun i j hij =>
    (disjoint_disjointed Wn hij).mono inter_subset_right inter_subset_right
  have hDD : D = ⋃ k, Dk k := by
    simp only [Dk]
    rw [← inter_iUnion, iUnion_disjointed]
    exact (inter_eq_left.2 hcov).symm
  have hloc' : ∀ k, MeasurableSet (ψ '' Dk k) ∧
      riemannianVolumeMeasure 𝓘(ℝ, E) M h (ψ '' Dk k) =
        ∫⁻ x in Dk k, riemannianChartJacobian g h ψ x ∂(riemannianVolumeMeasure (𝓡 d) N g) :=
    fun k => hWB (e k) (e k).2 (Dk k) (inter_subset_right.trans (disjointed_subset _ _)) (hDm k)
  have himgd : Pairwise (Function.onFun Disjoint fun k => ψ '' Dk k) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have hyx := hinj (hDV hy.1) (hDV hx.1) hxy
    subst hyx
    exact Set.disjoint_left.1 (hDd hij) hx hy
  have himg : ψ '' D = ⋃ k, ψ '' Dk k := by
    conv_lhs => rw [hDD]
    exact image_iUnion
  refine ⟨himg ▸ MeasurableSet.iUnion fun k => (hloc' k).1, ?_⟩
  calc riemannianVolumeMeasure 𝓘(ℝ, E) M h (ψ '' D)
      = ∑' k, riemannianVolumeMeasure 𝓘(ℝ, E) M h (ψ '' Dk k) := by
        rw [himg, measure_iUnion himgd fun k => (hloc' k).1]
    _ = ∑' k, ∫⁻ x in Dk k, riemannianChartJacobian g h ψ x
          ∂(riemannianVolumeMeasure (𝓡 d) N g) := tsum_congr fun k => (hloc' k).2
    _ = ∫⁻ x in D, riemannianChartJacobian g h ψ x ∂(riemannianVolumeMeasure (𝓡 d) N g) := by
        rw [← lintegral_iUnion hDm hDd, ← hDD]

/-! ## The glue -/

variable (E) in
/-- **(w3) `Thm1569ChartSliceJacobianMapStatement`** over (w3a) and (w3b). -/
theorem thm1569ChartSliceJacobianMap_of_children
    (hA : RiemannianChartJacobianContinuousOnStatement.{uE, u, u} E)
    (hB : RiemannianChartJacobianImageStatement.{uE, u, u} E) :
    Thm1569ChartSliceJacobianMapStatement.{u} E := by
  intro _ Y Z htol φ R C hZ a M hM hS hI hIn hcompat D c s hs hsw k
  classical
  set U := thm1569ChartSliceDomain D c hs.1 k with hUdef
  set ψ₀ : c.Carrier → (Z (φ k)).M := fun y => D.map k (c.toSpaceTime (y, ⟨s, hs.1⟩))
    with hψ₀
  have hU : IsOpen U := isOpen_thm1569ChartSliceDomain D c hs.1 k
  have hsm : ContMDiffOn (𝓡 c.dim) 𝓘(ℝ, E) ∞ ψ₀ U := D.slice_smooth c k s hs.1
  have hJ : thm1569ChartSliceJacobian D c hs.1 k =
      riemannianChartJacobian (c.metric s) ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)) ψ₀ :=
    rfl
  have : BorelSpace c.Carrier := RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf _
  have hmeas : Measurable (U.indicator (thm1569ChartSliceJacobian D c hs.1 k)) := by
    rw [← Set.piecewise_eq_indicator, hJ]
    exact ContinuousOn.measurable_piecewise (hA _ _ _ _ _ U ψ₀ hU hsm) continuousOn_const
      hU.measurableSet
  refine ⟨hmeas, ?_⟩
  rcases U.eq_empty_or_nonempty with hUe | ⟨p, hp⟩
  · rw [hUe, Set.indicator_empty, show (fun _ : c.Carrier => (0 : ℝ≥0∞)) = 0 from rfl,
      withDensity_zero, Measure.map_zero]
    exact Measure.zero_le _
  have hdim : Module.finrank ℝ E = c.dim :=
    (D.dim_eq c (p, ⟨s, hs.1⟩) (D.domain_subset k hp)).symm
  have hinj : InjOn ψ₀ U := by
    intro x hx y hy hxy
    have h1 := D.injOn k _ hx _ hy rfl hxy
    exact (Prod.ext_iff.1 (c.isOpenEmbedding_toSpaceTime.injective h1)).1
  have hψm := measurable_thm1569ChartSliceMap D c hs.1 k
  rw [Measure.le_iff]
  intro A hA
  have hB := hB _ _ _ (c.metric s) ((Z (φ k)).S.base.metric ((Z (φ k)).T + s)) U ψ₀ hdim hU
    hsm hinj (U ∩ thm1569ChartSliceMap D c hs.1 k ⁻¹' A) inter_subset_left
    (hU.measurableSet.inter (hψm hA))
  rw [Measure.map_apply hψm hA, withDensity_apply _ (hψm hA),
    lintegral_indicator hU.measurableSet, Measure.restrict_restrict hU.measurableSet, hJ,
    ← hB.2]
  refine measure_mono ?_
  rintro _ ⟨x, ⟨hxU, hxA⟩, rfl⟩
  have hx : thm1569ChartSliceMap D c hs.1 k x = ψ₀ x := ite_eq_left hxU
  rw [mem_preimage, hx] at hxA
  exact hxA

variable (E) in
/-- **(w3) over (w3a) and the local area formula (w3b-loc).** -/
theorem thm1569ChartSliceJacobianMap_of_local
    (hA : RiemannianChartJacobianContinuousOnStatement.{uE, u, u} E)
    (hL : RiemannianChartJacobianImageLocalStatement.{uE, u, u} E) :
    Thm1569ChartSliceJacobianMapStatement.{u} E :=
  thm1569ChartSliceJacobianMap_of_children E hA (riemannianChartJacobianImage_of_local E hL)

end RicciFlow.Bamler.Structure
