/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box218ChartDefectLocalLowerSplit

/-! # Box 2.18, child (Dl-3): lower semicontinuity of the soliton defect, split

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: Theorem 2.18 (l.746–772), (2.19)
(l.748–752), proof via Theorem 15.69 (l.5581), second paragraph (l.5607–5614).

`Box218ChartDefectLowerSemicontStatement` (`Box218ChartDefectLocalLowerSplit.lean:63`, frozen) is
closed here (`box218ChartDefectLowerSemicont_of_children`). The defect `box218ChartSolitonDefect`
is a supremum over `g_t`-orthonormal frames `e` of `∑ᵢⱼ B_t(eᵢ, eⱼ)²`,
`B_t = Ric_{g_t} + ∇²_{g_t} f_t - g_t/(2|t|)`. A frame `e₀` with `η < ∑ B_s(e₀ᵢ, e₀ⱼ)²` at
`(p₀, s)` is moved continuously to `g_t(p)`-orthonormal frames `e(p, t)` (Gram–Schmidt in the
coordinates of the chart at `p₀`, then `T_p = tangentCoordChange (𝓡 φ.dim) p₀ p p`), and the frame
sum along `e(p, t)` is continuous; so it stays above `η`, and so does the supremum.

Children (tangent vectors are fed in the coordinates of the chart at `p₀`, since the identification
`T_p = ℝ^{φ.dim}` through `chartAt p` need not vary continuously with `p`):

* (Ls-1) `OrthonormalFrameFamilyStatement`: continuous Gram–Schmidt (generic linear algebra).
* (Ls-2a) `Box218ChartRicciPairingContStatement`: `(p, t) ↦ Ric_{g_t}(T_p a, T_p b)` is
  continuous at `(p₀, s)` for `a, b` continuous at `(p₀, s)`.
* (Ls-2b) `Box218ChartHessPairingContStatement`: the same for `∇²_{g_t} f_t`, `v > 0`.
* (Ls-2c) `Box218ChartMetricPairingContStatement`: the same for `g_t`.

Proved here: the chart times are a neighbourhood of every chart time
(`box218ChartTimes_mem_nhds`) and the glue (Ls-3).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology DifferentialGeometry Metric
open RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry
open scoped Manifold ContDiff NNReal ENNReal

attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf

namespace RicciFlow.Bamler.Structure

universe u v

/-! ## Children -/

/-- **Child (Ls-1): continuous Gram–Schmidt.** Let `G x` be a family of symmetric bilinear forms
on a finite-dimensional real space `E`, with `x ↦ G x u w` continuous at `x₀` for all fixed
`u, w`. Every `G x₀`-orthonormal family `e₀ : Fin d → E` extends to a family `e x` continuous at
`x₀`, with `e x₀ = e₀`, that is `G x`-orthonormal for `x` near `x₀`.
*Why true:* the Gram matrix `M(x) = (G x (e₀ i) (e₀ j))ᵢⱼ` is symmetric, continuous at `x₀` and
`M(x₀) = 1`, so it is positive definite near `x₀`; there Gram–Schmidt for `G x` applied to `e₀`
is defined, its coefficients are rational functions and square roots of the entries of `M(x)`
with positive denominators, hence continuous at `x₀`, and at `x₀` it returns `e₀`. (Away from
`x₀`, `e x` is arbitrary.) No positivity of `G x` off `span e₀` is needed.
*Model:* `d = 1`: `e x = e₀ / √(G x e₀ e₀)` near `x₀`.
*Size:* 80–150 lines (induction on `d`, or `e = e₀ · M(x)^{-1/2}`). -/
def OrthonormalFrameFamilyStatement : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (G : X → E →L[ℝ] E →L[ℝ] ℝ) (x₀ : X),
    (∀ x u w, G x u w = G x w u) → (∀ u w, ContinuousAt (fun x => G x u w) x₀) →
    ∀ e₀ : Fin d → E, (∀ i j, G x₀ (e₀ i) (e₀ j) = if i = j then 1 else 0) →
      ∃ e : X → Fin d → E, ContinuousAt e x₀ ∧ e x₀ = e₀ ∧
        ∀ᶠ x in 𝓝 x₀, ∀ i j, G x (e x i) (e x j) = if i = j then 1 else 0

/-! The tangent space `T_p` of `φ.Carrier` is `ℝ^{φ.dim}` read through `chartAt p`, which need not
vary continuously with `p`. The pairing children therefore feed tangent vectors with coordinates
`a, b` in the fixed chart at `p₀`, `T_p a = tangentCoordChange (𝓡 φ.dim) p₀ p p a`. -/

/-- **Child (Ls-2a): the chart Ricci pairing is jointly continuous.** On a regular chart `φ`,
for `a, b : φ.Carrier × φ.times → ℝ^{φ.dim}` continuous at `(p₀, s)`,
`(p, t) ↦ Ric_{g_t}(p)(T_p a, T_p b)` is continuous at `(p₀, s)`, `T_p` the coordinate change from
the chart at `p₀` to the chart at `p`.
*Why true:* `φ.times` is open in `ℝ` (`box218ChartTimes_mem_nhds`) and `g` is jointly smooth on
`φ.Carrier × φ.times` (`IsRicciFlowOn.locallySmooth`, `chartGramMatrix_joint_contMDiffOn`), so the
components of `Ric_{g_t}` in the chart at `p₀` (polynomials in `g_{ij}`, `g^{ij}` and their first
two spatial derivatives) are continuous in `(p, t)`, and `Ric` is tensorial (chart change by `T_p`).
*Size:* 120–200 lines. -/
def Box218ChartRicciPairingContStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ (s : φ.times) (p₀ : φ.Carrier)
      (a b : φ.Carrier × φ.times → EuclideanSpace ℝ (Fin φ.dim)),
      ContinuousAt a (p₀, s) → ContinuousAt b (p₀, s) →
        ContinuousAt (fun x : φ.Carrier × φ.times =>
          ricciTensor (φ.metric x.2) x.1 (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (a x))
            (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (b x))) (p₀, s)

/-- **Child (Ls-2b): the chart Hessian pairing of the potential is jointly continuous.** On a
regular chart `φ` with `v > 0`, for `a, b` continuous at `(p₀, s)`,
`(p, t) ↦ ∇²_{g_t} f_t(p)(T_p a, T_p b)` is continuous at `(p₀, s)`, `f = box218FlowPotential L`.
*Why true:* the density is jointly smooth on the chart (`IsConjugateHeatOn.jointSmooth` for
`isConjugateHeatOn_regularPartConjugateDensity`) and positive, and `t ≠ 0` on the chart, so
`f = -log v - (n/2) log(4π|t|)` is jointly smooth; the components `∂ᵢ∂ⱼ f - Γᵏᵢⱼ ∂ₖ f` of
`hessFun` in the chart at `p₀` are continuous in `(p, t)` (`g` jointly smooth), and the Hessian
is tensorial (chart change by `T_p`).
*Size:* 150–250 lines. -/
def Box218ChartHessPairingContStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas,
      (∀ (q : φ.Carrier) (t : φ.times), 0 < box218FlowDensity L (φ (q, t)).val) →
      ∀ (s : φ.times) (p₀ : φ.Carrier)
        (a b : φ.Carrier × φ.times → EuclideanSpace ℝ (Fin φ.dim)),
        ContinuousAt a (p₀, s) → ContinuousAt b (p₀, s) →
          ContinuousAt (fun x : φ.Carrier × φ.times =>
            hessFun (φ.metric x.2) (fun q : φ.Carrier => box218FlowPotential L (φ (q, x.2)).val)
              x.1 (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (a x))
              (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (b x))) (p₀, s)

/-- **Child (Ls-2c): the chart metric pairing is jointly continuous.** On a regular chart `φ`,
for `a, b` continuous at `(p₀, s)`, `(p, t) ↦ g_t(p)(T_p a, T_p b)` is continuous at `(p₀, s)`.
*Why true:* `φ.times` is open in `ℝ` and `g` is jointly smooth on `φ.Carrier × φ.times`
(`IsRicciFlowOn.locallySmooth`): `g_t(p)(T_p a, T_p b) = ∑ G_{ij}(p, t) aⁱ bʲ` with `G` the Gram
matrix of `g_t` in the chart at `p₀` (`chartGramMatrix`), jointly continuous
(`chartGramMatrix_joint_contMDiffOn`).
*Size:* 40–100 lines. -/
def Box218ChartMetricPairingContStatement : Prop :=
  ∀ {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞} (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf),
    ∀ φ ∈ L.regSpacetime.atlas, ∀ (s : φ.times) (p₀ : φ.Carrier)
      (a b : φ.Carrier × φ.times → EuclideanSpace ℝ (Fin φ.dim)),
      ContinuousAt a (p₀, s) → ContinuousAt b (p₀, s) →
        ContinuousAt (fun x : φ.Carrier × φ.times =>
          (φ.metric x.2).inner x.1 (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (a x))
            (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (b x))) (p₀, s)

/-! ## Chart times are open -/

/-- The chart times of a regular chart are a neighbourhood of each chart time. -/
theorem box218ChartTimes_mem_nhds {n : ℕ} [NeZero n] {Y₀ τ₀ : ℝ} {Tinf : ℝ≥0∞}
    (L : NoncollapsedRFLimit n Y₀ τ₀ Tinf)
    (φ : SpacetimeChart L.limit.times L.flow.regularPart L.regSpacetime.time)
    (s : φ.times) : φ.times ∈ 𝓝 (s : ℝ) := by
  have hlim : IsOpen L.limit.times := by
    rw [L.times_eq]
    exact box218_isOpen_limitTimes_ae2 Tinf
  have h := φ.times_mem_nhdsWithin _ s.2
  rwa [nhdsWithin_eq_nhds.2 (hlim.mem_nhds (φ.times_subset s.2))] at h

/-! ## The glue (Ls-3) -/

/-- **(Dl-3) `Box218ChartDefectLowerSemicontStatement`** over continuous Gram–Schmidt (Ls-1) and
the joint continuity of the three chart pairings (Ls-2a, Ls-2b, Ls-2c). -/
theorem box218ChartDefectLowerSemicont_of_children
    (hfr : OrthonormalFrameFamilyStatement.{0, 0})
    (hric : Box218ChartRicciPairingContStatement)
    (hhess : Box218ChartHessPairingContStatement)
    (hmet : Box218ChartMetricPairingContStatement) :
    Box218ChartDefectLowerSemicontStatement := by
  intro n _ Y₀ τ₀ Tinf L φ hφ hpos s p₀ η hη
  -- reduce to the neighbourhood filter of `(p₀, s)` in `φ.Carrier × φ.times`
  suffices h : ∀ᶠ y in 𝓝 (p₀, s), η < box218ChartSolitonDefect L φ y.2 y.1 by
    have hemb : IsEmbedding (Prod.map (id : φ.Carrier → φ.Carrier) (Subtype.val :
        φ.times → ℝ)) := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    have hmap := hemb.map_nhds_of_mem (p₀, s) (by
      rw [range_prodMap, range_id, Subtype.range_coe]
      exact prod_mem_nhds univ_mem (box218ChartTimes_mem_nhds L φ s))
    change ∀ᶠ x in 𝓝 (Prod.map id Subtype.val (p₀, s)), _
    rw [← hmap, eventually_map]
    exact h.mono fun y hy _ => hy
  have hs0 : (s : ℝ) ≠ 0 := (L.times_eq.subset (φ.times_subset s.2)).1.ne
  have hT0 : ∀ v : TangentSpace (𝓡 φ.dim) p₀, tangentCoordChange (𝓡 φ.dim) p₀ p₀ p₀ v = v :=
    fun v => tangentCoordChange_self (mem_extChartAt_source p₀)
  obtain ⟨e₀, he₀⟩ := lt_iSup_iff.1 hη
  obtain ⟨horth, hlt⟩ := lt_iSup_iff.1 he₀
  have horth' : ∀ i j, (φ.metric s).inner p₀ (tangentCoordChange (𝓡 φ.dim) p₀ p₀ p₀ (e₀ i))
      (tangentCoordChange (𝓡 φ.dim) p₀ p₀ p₀ (e₀ j)) = if i = j then 1 else 0 := by
    intro i j
    rw [hT0, hT0]
    exact horth i j
  obtain ⟨e, hec, he0, heorth⟩ := hfr (X := φ.Carrier × φ.times)
    (E := EuclideanSpace ℝ (Fin φ.dim))
    (fun x => ((φ.metric x.2).inner x.1).bilinearComp (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1)
      (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1)) (p₀, s)
    (fun x u w => (φ.metric x.2).symm x.1 _ _)
    (fun u w => hmet L φ hφ s p₀ (fun _ => u) (fun _ => w) continuousAt_const
      continuousAt_const) e₀ horth'
  have hei : ∀ i, ContinuousAt (fun x => e x i) (p₀, s) := fun i =>
    (continuous_apply i).continuousAt.comp hec
  have habs : ContinuousAt (fun x : φ.Carrier × φ.times => |(x.2 : ℝ)|) (p₀, s) :=
    (continuous_abs.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
  have hc : ContinuousAt (fun x : φ.Carrier × φ.times => |(x.2 : ℝ)|⁻¹ / 2) (p₀, s) :=
    (habs.inv₀ (abs_ne_zero.2 hs0)).div_const 2
  have hFc : ContinuousAt (fun x : φ.Carrier × φ.times => ∑ i, ∑ j,
      (ricciTensor (φ.metric x.2) x.1 (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (e x i))
          (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (e x j)) +
        hessFun (φ.metric x.2) (fun q : φ.Carrier => box218FlowPotential L (φ (q, x.2)).val)
          x.1 (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (e x i))
          (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (e x j)) -
        (|(x.2 : ℝ)|⁻¹ / 2) * (φ.metric x.2).inner x.1
          (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (e x i))
          (tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (e x j))) ^ 2) (p₀, s) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (((hric L φ hφ s p₀ _ _ (hei i) (hei j)).add
      (hhess L φ hφ hpos s p₀ _ _ (hei i) (hei j))).sub
      (hc.mul (hmet L φ hφ s p₀ _ _ (hei i) (hei j)))).pow 2
  have hF0 : η < ENNReal.ofReal (∑ i, ∑ j,
      (ricciTensor (φ.metric s) p₀ (tangentCoordChange (𝓡 φ.dim) p₀ p₀ p₀ (e (p₀, s) i))
          (tangentCoordChange (𝓡 φ.dim) p₀ p₀ p₀ (e (p₀, s) j)) +
        hessFun (φ.metric s) (fun q : φ.Carrier => box218FlowPotential L (φ (q, s)).val)
          p₀ (tangentCoordChange (𝓡 φ.dim) p₀ p₀ p₀ (e (p₀, s) i))
          (tangentCoordChange (𝓡 φ.dim) p₀ p₀ p₀ (e (p₀, s) j)) -
        (|(s : ℝ)|⁻¹ / 2) * (φ.metric s).inner p₀
          (tangentCoordChange (𝓡 φ.dim) p₀ p₀ p₀ (e (p₀, s) i))
          (tangentCoordChange (𝓡 φ.dim) p₀ p₀ p₀ (e (p₀, s) j))) ^ 2) := by
    rw [he0]
    simp only [hT0]
    exact hlt
  filter_upwards [(ENNReal.continuous_ofReal.continuousAt.comp hFc).eventually
    (lt_mem_nhds hF0), heorth] with x hx hxo
  exact hx.trans_le (le_iSup₂_of_le (f := fun (e' : Fin φ.dim → TangentSpace (𝓡 φ.dim) x.1)
    (_ : ∀ i j, (φ.metric x.2).inner x.1 (e' i) (e' j) = if i = j then 1 else 0) =>
      ENNReal.ofReal (∑ i, ∑ j, (ricciTensor (φ.metric x.2) x.1 (e' i) (e' j) +
        hessFun (φ.metric x.2) (fun q : φ.Carrier => box218FlowPotential L (φ (q, x.2)).val) x.1
          (e' i) (e' j) - (|(x.2 : ℝ)|⁻¹ / 2) * (φ.metric x.2).inner x.1 (e' i) (e' j)) ^ 2))
    (fun i => tangentCoordChange (𝓡 φ.dim) p₀ x.1 x.1 (e x i)) hxo le_rfl)

end RicciFlow.Bamler.Structure
