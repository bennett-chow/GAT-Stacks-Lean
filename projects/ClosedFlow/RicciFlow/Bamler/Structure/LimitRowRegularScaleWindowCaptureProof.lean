/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowRegularScalePointLimitProof
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSliceVarying
import RicciFlow.Bamler.MetricFlow.ConvergenceChartAtlas

/-! # Window capture of regular-scale row points from a chart capture

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.21(c),
chartwise as `ConvergenceChart.converges_iff`) and `Thm_conv_parab_nbhd`.

`limitRowRegularScaleWindowCapture'_of_chart` proves `LimitRowRegularScaleWindowCaptureStatement'
E` (`LimitRowRegularScalePointLimitProof.lean`) from the child
`LimitRowRegularScaleWindowChartStatement' E` (**chart capture**, the `L4` input): on a tail
window `(a₀, 0)` of the subsequence `φ ∘ σ`, along a further subsequence `ns`, there is a member
`K` of the atlas form of Theorem 9.21 whose limit chart has `-a` as a chart time and a compact
set `L` of chart points such that every row point `xs (ns k + M)` is the stage-chart image of a
point of `L` at its own time.

The glue (`L4`): a subsequence of the chart points converges in `L` (compactness);
`ConvergenceChart.converges_iff` turns this into convergence within the window correspondence;
the subsequence family and correspondence are transported back to `(φ, C)`
(`lrwc_window_transport`, the converse of `lrsv_window_transport_symm`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Transport of window point convergence from a subsequence family back to the original family
(the converse of `lrsv_window_transport_symm`). -/
theorem lrwc_window_transport {A W J : Set ℝ} {I : Option ℕ → Set ℝ}
    {P : ∀ o, MetricFlowPair.{u} (I o)}
    (C : MetricFlow.Correspondence.{u, u} (fun o => (P o).flow) A)
    (κ f g : Option ℕ → Option ℕ) (hg : (fun o => κ (f o)) = g)
    {I₁ : Option ℕ → Set ℝ} {P₁ : ∀ o, MetricFlowPair.{u} (I₁ o)}
    {C₁ : MetricFlow.Correspondence.{u, u} (fun o => (P₁ o).flow) A}
    (hI : I₁ = fun o => I (κ o)) (hP : HEq P₁ (fun o => P (κ o)))
    (hC : HEq C₁ (C.reindex κ))
    {X₁ : ∀ o, ((P₁ (f o)).restrict (inter_subset_left : I₁ (f o) ∩ W ⊆ _)).flow.SpaceTime}
    {X : ∀ o, ((P (g o)).restrict (inter_subset_left : I (g o) ∩ W ⊆ _)).flow.SpaceTime}
    (hX : HEq X₁ X)
    (h : (restrictIndexedCorrespondence (fun o => P₁ (f o)) (C₁.reindex f) W).PointConvergesWithin
      (fun o => (X₁ o).time) (fun o => (X₁ o).point) J) :
    (restrictIndexedCorrespondence (fun o => P (g o)) (C.reindex g) W).PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) J := by
  subst hI
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hC
  subst hg
  obtain rfl := eq_of_heq hX
  exact h

variable (E) in
/-- **Child `L4` input (chart capture on a tail window).** In the setting of
`LimitRowRegularScalePointLimitStatement' E`: for some `a₀ < -a` and tail `M`, along a further
subsequence `ns` of the window family of `φ ∘ σ`, a member `K` of the atlas form of Theorem 9.21
has `-a` as a limit chart time, and a compact set `L` of limit chart points carries every row
point: `xs (ns k + M)` is the stage-chart image of a point of `L` at the time `-s (ns k + M)`,
which is a limit chart time. -/
def LimitRowRegularScaleWindowChartStatement' : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
    ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
      (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
        (Iic (0 : ℝ))),
      IsLimitRowSlabLimit Z φ R C → ∀ a : ℝ, 0 < a → ∀ ρ : ℝ, 0 < ρ →
      ∀ σ : ℕ → ℕ, StrictMono σ → ∀ s : ℕ → ℝ, Tendsto s atTop (𝓝 a) →
      ∀ xs : ∀ n, (Z (φ (σ n))).slabPair.flow.SpaceTime,
        (∀ n, ((xs n).time : ℝ) = -s n) →
        (∀ n, (Z (φ (σ n))).RegularScaleFloor' (s n) ρ (show (Z (φ (σ n))).M from
          (xs n).point.val)) →
      ∀ (_ : -a ∈ R.times)
        (μ : (R.flow.restrict (inter_subset_left :
          R.times ∩ Iio (-a) ⊆ R.times)).ConjugateHeatFlow),
        (∀ t, metricVariance (μ.probability t).toMeasure (μ.probability t).toMeasure ≤
          ENNReal.ofReal (bamlerHn (Module.finrank ℝ E) * (-a - t))) →
        MetricFlow.Correspondence.ConjugateFlowConvergesWithinOnCompacts
          (C.reindex (Option.map σ))
          (fun o => (limitRowFamily Z φ R (o.map σ)).times ∩
            Iio (o.elim (-a) fun n => ((xs n).time : ℝ)))
          (fun _ => inter_subset_left)
          (fun o => match o with
            | none => μ
            | some n => MetricFlow.kernelFlowFrom _ (xs n).time (xs n).point
                inter_subset_left fun _ hs => hs.2.le) ∅ →
        ∃ a₀ < -a, ∃ M : ℕ, ∃ ns : ℕ → ℕ, StrictMono ns ∧
          ∃ K : ConvergenceChart
            (fun o => limitRowWindow Z (φ ∘ σ) R M a₀ (Option.map ns o))
            ((limitRowWindowCorrespondence Z (φ ∘ σ) R (thm1528SubseqCorrespondence Z φ R C σ)
              M a₀).reindex (Option.map ns)) (∅ ∩ Ioo a₀ 0),
          ∃ L : Set K.lim.Carrier, IsCompact L ∧ ∃ _ : -a ∈ K.lim.times,
            ∀ k, ∃ q ∈ L, ∃ h : -s (ns k + M) ∈ (K.chart k).times,
              -s (ns k + M) ∈ K.lim.times ∧
              (show (Z (φ (σ (ns k + M)))).M from
                Subtype.val ((K.chart k).toSpaceTime (K.toCarrier k q, ⟨_, h⟩)).point) =
                (show (Z (φ (σ (ns k + M)))).M from (xs (ns k + M)).point.val)

/-- **Window capture over the chart capture (`L4`).** -/
theorem limitRowRegularScaleWindowCapture'_of_chart
    (hchart : LimitRowRegularScaleWindowChartStatement'.{u} E) :
    LimitRowRegularScaleWindowCaptureStatement'.{u} E := by
  intro _ Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  obtain ⟨a₀, ha₀, M, ns, hns, K, L, hL, hT, hgood⟩ :=
    hchart Y Z hlim φ R C hZ a ha ρ hρ σ hσ s hs xs hxt hxf ha' μ hvar hμ
  choose q hqL htimes hlimt hval using hgood
  have _ := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin K.lim.dim)) K.lim.Carrier
  obtain ⟨q₀, -, ns', hns', hqt⟩ := hL.tendsto_subseq hqL
  have hmono : StrictMono fun j => ns (ns' j) + M := fun i j h =>
    Nat.add_lt_add_right (hns (hns' h)) M
  have hst : Tendsto (fun j => -s (ns (ns' j) + M)) atTop (𝓝 (-a)) :=
    (hs.comp hmono.tendsto_atTop).neg
  -- the stage-chart points and their convergence (Theorem 9.21(c), chartwise)
  let xw : ∀ j, (limitRowWindow Z (φ ∘ σ) R M a₀ (Option.map ns (some (ns' j)))).flow.SpaceTime :=
    fun j => (K.chart (ns' j)).toSpaceTime (K.toCarrier (ns' j) (q (ns' j)), ⟨_, htimes (ns' j)⟩)
  have hc := (K.converges_iff ns' hns' q₀ ⟨-a, hT⟩ xw).2
    ⟨fun j => (q (ns' j), -s (ns (ns' j) + M)),
      Eventually.of_forall fun j => ⟨htimes (ns' j), hlimt (ns' j), rfl⟩,
      hqt.prodMk_nhds hst⟩
  -- read in the subsequence window family, then transport back to `(φ, C)`
  let f : Option ℕ → Option ℕ := fun o => Option.map (· + M) (Option.map ns (Option.map ns' o))
  let X₁ : ∀ o, ((limitRowFamily Z (φ ∘ σ) R (f o)).restrict
      (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).flow.SpaceTime :=
    MetricFlow.SmoothConvergence.extend
      (P := fun o => limitRowWindow Z (φ ∘ σ) R M a₀ (Option.map ns (Option.map ns' o)))
      (K.lim.toSpaceTime (q₀, ⟨-a, hT⟩)) xw
  have h1 : (restrictIndexedCorrespondence (fun o => limitRowFamily Z (φ ∘ σ) R (f o))
      ((thm1528SubseqCorrespondence Z φ R C σ).reindex f) (Ioo a₀ 0)).PointConvergesWithin
      (fun o => (X₁ o).time) (fun o => (X₁ o).point) (∅ ∩ Ioo a₀ 0) := hc
  let κ' : ℕ → ℕ := fun n => σ (ns (ns' n) + M)
  let X : ∀ o, ((limitRowFamily Z φ R (Option.map κ' o)).restrict
      (inter_subset_left : _ ∩ Ioo a₀ 0 ⊆ _)).flow.SpaceTime := fun o => match o with
    | none => X₁ none
    | some j => X₁ (some j)
  have hX : HEq X₁ X := by
    refine Function.hfunext rfl fun o o' h => ?_
    obtain rfl := eq_of_heq h
    cases o <;> rfl
  have h2 := lrwc_window_transport (W := Ioo a₀ 0) (J := ∅ ∩ Ioo a₀ 0) C (Option.map σ) f
    (Option.map κ') (funext fun o => by cases o <;> rfl) (thm1528_subseq_domains_eq Z φ σ)
    (thm1528_subseq_family_heq Z φ σ R) (thm1528SubseqCorrespondence_heq Z φ R C σ) hX h1
  exact ⟨a₀, ha₀, fun n => ns (ns' n) + M, hmono, X, rfl, fun n => ⟨rfl, hval (ns' n)⟩, h2⟩

end RicciFlow.Bamler.Structure
