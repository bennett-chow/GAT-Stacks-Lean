/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.DensityInverse
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Lower semicontinuity of the pointed Nash integral on exhausting charts

Bamler, *Structure theory of non-collapsed limits of Ricci flows*,
arXiv:2009.03243v2, Theorem 15.45(a), uses condition (15.46) to work on
a full-conjugate-measure set of regular convergence. For the lower bound,
a common lower bound on the potentials permits Fatou's lemma. The geometric
inputs below are domination of the transported partial rows and convergence
of their densities and potentials on that full-measure set.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology
open DifferentialGeometry.PDE.RicciFlow.Entropy
noncomputable section
namespace BryantBlueprint

/-- Fatou transfer between different probability spaces. The Jacobian is the
density of the transported portion of the source row relative to the limit row.
Its zero extension outside the chart does not need to transport the entire source.
The conclusion gives all strict lower thresholds even if the integrals are
unbounded above. -/
theorem eventually_integral_gt_of_chart_transport {X : Type*} [MeasurableSpace X]
    {Y : ℕ → Type*} [∀ i, MeasurableSpace (Y i)] (ν : ProbabilityMeasure X)
    (μ : ∀ i, ProbabilityMeasure (Y i)) (U : ℕ → Set X) (hU : ∀ i, MeasurableSet (U i))
    (φ : ∀ i, X → Y i) (hφ : ∀ i, Measurable (φ i)) (J : ℕ → X → ℝ≥0∞)
    (hJ : ∀ i, Measurable (J i))
    (hmap : ∀ i, Measure.map (φ i) ((ν.toMeasure.restrict (U i)).withDensity (J i)) ≤
      (μ i).toMeasure) (f : X → ℝ) (w : ∀ i, Y i → ℝ)
    (hw : ∀ i, Measurable (w i)) (hi : Integrable f ν.toMeasure)
    (hwi : ∀ i, Integrable (w i) (μ i).toMeasure)
    (hfloor : ∃ b : ℝ, ∀ i y, b ≤ w i y)
    (hreg : ∀ᵐ x ∂ν.toMeasure, (∀ᶠ i in atTop, x ∈ U i) ∧
      Tendsto (fun i => J i x) atTop (𝓝 1) ∧
      Tendsto (fun i => w i (φ i x)) atTop (𝓝 (f x))) {q : ℝ} (hq : q < ∫ x, f x ∂ν) :
    ∀ᶠ i in atTop, q < ∫ y, w i y ∂(μ i) := by
  classical
  obtain ⟨b, hb⟩ := hfloor
  let B := min b (q - 1)
  have hB (i : ℕ) (y : Y i) : B ≤ w i y := (min_le_left _ _).trans (hb i y)
  have hqB : 0 < q - B := by linarith only [min_le_right b (q - 1)]
  let W (i : ℕ) (y : Y i) := ENNReal.ofReal (w i y - B)
  have hmW (i : ℕ) : Measurable (W i) := (hw i |>.sub measurable_const).ennreal_ofReal
  let V (i : ℕ) := (U i).indicator (fun x => J i x * W i (φ i x))
  have hmV (i : ℕ) : Measurable (V i) := ((hJ i).mul ((hmW i).comp (hφ i))).indicator (hU i)
  have hlim : ∀ᵐ x ∂ν.toMeasure,
      Tendsto (fun i => V i x) atTop (𝓝 (ENNReal.ofReal (f x - B))) := by
    filter_upwards [hreg] with x hx
    have ht : Tendsto (fun i => W i (φ i x)) atTop (𝓝 (ENNReal.ofReal (f x - B))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.2.2.sub_const B)
    have ht' := (ENNReal.tendsto_mul (Or.inl one_ne_zero) (Or.inr ENNReal.one_ne_top)).comp
      (hx.2.1.prodMk_nhds ht)
    rw [one_mul] at ht'
    apply ht'.congr'
    filter_upwards [hx.1] with i hi
    exact (indicator_of_mem hi (fun z => J i z * W i (φ i z))).symm
  have hbound (i : ℕ) : (∫⁻ x, V i x ∂ν) ≤ ∫⁻ y, W i y ∂(μ i) := by
    rw [show (∫⁻ x, V i x ∂ν) = ∫⁻ x in U i, J i x * W i (φ i x) ∂ν from
      lintegral_indicator (hU i) _]
    calc
      _ = ∫⁻ x, W i (φ i x) ∂(ν.toMeasure.restrict (U i)).withDensity (J i) :=
        (lintegral_withDensity_eq_lintegral_mul _ (hJ i) ((hmW i).comp (hφ i))).symm
      _ = ∫⁻ y, W i y ∂Measure.map (φ i) ((ν.toMeasure.restrict (U i)).withDensity (J i)) :=
        (lintegral_map (hmW i) (hφ i)).symm
      _ ≤ _ := lintegral_mono' (hmap i) le_rfl
  have hfloor' : ∀ᵐ x ∂ν.toMeasure, B ≤ f x :=
    hreg.mono fun x hx => le_of_tendsto_of_tendsto' tendsto_const_nhds hx.2.2 (fun i => hB i _)
  have htarget : ENNReal.ofReal ((∫ x, f x ∂ν) - B) = ∫⁻ x, ENNReal.ofReal (f x - B) ∂ν := by
    have h := ofReal_integral_eq_lintegral_ofReal (hi.sub (integrable_const B))
      (hfloor'.mono fun x hx => sub_nonneg.mpr hx)
    simpa [integral_sub hi (integrable_const B)] using h
  have hsource (i : ℕ) : ENNReal.ofReal ((∫ y, w i y ∂(μ i)) - B) = ∫⁻ y, W i y ∂(μ i) := by
    have h := ofReal_integral_eq_lintegral_ofReal ((hwi i).sub (integrable_const B))
      (Eventually.of_forall fun y => sub_nonneg.mpr (hB i y))
    simpa [W, integral_sub (hwi i) (integrable_const B)] using h
  have hm : ENNReal.ofReal (q - B) <
      liminf (fun i => ∫⁻ x, V i x ∂ν) atTop := calc
    _ < ENNReal.ofReal ((∫ x, f x ∂ν) - B) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hqB.le).mpr (sub_lt_sub_right hq B)
    _ = _ := htarget
    _ = ∫⁻ x, liminf (fun i => V i x) atTop ∂ν :=
      lintegral_congr_ae (hlim.mono fun _ h => h.liminf_eq.symm)
    _ ≤ _ := lintegral_liminf_le hmV
  filter_upwards [eventually_lt_of_lt_liminf hm] with i hi
  have h := (hi.trans_le (hbound i)).trans_eq (hsource i).symm
  exact (sub_lt_sub_iff_right B).mp ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hqB.le).mp h)

private theorem map_reweighted_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {m' : Measure Y} {φ : X → Y} (hφ : Measurable φ) (hm : m.map φ ≤ m')
    {v : Y → ℝ≥0∞} (hv : Measurable v) :
    (m.withDensity (v ∘ φ)).map φ ≤ m'.withDensity v := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [Measure.map_apply hφ hs, withDensity_apply _ (hφ hs), withDensity_apply _ hs]
  change (∫⁻ x in φ ⁻¹' s, v (φ x) ∂m) ≤ _
  rw [← setLIntegral_map hs hv hφ]
  exact lintegral_mono' (Measure.restrict_mono subset_rfl hm) le_rfl

/-- A dominated volume chart transports a partial heat row. The change from volume
Jacobian to heat-row Jacobian is the actual quotient of the two row densities. -/
theorem map_chart_heat_density_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (m' : Measure Y) {φ : X → Y} (hφ : Measurable φ)
    {U : Set X} (hU : MeasurableSet U) {J : X → ℝ≥0∞} (hJ : Measurable J)
    (hvol : ((m.restrict U).withDensity J).map φ ≤ m') {u : X → ℝ} {v : Y → ℝ}
    (hu : Measurable u) (hv : Measurable v) (hp : ∀ x, 0 < u x) :
    ((((m.withDensity (fun x => ENNReal.ofReal (u x))).restrict U).withDensity
      (fun x => J x * ENNReal.ofReal (v (φ x) / u x)))).map φ ≤
      m'.withDensity (fun y => ENNReal.ofReal (v y)) := by
  let f := fun x => ENNReal.ofReal (u x)
  let g := fun y => ENNReal.ofReal (v y)
  let H := fun x => J x * ENNReal.ofReal (v (φ x) / u x)
  have hmH : Measurable H := hJ.mul (((hv.comp hφ).div hu).ennreal_ofReal)
  have hprod : f * H = J * (g ∘ φ) := by
    funext x
    change ENNReal.ofReal (u x) * (J x * ENNReal.ofReal (v (φ x) / u x)) = J x * _
    rw [mul_left_comm, ← ENNReal.ofReal_mul (hp x).le,
      show u x * (v (φ x) / u x) = v (φ x) by field_simp [(hp x).ne']]
    rfl
  change (((m.withDensity f).restrict U).withDensity H).map φ ≤ m'.withDensity g
  rw [restrict_withDensity hU, ← withDensity_mul _ hu.ennreal_ofReal hmH, hprod,
    withDensity_mul _ hJ (hv.ennreal_ofReal.comp hφ)]
  exact map_reweighted_le hφ hvol hv.ennreal_ofReal

open Bamler

/-- The pointed Nash integral of a given volume density of the backward kernel
row at the earlier time. The metric-flow kernel fixes the integration measure. -/
def kernelNashIntegral {I : Set ℝ} (G : MetricFlow I) (n : ℕ) (s t : I) (hst : s < t)
    (p : G.Slice t) (u : G.Slice s → ℝ) : ℝ :=
  (∫ x, perelmanPotential n ((t : ℝ) - s) u x ∂G.kernelProbability s t hst.le p) - n / 2

/-- One-sided fixed-scale pointed Nash transfer through regular volume charts.
The chart Jacobians and heat densities converge pointwise on a set of full
limiting conjugate mass. Uniform upper source heat density gives the common
lower potential bound; no bound on the spatial tails of the positive potential
is required. The poles may belong to different time slices. -/
theorem eventually_kernelNashIntegral_gt_of_regular_charts
    {I : Set ℝ} {I' : ℕ → Set ℝ} (G : MetricFlow I) (F : ∀ i, MetricFlow (I' i))
    (n : ℕ) (s t : I) (hst : s < t) (p : G.Slice t)
    (s' t' : ∀ i, I' i) (hst' : ∀ i, s' i < t' i) (p' : ∀ i, (F i).Slice (t' i))
    (hscale : ∀ i, (t' i : ℝ) - s' i = (t : ℝ) - s)
    (m : Measure (G.Slice s)) (m' : ∀ i, Measure ((F i).Slice (s' i)))
    (u : G.Slice s → ℝ) (v : ∀ i, (F i).Slice (s' i) → ℝ)
    (hu : Measurable u) (hv : ∀ i, Measurable (v i)) (hupos : ∀ x, 0 < u x)
    (hvpos : ∀ i y, 0 < v i y) (hupper : ∃ L > 0, ∀ i y, v i y ≤ L)
    (hν : (G.kernelProbability s t hst.le p).toMeasure = m.withDensity (ENNReal.ofReal ∘ u))
    (hμ : ∀ i, ((F i).kernelProbability (s' i) (t' i) (hst' i).le (p' i)).toMeasure =
      (m' i).withDensity (ENNReal.ofReal ∘ v i))
    (hi : Integrable (perelmanPotential n ((t : ℝ) - s) u)
      (G.kernelProbability s t hst.le p).toMeasure)
    (hi' : ∀ i, Integrable (perelmanPotential n ((t : ℝ) - s) (v i))
      ((F i).kernelProbability (s' i) (t' i) (hst' i).le (p' i)).toMeasure)
    (U : ℕ → Set (G.Slice s)) (hU : ∀ i, MeasurableSet (U i))
    (φ : ∀ i, G.Slice s → (F i).Slice (s' i)) (hφ : ∀ i, Measurable (φ i))
    (J : ℕ → G.Slice s → ℝ≥0∞) (hJ : ∀ i, Measurable (J i))
    (hvol : ∀ i, ((m.restrict (U i)).withDensity (J i)).map (φ i) ≤ m' i)
    (R : Set (G.Slice s)) (hfull : ∀ᵐ x ∂(G.kernelProbability s t hst.le p).toMeasure, x ∈ R)
    (hreg : ∀ x ∈ R, (∀ᶠ i in atTop, x ∈ U i) ∧ Tendsto (fun i => J i x) atTop (𝓝 1) ∧
      Tendsto (fun i => v i (φ i x)) atTop (𝓝 (u x))) {q : ℝ}
    (hq : q < kernelNashIntegral G n s t hst p u) :
    ∀ᶠ i in atTop, q < kernelNashIntegral (F i) n (s' i) (t' i) (hst' i) (p' i) (v i) := by
  let τ := (t : ℝ) - s
  have hτ : 0 < τ := sub_pos.mpr hst
  let c := perelmanDensityPrefactor n τ
  have hc : 0 < c := prefactor_pos n hτ
  let H i x := J i x * ENNReal.ofReal (v i (φ i x) / u x)
  have hH (i : ℕ) : Measurable (H i) := (hJ i).mul ((((hv i).comp (hφ i)).div hu).ennreal_ofReal)
  obtain ⟨L, hL, hb⟩ := hupper
  have hf (i : ℕ) : Measurable (perelmanPotential n τ (v i)) :=
    (((hv i).div_const c).log).neg
  have hfloor (i : ℕ) (y : (F i).Slice (s' i)) :
      -Real.log (L / c) ≤ perelmanPotential n τ (v i) y := by
    apply neg_le_neg
    exact Real.log_le_log (div_pos (hvpos i y) hc) (div_le_div_of_nonneg_right (hb i y) hc.le)
  have hh := eventually_integral_gt_of_chart_transport (G.kernelProbability s t hst.le p)
    (fun i => (F i).kernelProbability (s' i) (t' i) (hst' i).le (p' i))
    U hU φ hφ H hH (fun i => by
      rw [hν, hμ i]
      exact map_chart_heat_density_le m (m' i) (hφ i) (hU i) (hJ i) (hvol i) hu (hv i) hupos)
    (perelmanPotential n τ u) (fun i => perelmanPotential n τ (v i)) hf hi hi'
    ⟨_, hfloor⟩ (hfull.mono fun x hx => by
      obtain ⟨hdom, hJac, hK⟩ := hreg x hx
      refine ⟨hdom, ?_, ?_⟩
      · have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hK.div_const (u x))
        rw [div_self (hupos x).ne', ENNReal.ofReal_one] at he
        have hmul := (ENNReal.tendsto_mul (Or.inl one_ne_zero) (Or.inl one_ne_zero)).comp
          (hJac.prodMk_nhds he)
        simpa [H, Function.comp_def] using hmul
      · exact ((hK.div_const c).log (div_pos (hupos x) hc).ne').neg)
    (q := q + n / 2) (by exact (lt_sub_iff_add_lt.mp hq))
  filter_upwards [hh] with i h
  unfold kernelNashIntegral
  rw [hscale]
  exact lt_sub_iff_add_lt.mpr h

end BryantBlueprint
