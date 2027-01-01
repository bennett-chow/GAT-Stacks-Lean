/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.IntegratedDissipation
import RicciFlow.Probability.Kernel.Integral

/-! # Dissipation against the original evolving family of backward probabilities -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Topology
open scoped ENNReal Topology
namespace BryantBlueprint.SphericalEnd
universe u v
variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {G : MetricFlow.{v} (Iio (0 : ℝ))} (e : SliceCoordinates X G)

/-- Exact two-step averaging for bounded measurable data in the original
stationary coordinates, with an arbitrary intermediate physical time. -/
theorem integral_backwardProbabilityIn_reproduction (r : Iio (0 : ℝ)) (q : X)
    (a b : Iio (r : ℝ)) (hab : a < b) {φ : X → ℝ} (hm : Measurable φ)
    (C : ℝ) (hC : ∀ x, ‖φ x‖ ≤ C) :
    let b' : Iio (0 : ℝ) := ⟨b,(mem_Iio.mp b.property).trans (mem_Iio.mp r.property)⟩
    (∫ x, φ x ∂(backwardProbabilityIn e r q a : Measure X)) =
      ∫ y, (∫ x, φ x ∂(backwardProbabilityIn e b' y ⟨a,hab⟩ : Measure X))
        ∂(backwardProbabilityIn e r q b : Measure X) := by
  let a' : Iio (0 : ℝ) := ⟨a,(mem_Iio.mp a.property).trans (mem_Iio.mp r.property)⟩
  let b' : Iio (0 : ℝ) := ⟨b,(mem_Iio.mp b.property).trans (mem_Iio.mp r.property)⟩
  let u := φ ∘ (e a').symm
  let K := G.kernel a' b' hab.le
  let V := fun y => ∫ z, u z ∂(K y)
  have hu : Measurable u := hm.comp (e a').symm.continuous.measurable
  have hV : StronglyMeasurable V := hu.stronglyMeasurable.integral_kernel
  have hi (y : X) : (∫ x, φ x ∂(backwardProbabilityIn e b' y ⟨a,hab⟩ : Measure X)) =
      V (e b' y) := by
    change (∫ x, φ x ∂((K (e b' y)).map (e a').symm)) = _
    rw [integral_map (e a').symm.continuous.aemeasurable hm.aestronglyMeasurable]
    rfl
  change _ = ∫ y, (∫ x, φ x ∂(backwardProbabilityIn e b' y ⟨a,hab⟩ : Measure X))
    ∂(backwardProbabilityIn e r q b : Measure X)
  simp_rw [hi]
  change (∫ x, φ x ∂((G.kernel a' r a.property.le (e r q)).map (e a').symm)) =
    ∫ y, V (e b' y) ∂((G.kernel b' r b.property.le (e r q)).map (e b').symm)
  have hm' : AEStronglyMeasurable (fun y => V (e b' y))
      ((G.kernel b' r b.property.le (e r q)).map (e b').symm) :=
    (hV.comp_measurable (e b').continuous.measurable).aestronglyMeasurable
  rw [integral_map (e a').symm.continuous.aemeasurable hm.aestronglyMeasurable,
    integral_map (e b').symm.continuous.aemeasurable hm']
  simp only [Homeomorph.apply_symm_apply]
  change (∫ z, u z ∂(G.kernel a' r a.property.le (e r q))) = ∫ y, V y ∂(G.kernel b' r _ (e r q))
  rw [← G.kernel_comp a' b' r hab.le b.property.le]
  apply Kernel.integral_comp
  rw [G.kernel_comp]
  exact Integrable.of_bound hu.aestronglyMeasurable C (Eventually.of_forall fun x => hC _)

/-- Extend the physical past-time average as an ordinary real function for
time integration. At and beyond the pole time its value is the initial value. -/
def pastTestMean (r : Iio (0 : ℝ)) (q : X) (φ : X → ℝ) (s : ℝ) : ℝ :=
  if hs : s < r then ∫ x, φ x ∂(backwardProbabilityIn e r q ⟨s,hs⟩ : Measure X) else φ q

/-- The scalar energy drop on a true physical slab dominates the spacetime
integral of every local dissipation test. Only the test requires continuity
of its time averages; the scalar averages themselves may be merely bounded. -/
theorem integral_pastTestMean_le_scalar_drop (r : Iio (0 : ℝ)) (q : X)
    (R w : X → ℝ) (hRm : Measurable R) (hwm : Measurable w)
    {B D C : ℝ} (hB : ∀ x, ‖R x‖ ≤ B) (hD : ∀ x, ‖w x‖ ≤ D) (hC : 0 ≤ C)
    (hcont : Continuous (fun s : Iio (r:ℝ) =>
       ∫ x, w x ∂(backwardProbabilityIn e r q s : Measure X)))
    (hstep : ∀ (t : Iio (0:ℝ)) (s : Iio (t:ℝ)) (x : X),
      (∫ y, R y ∂(backwardProbabilityIn e t x s : Measure X)) ≤
        R x - ((t:ℝ)-s)*w x + C*((t:ℝ)-s)^2)
    {a b : ℝ} (hab : a ≤ b) (hb : b < r) :
    (∫ s in a..b, pastTestMean e r q w s) ≤
      pastTestMean e r q R b - pastTestMean e r q R a := by
  apply integral_le_sub_of_quadratic_step hab hC _ _
  · have hsub : Icc a b ⊆ Iio (r:ℝ) := fun _ h => h.2.trans_lt hb
    have hc : Continuous (fun s : Iio (r:ℝ) => pastTestMean e r q w s) := by
      convert hcont using 1
      funext s
      exact dite_eq_left s.property
    have h : ContinuousOn (pastTestMean e r q w) (Iio (r:ℝ)) :=
      continuousOn_iff_continuous_domRestrict.mpr hc
    exact h.mono hsub
  intro U hU V hV hUV
  have hUr := hU.2.trans_lt hb
  have hVr := hV.2.trans_lt hb
  let v : Iio (0:ℝ) := ⟨V,hVr.trans r.property⟩
  let ν := (backwardProbabilityIn e r q ⟨V,hVr⟩ : Measure X)
  let P := fun x => ∫ y, R y ∂(backwardProbabilityIn e v x ⟨U,hUV⟩ : Measure X)
  let d := V-U
  have he := integral_backwardProbabilityIn_reproduction e r q ⟨U,hUr⟩ ⟨V,hVr⟩ hUV hRm B hB
  have hr : Integrable R ν := Integrable.of_bound hRm.aestronglyMeasurable B
    (Eventually.of_forall hB)
  have hw : Integrable w ν := Integrable.of_bound hwm.aestronglyMeasurable D
    (Eventually.of_forall hD)
  have hmP : AEStronglyMeasurable P ν := by
    let u : Iio (0:ℝ) := ⟨U,hUr.trans r.property⟩
    let h := (hRm.comp (e u).symm.continuous.measurable).stronglyMeasurable.integral_kernel
      (κ := G.kernel u v hUV.le)
    have h' := h.comp_measurable (e v).continuous.measurable
    apply h'.aestronglyMeasurable.congr
    filter_upwards [] with x
    change _ = ∫ y, R y ∂((G.kernel u v hUV.le (e v x)).map (e u).symm)
    rw [integral_map (e u).symm.continuous.aemeasurable hRm.aestronglyMeasurable]
    rfl
  have hP : Integrable P ν := Integrable.of_bound hmP B (Eventually.of_forall fun x => by
    simpa only [P,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const
      (μ := (backwardProbabilityIn e v x ⟨U,hUV⟩ : Measure X)) (Eventually.of_forall hB))
  have hcommon := integral_mono hP ((hr.sub (hw.const_mul d)).add (integrable_const (C*d^2)))
    (hstep v ⟨U,hUV⟩)
  change (∫ x, P x ∂ν) ≤ ∫ x, (R x - d*w x) + C*d^2 ∂ν at hcommon
  have hw' : Integrable (fun x => d*w x) ν := hw.const_mul d
  have hs' : Integrable (fun x => R x-d*w x) ν := hr.sub hw'
  rw [integral_add hs' (integrable_const _),integral_sub hr hw',integral_const_mul,integral_const,
    probReal_univ,smul_eq_mul,one_mul] at hcommon
  simp only [pastTestMean,dite_eq_left hUr,dite_eq_left hVr]
  change (∫ x, R x ∂(backwardProbabilityIn e r q ⟨U,hUr⟩ : Measure X)) = ∫ x, P x ∂ν at he
  rw [he]
  change d*(∫ x, w x ∂ν) ≤ (∫ x, R x ∂ν)-(∫ x, P x ∂ν)+C*d^2
  linarith only [hcommon]

end BryantBlueprint.SphericalEnd
