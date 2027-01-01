/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.HeatPresentation

/-! # Backward heat averages in stationary soliton coordinates

For a time-independent generator, time translation preserves minimal positive solutions.
Consequently, varying the initial time of a compactly supported test function at a fixed
terminal point gives a continuous average. This is the test-function input to the
intersection-of-necks argument in Bamler–Chow–Deng–Ma–Zhang, Proposition 3.8.
-/

open Set Filter MeasureTheory Bamler
open scoped Topology ENNReal
noncomputable section
namespace BryantBlueprint

universe u v
variable {X : Type u} [TopologicalSpace X] {J : Set ℝ}
  {F : MetricFlow.{v} J} {e : SliceCoordinates X F}
  {d : J → X → X → ℝ≥0∞} {smooth : (X → ℝ) → Prop} {L : (X → ℝ) → X → ℝ}

private theorem HeatSolutionOn.translate {a b c d' h : ℝ} {φ : X → ℝ} {w : ℝ → X → ℝ}
    (hw : HeatSolutionOn smooth (fun _ => L) c d' φ w)
    (ha : a + h = c) (hb : b + h = d') :
    HeatSolutionOn smooth (fun _ => L) a b φ (fun t => w (t + h)) := by
  have hm : MapsTo (fun r : ℝ => r + h) (Icc a b) (Icc c d') := by
    intro r hr
    exact ⟨ha ▸ add_le_add_left hr.1 h, hb ▸ add_le_add_left hr.2 h⟩
  refine ⟨hw.1.comp ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
    (fun p hp => ⟨hm hp.1, mem_univ _⟩), ?_, ?_⟩
  · simpa only [ha] using hw.2.1
  intro t ht
  have ht' : t + h ∈ Ioc c d' :=
    ⟨ha ▸ add_lt_add_left ht.1 h, hb ▸ add_le_add_left ht.2 h⟩
  refine ⟨(hw.2.2 _ ht').1, fun x => ?_⟩
  have H : HasDerivWithinAt (fun r : ℝ => r + h) 1 (Icc a b) t :=
    ((hasDerivAt_id t).add_const h).hasDerivWithinAt
  simpa only [Function.comp_def, mul_one] using ((hw.2.2 _ ht').2 x).comp t H hm

private theorem IsGeometricPresentation.evolution_le_translate
    (he : IsGeometricPresentation e d smooth (fun _ => L))
    (a b c s : J) (hab : a < b) (hcs : c < s)
    (hJ : Icc (a : ℝ) b ⊆ J) (hJ' : Icc (c : ℝ) s ⊆ J)
    (h : (b : ℝ) + ((c : ℝ) - a) = s)
    {φ : X → ℝ} (hsm : smooth φ) (hK : HasCompactSupport φ) (hp : ∀ y, 0 ≤ φ y)
    (x : X) : kernelEvolutionIn e a φ b x ≤ kernelEvolutionIn e c φ s x := by
  have hw := (he.solves c s hcs hJ' φ hsm hK hp).translate (a := (a : ℝ))
    (by ring : (a : ℝ) + ((c : ℝ) - a) = c) h
  simpa only [h] using he.minimal a b hab hJ φ hsm hK hp _ hw
    (fun r _ y => kernelEvolutionIn_nonneg e c hp (r + ((c : ℝ) - a)) y)
    b (right_mem_Icc.mpr hab.le) x

/-- The heat evolution of compact nonnegative smooth tests in stationary coordinates
depends on the elapsed time. This holds on any pair of slabs in the time domain. -/
theorem IsGeometricPresentation.kernelEvolution_eq_of_sub_eq
    (he : IsGeometricPresentation e d smooth (fun _ => L))
    (a b c s : J) (hab : a < b) (hcs : c < s)
    (hJ : Icc (a : ℝ) b ⊆ J) (hJ' : Icc (c : ℝ) s ⊆ J)
    (h : (b : ℝ) - a = (s : ℝ) - c)
    {φ : X → ℝ} (hsm : smooth φ) (hK : HasCompactSupport φ) (hp : ∀ y, 0 ≤ φ y)
    (x : X) : kernelEvolutionIn e a φ b x = kernelEvolutionIn e c φ s x := by
  exact le_antisymm
    (he.evolution_le_translate a b c s hab hcs hJ hJ' (by linarith) hsm hK hp x)
    (he.evolution_le_translate c s a b hcs hab hJ' hJ (by linarith) hsm hK hp x)

section Ancient

variable {G : MetricFlow.{v} (Iio (0 : ℝ))} {coords : SliceCoordinates X G}
  {distances : Iio (0 : ℝ) → X → X → ℝ≥0∞}

/-- The probability on stationary coordinates at time `s < t` of the heat kernel
based at the physical point with fixed coordinate `x` at terminal time `t`. -/
def backwardProbabilityIn [MeasurableSpace X] [BorelSpace X] (coords : SliceCoordinates X G)
    (t : Iio (0 : ℝ)) (x : X) (s : Iio (t : ℝ)) : ProbabilityMeasure X :=
  let earlier : Iio (0 : ℝ) := ⟨s, (mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  (G.kernelProbability earlier t s.property.le (coords t x)).map
    (coords earlier).symm.toMeasurableEquiv

theorem integral_backwardProbabilityIn [MeasurableSpace X] [BorelSpace X]
    (coords : SliceCoordinates X G) (t : Iio (0 : ℝ)) (x : X)
    (s : Iio (t : ℝ)) {φ : X → ℝ} (hc : Continuous φ) :
    ∫ y, φ y ∂(backwardProbabilityIn coords t x s : Measure X) =
      kernelEvolutionIn coords
        ⟨s, (mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩ φ t x := by
  let a : Iio (0 : ℝ) := ⟨s, (mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  change ∫ y, φ y ∂((G.kernelProbability a t s.property.le (coords t x)).toMeasure.map
    (coords a).symm) = _
  rw [integral_map (coords a).symm.continuous.measurable.aemeasurable
    hc.stronglyMeasurable.aestronglyMeasurable]
  unfold kernelEvolutionIn
  rw [dite_eq_left (show (t : ℝ) ∈ Iio 0 ∧ (s : ℝ) ≤ t from ⟨t.property, le_of_lt s.property⟩)]
  rfl

/-- Continuous variation of a fixed terminal point's backward heat distribution when
evaluated on any smooth compact nonnegative test function in stationary coordinates. -/
theorem IsGeometricPresentation.continuous_integral_backwardProbabilityIn
    [MeasurableSpace X] [BorelSpace X]
    (he : IsGeometricPresentation coords distances smooth (fun _ => L))
    (t : Iio (0 : ℝ)) (x : X) {φ : X → ℝ} (hsm : smooth φ)
    (hK : HasCompactSupport φ) (hp : ∀ y, 0 ≤ φ y) (hc : Continuous φ) :
    Continuous (fun s : Iio (t : ℝ) =>
      ∫ y, φ y ∂(backwardProbabilityIn coords t x s : Measure X)) := by
  simp only [integral_backwardProbabilityIn coords t x _ hc]
  apply continuous_iff_continuousAt.mpr
  intro s₀
  have hs₀ : (s₀ : ℝ) < t := s₀.property
  have ht : (t : ℝ) < 0 := t.property
  let a : Iio (0 : ℝ) := ⟨(s₀ : ℝ) - 1, by change (s₀ : ℝ) - 1 < 0; linarith⟩
  let τ (s : Iio (t : ℝ)) := (a : ℝ) + ((t : ℝ) - s)
  have hat : a < t := by
    change (s₀ : ℝ) - 1 < t
    linarith
  have slab (u v : Iio (0 : ℝ)) : Icc (u : ℝ) v ⊆ Iio (0 : ℝ) :=
    fun _ hy => hy.2.trans_lt v.property
  have hτ : Continuous τ := continuous_const.add (continuous_const.sub continuous_subtype_val)
  have hτa (s : Iio (t : ℝ)) : (a : ℝ) < τ s := by
    dsimp [τ]
    linarith [show (s : ℝ) < t from s.property]
  have hτt : τ s₀ < t := by
    dsimp [τ, a]
    linarith
  have hnear : ∀ᶠ s in 𝓝 s₀, τ s < t := hτ.continuousAt.eventually_lt continuousAt_const hτt
  have hf : ContinuousOn (fun r : ℝ => kernelEvolutionIn coords a φ r x) (Icc (a : ℝ) t) :=
    (he.solves a t hat (slab a t) φ hsm hK hp).1.comp
      (continuous_id.prodMk continuous_const).continuousOn (fun _ hr => ⟨hr, mem_univ _⟩)
  have hcomp := (hf.continuousAt (Icc_mem_nhds (hτa s₀) hτt)).comp hτ.continuousAt
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with s hs
  let b : Iio (0 : ℝ) := ⟨τ s, hs.trans (show (t : ℝ) < 0 from t.property)⟩
  let c : Iio (0 : ℝ) := ⟨s, (mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  exact he.kernelEvolution_eq_of_sub_eq c t a b s.property (hτa s) (slab c t) (slab a b)
    (by dsimp [c, b, τ]; ring) hsm hK hp x

end Ancient
end BryantBlueprint
