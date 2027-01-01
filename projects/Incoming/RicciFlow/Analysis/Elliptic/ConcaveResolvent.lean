/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ChartDensityMix
import RicciFlow.Analysis.Elliptic.ShortRecovery
import RicciFlow.Analysis.Elliptic.RegularClock
import RicciFlow.Analysis.Elliptic.MomentModel
import RicciFlow.Analysis.Elliptic.MeanMixture

/-! # A mixture of smooth outputs is a subsolution -/

open Filter

namespace MeasureTheory

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {τ μ : Measure X}
  {n : ℕ} {C : RegularMassChart X Y n} {u v a b : X → ℝ} {h : ℝ}

/-- To compare two regular outputs, require the usual volume formula
also on their convex combination. This records the class of regular
potentials on which that formula is available. -/
structure RegularMassChart.HasVolumeClass (C : RegularMassChart X Y n)
    (τ : Measure X) (P S : Set (X → ℝ)) (m : (X → ℝ) → Measure X) : Prop where
  subset : S ⊆ P
  volume : ∀ u ∈ S, C.HasPositiveVolume τ m u
  combine : ∀ u ∈ S, ∀ v ∈ S, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
    (fun x => s * u x + t * v x) ∈ S

variable [SigmaFinite τ] {S : Set (X → ℝ)}

/-- The common measure cancels even if unrelated charts were chosen
at different points. Only the chart at a given point must be shared
by the three functions. -/
theorem SolvesExponentialStep.mixed_barrier
    (su : SolvesExponentialStep P m μ h a u) (sv : SolvesExponentialStep P m μ h b v)
    (hm : IsLocalFixedMass P m) (volume : C.HasVolumeClass τ P S m)
    (hu : u ∈ S) (hv : v ∈ S) (ha : Measurable a) (hb : Measurable b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1) :
    exponentialStep μ h (fun x => s * a x + t * b x) (fun x => s * u x + t * v x) ≤
      m (fun x => s * u x + t * v x) := by
  have pu := volume.volume u hu
  have pv := volume.volume v hv
  have pw := volume.volume _ (volume.combine u hu v hv s t hs ht st)
  have ma := ((hm.continuous u su.1).measurable.sub ha).div_const (2 * h)
  have mb := ((hm.continuous v sv.1).measurable.sub hb).div_const (2 * h)
  have lower := volume_subsolution (τ := τ) (μ := μ) pu.measurable.log pv.measurable.log ma mb
    (pu.log_law.symm.trans su.2) (pv.log_law.symm.trans sv.2) st (pu.lower pv hs ht st)
  rw [pw.log_law]
  refine le_trans (le_of_eq ?_) lower
  unfold exponentialStep
  congr 1
  funext x
  congr 2
  simp only [Pi.sub_apply]
  ring

/-- Compare with the solution at the averaged input. The averaged
outputs lie below it. The latter solution can be nonsmooth. -/
theorem SolvesExponentialStep.mixed_le [μ.IsOpenPosMeasure]
    (su : SolvesExponentialStep P m μ h a u) (sv : SolvesExponentialStep P m μ h b v)
    (hm : IsLocalFixedMass P m) (hh : 0 < h) (volume : C.HasVolumeClass τ P S m)
    (hu : u ∈ S) (hv : v ∈ S) (ha : Measurable a) (hb : Measurable b)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1) {w : X → ℝ}
    (sw : SolvesExponentialStep P m μ h (fun x => s * a x + t * b x) w) :
    (fun x => s * u x + t * v x) ≤ w :=
  hm.le_of_exponential (volume.subset (volume.combine u hu v hv s t hs ht st)) sw.1 hh
    ((measurable_const.mul ha).add (measurable_const.mul hb)) (Eventually.of_forall fun _ => le_rfl)
    (su.mixed_barrier sv hm volume hu hv ha hb hs ht st) sw.2.le

end MeasureTheory

/-! # Concavity for nonsmooth inputs via two independent short steps -/

open Filter

namespace Real

/-- A convex average preserves a common one-sided error. -/
theorem mix_error {s t a b u v ε : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1)
    (ha : a ≤ u + ε) (hb : b ≤ v + ε) :
    s * a + t * b ≤ s * u + t * v + ε := by
  have aux := add_le_add (mul_le_mul_of_nonneg_left ha hs) (mul_le_mul_of_nonneg_left hb ht)
  nlinarith only [aux, congrArg (fun x => x * ε) st]

end Real

namespace MeasureTheory.SolvesExponentialStep

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P S : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {τ μ : Measure X} [SigmaFinite τ]
  [μ.IsOpenPosMeasure] {n : ℕ} {C : RegularMassChart X Y n}
  {u v w a b : X → ℝ} {h s t : ℝ}

/-- Approximate each input separately to within ε. The averaged
regular outputs are bounded above by the actual third solution plus ε.
No solution for the averaged approximate input is required. -/
theorem mixed_le_shift
    {a' b' : X → ℝ} (su : SolvesExponentialStep P m μ h a' u)
    (sv : SolvesExponentialStep P m μ h b' v)
    (hm : IsLocalFixedMass P m) (hh : 0 < h) (volume : C.HasVolumeClass τ P S m)
    (hu : u ∈ S) (hv : v ∈ S) (ha : Measurable a') (hb : Measurable b')
    (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1)
    (sw : SolvesExponentialStep P m μ h (fun x => s * a x + t * b x) w)
    {ε : ℝ} (ea : ∀ x, |a' x - a x| ≤ ε) (eb : ∀ x, |b' x - b x| ≤ ε) :
    (fun x => s * u x + t * v x) ≤ fun x => w x + ε := by
  have up := sw.add_const hm ε
  refine hm.le_of_exponential (volume.subset (volume.combine u hu v hv s t hs ht st))
    up.1 hh ((measurable_const.mul ha).add (measurable_const.mul hb)) ?_
      (su.mixed_barrier sv hm volume hu hv ha hb hs ht st) up.2.le
  apply Eventually.of_forall
  intro x
  exact Real.mix_error hs ht st (by linarith [(abs_le.mp (ea x)).2])
    (by linarith [(abs_le.mp (eb x)).2])

/-- Concavity at one fixed positive time step. The approximating
regular solutions may be obtained at two different step lengths.
Only the restored equations are compared. -/
theorem concave_of_short
    (su : SolvesExponentialStep P m μ h a u) (sv : SolvesExponentialStep P m μ h b v)
    (hm : IsLocalFixedMass P m) (hh : 0 < h) (bd : IsBoundedClass P)
    (volume : C.HasVolumeClass τ P S m) (ha : Measurable a) (hb : Measurable b)
    (ua : HasShortSolutions P m μ h a (fun _ _ z => z ∈ S))
    (vb : HasShortSolutions P m μ h b (fun _ _ z => z ∈ S))
    (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1)
    (sw : SolvesExponentialStep P m μ h (fun x => s * a x + t * b x) w) :
    (fun x => s * u x + t * v x) ≤ w := by
  intro x
  change s * u x + t * v x ≤ w x
  by_contra! bad
  let ε := (s * u x + t * v x - w x) / 3
  have he : 0 < ε := div_pos (sub_pos.mpr bad) (by norm_num)
  obtain ⟨a', u', ca, ea, sa, _, _, _, _, _, hu⟩ := ua.recover hm bd hh he
  obtain ⟨b', v', cb, eb, sb, _, _, _, _, _, hv⟩ := vb.recover hm bd hh he
  have first : s * u' x + t * v' x ≤ w x + ε :=
    sa.mixed_le_shift sb hm hh volume hu hv ca.measurable cb.measurable hs ht st sw ea eb x
  have cu := sa.abs_sub_le su hm hh ca.measurable ha (Eventually.of_forall ea) x
  have cv := sb.abs_sub_le sv hm hh cb.measurable hb (Eventually.of_forall eb) x
  have second := Real.mix_error hs ht st
    (show u x ≤ u' x + ε by linarith [(abs_le.mp cu).1])
    (show v x ≤ v' x + ε by linarith [(abs_le.mp cv).1])
  unfold ε at first second
  linarith

end MeasureTheory.SolvesExponentialStep

/-! # Using the smooth chart law on a convex class of outputs -/

open Set Real
open scoped ContDiff ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Real

/-- Strict means are preserved by convex combinations, including
both endpoints. No uniform margin over the regular set is required. -/
theorem HasStrictMeans.combine {I Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [T2Space Y] [OpensMeasurableSpace Y] {D : I → LeviMean Y} {x : Y} {f g : Y → ℝ}
    (hf : HasStrictMeans D x f) (hg : HasStrictMeans D x g)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1) :
    HasStrictMeans D x (fun y => s * f y + t * g y) := by
  rcases ht.eq_or_lt with h | h
  · subst t
    simp only [add_zero] at st
    simpa [st] using hf
  obtain ⟨c, hc, U, hu, cf, test⟩ := hf
  have weak : HasMeanBoundAt D 0 x f :=
    ⟨U, hu, cf, fun i hi => (test i hi).mono hc.le⟩
  rw [show s = 1 - t by linarith]
  exact weak.mix_strict hg h (by linarith)

end Real

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  {n : ℕ} {D : I → LeviMean Y} {C : RegularMassChart X Y n}

/-- Smooth, strictly admissible outputs with positive chart metric.
We do not assume that their mixtures enjoy these properties. -/
def regularOutputs (C : RegularMassChart X Y n) (D : I → LeviMean Y) : Set (X → ℝ) :=
  {u | (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) ∧
    (∀ x, (C.spatialMatrix u x).PosDef) ∧
    ∃ f : Y → ℝ, Continuous f ∧ u = f ∘ C.inclusion ∧
      ∀ y ∈ range C.inclusion, HasStrictMeans D y f}

variable [T2Space Y] [OpensMeasurableSpace Y]

/-- The mean test and the chart formula both use the same weights.
The positivity assertion follows by convexity of the positive cone. -/
theorem combine_regularOutputs {u v : X → ℝ} (hu : u ∈ C.regularOutputs D)
    (hv : v ∈ C.regularOutputs D) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1) :
    (fun x => s * u x + t * v x) ∈ C.regularOutputs D := by
  obtain ⟨su, pu, f, cf, rfl, sf⟩ := hu
  obtain ⟨sv, pv, g, cg, rfl, sg⟩ := hv
  refine ⟨fun x => ?_, fun x => ?_, fun y => s * f y + t * g y,
    (continuous_const.mul cf).add (continuous_const.mul cg), rfl, fun y hy =>
      (sf y hy).combine (sg y hy) hs ht st⟩
  · exact (contDiffAt_const.mul (su x)).add (contDiffAt_const.mul (sv x))
  rw [C.spatialMatrix_mix x (su x) (sv x) st]
  apply Matrix.isStrictlyPositive_iff_posDef.mp
  exact CFC.concaveOn_log.1 (pu x).isStrictlyPositive (pv x).isStrictlyPositive hs ht st

variable [TopologicalSpace X] [MeasurableSpace X] {P : Set (X → ℝ)}
  {m : (X → ℝ) → Measure X} {τ μ : Measure X}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The existing smooth volume law applies on this entire class. -/
theorem HasMomentModel.volumes (model : C.HasMomentModel E D τ P m) :
    C.HasVolumeClass τ P (C.regularOutputs D) m := by
  refine ⟨?_, ?_, fun _ hu _ hv _ _ hs ht st => combine_regularOutputs hu hv hs ht st⟩
  · rintro _ ⟨smooth, _, f, cf, rfl, sf⟩
    exact (model.volume f cf sf smooth).1
  rintro _ ⟨smooth, pos, f, cf, rfl, sf⟩
  obtain ⟨_, _, meas, law⟩ := model.volume f cf sf smooth
  exact ⟨smooth, pos, meas, law⟩

/-- The strict solvers need regular outputs only at shortened times.
Assuming solutions for the original three inputs, we obtain their
concavity inequality without differentiating a nonsmooth potential. -/
theorem SolvesStrictInputs.concave_resolvent [CompactSpace Y] [OpensMeasurableSpace X]
    [FiniteDimensional ℝ E] [SigmaFinite τ] [μ.IsOpenPosMeasure]
    {J : Type*} {D₀ : J → LeviMean Y} {h : ℝ} {a b u v w : X → ℝ} {s t : ℝ}
    (solver : C.SolvesStrictInputs D₀ P m μ h (fun _ _ z => z ∈ C.regularOutputs D))
    (model : C.HasMomentModel E D τ P m)
    (cover : HasMomentCover E D₀ C.inclusion (fun x => C.inclusion ∘ C.chart x)
      (range C.inclusion))
    (hh : 0 < h) (ha : C.HasWeakInput D₀ a) (hb : C.HasWeakInput D₀ b)
    (su : SolvesExponentialStep P m μ h a u) (sv : SolvesExponentialStep P m μ h b v)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (st : s + t = 1)
    (sw : SolvesExponentialStep P m μ h (fun x => s * a x + t * b x) w) :
    (fun x => s * u x + t * v x) ≤ w := by
  have ci := model.inducing.continuous
  have reg {f : X → ℝ} (hf : C.HasWeakInput D₀ f) := solver.short ci model.centers cover hf
  have meas {f} (hf : C.HasWeakInput D₀ f) : Measurable f := by
    obtain ⟨g, cg, rfl, _⟩ := hf
    exact (cg.comp ci).measurable
  exact su.concave_of_short sv model.fixed hh (boundedClass_of_meanClass model.admissible)
    model.volumes (meas ha) (meas hb) (reg ha) (reg hb) hs ht st sw

end MeasureTheory.RegularMassChart
