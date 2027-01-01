import Continuation.DiracWeakCutoff.CompactCoefficientMap
import Continuation.DiracH1GraphMollifier.FirstOrderWeakPartials

/-! The finite first-order expression on genuine L2 values and first partials. -/
noncomputable section
namespace Smoothability.DiracWeakCutoff
open MeasureTheory Filter Set
open scoped ContDiff Topology
open IndexTheory.Index FirstOrderGraphMollification FirstOrderWeakPartials
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
variable (a : Fin d → EuclideanSpace ℝ (Fin d) → V →L[ℝ] W)
  (ha : ∀ j, Continuous (a j)) (hac : ∀ j, HasCompactSupport (a j))
  (b : EuclideanSpace ℝ (Fin d) → V →L[ℝ] W)
  (hb : Continuous b) (hbc : HasCompactSupport b)

/-- The literal finite coefficient sum of the actual L2 value and first partials. -/
def firstJetLp (U : Lp V 2 (volume : Measure E))
    (Uj : Fin d → Lp V 2 (volume : Measure E)) : Lp W 2 (volume : Measure E) :=
  (∑ j, compactCoefficientLp (a j) (ha j) (hac j) (Uj j)) +
    compactCoefficientLp b hb hbc U

/-- The L2 coefficient sum has the expected representative almost everywhere. -/
theorem firstJetLp_apply_ae (U : Lp V 2 (volume : Measure E))
    (Uj : Fin d → Lp V 2 (volume : Measure E)) :
    firstJetLp a ha hac b hb hbc U Uj =ᵐ[volume]
      fun x => (∑ j, a j x (Uj j x)) + b x (U x) := by
  have hj : ∀ᵐ x ∂volume, ∀ j,
      compactCoefficientLp (a j) (ha j) (hac j) (Uj j) x = a j x (Uj j x) :=
    ae_all_iff.mpr (fun j => compactCoefficientLp_apply_ae (a j) (ha j) (hac j) (Uj j))
  filter_upwards [Lp.coeFn_add
    (∑ j, compactCoefficientLp (a j) (ha j) (hac j) (Uj j))
    (compactCoefficientLp b hb hbc U),
    Lp.coeFn_finsetSum Finset.univ
      (fun j => compactCoefficientLp (a j) (ha j) (hac j) (Uj j)),
    hj, compactCoefficientLp_apply_ae b hb hbc U] with x hsum hjSum hpart hzero
  change ((∑ j, compactCoefficientLp (a j) (ha j) (hac j) (Uj j)) +
    compactCoefficientLp b hb hbc U) x = _
  simp only [hsum, Pi.add_apply, hjSum, Finset.sum_apply, hpart, hzero]

/-- Every continuous family of actual L2 values and partials gives a continuous
family of the same finite first-order expressions. -/
theorem continuous_firstJetLp {X : Type*} [TopologicalSpace X]
    (U : X → Lp V 2 (volume : Measure E))
    (Uj : Fin d → X → Lp V 2 (volume : Measure E))
    (hU : Continuous U) (hUj : ∀ j, Continuous (Uj j)) :
    Continuous (fun x => firstJetLp a ha hac b hb hbc (U x) (fun j => Uj j x)) :=
  (continuous_finsetSum Finset.univ (fun j _ =>
    (compactCoefficientLp (a j) (ha j) (hac j)).continuous.comp (hUj j))).add
      ((compactCoefficientLp b hb hbc).continuous.comp hU)

include ha hac hb hbc in
/-- The corresponding literal first-order expression is square integrable
whenever its value and all directional derivatives are square integrable. -/
theorem memLp_firstOrder_of_partials {f : E → V} (hf : MemLp f 2 volume)
    (hfj : ∀ j, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) 2 volume) :
    MemLp (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
      a b (fun j => EuclideanSpace.single j 1) f) 2 volume :=
  (memLp_finsetSum _ (fun j _ => memLp_compact_coefficient_apply (ha j) (hac j)
    (hfj j))).add (memLp_compact_coefficient_apply hb hbc hf)

/-- Genuine smooth directional data recover the original classical operator class. -/
theorem firstJetLp_toLp {f : E → V} (hf : MemLp f 2 volume)
    (hfj : ∀ j, MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) 2 volume) :
    firstJetLp a ha hac b hb hbc (hf.toLp f)
      (fun j => (hfj j).toLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1))) =
        (memLp_firstOrder_of_partials a ha hac b hb hbc hf hfj).toLp
          (IndexTheory.Index.FirstOrderGraphMollification.firstOrder
            a b (fun j => EuclideanSpace.single j 1) f) := by
  apply Lp.ext
  have hj : ∀ᵐ x ∂volume, ∀ j,
      (hfj j).toLp (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x =
        fderiv ℝ f x (EuclideanSpace.single j 1) :=
    ae_all_iff.mpr (fun j => (hfj j).coeFn_toLp)
  filter_upwards [firstJetLp_apply_ae a ha hac b hb hbc (hf.toLp f)
    (fun j => (hfj j).toLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1))),
    hf.coeFn_toLp, hj, (memLp_firstOrder_of_partials a ha hac b hb hbc hf hfj).coeFn_toLp]
      with x he hv hd hp
  rw [he, hp]
  simp only [IndexTheory.Index.FirstOrderGraphMollification.firstOrder, hv, hd]

/-- The actual L2 expression satisfies the original distributional equation
when its inputs are genuine first weak partials. -/
theorem firstJetLp_weakEquation [FiniteDimensional ℝ V] [CompleteSpace W]
    (haSmooth : ∀ j, ContDiff ℝ ∞ (a j))
    (U : Lp V 2 (volume : Measure E)) (Uj : Fin d → Lp V 2 (volume : Measure E))
    (hweak : ∀ j, ∀ L : V →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv j
      (fun x => L (Uj j x)) (fun x => L (U x)) Set.univ) :
    IndexTheory.Index.FirstOrderGraphMollification.WeakEquation
      volume a b (fun j => EuclideanSpace.single j 1) U
      (firstJetLp a ha hac b hb hbc U Uj) := by
  intro φ hφ hc
  calc
    (∫ x, φ x • firstJetLp a ha hac b hb hbc U Uj x) =
        ∫ x, φ x • ((∑ j, a j x (Uj j x)) + b x (U x)) := by
      apply integral_congr_ae
      filter_upwards [firstJetLp_apply_ae a ha hac b hb hbc U Uj] with x hx
      rw [hx]
    _ = _ := weakEquation_first_partials U Uj hweak haSmooth hb φ hφ hc

end Smoothability.DiracWeakCutoff
