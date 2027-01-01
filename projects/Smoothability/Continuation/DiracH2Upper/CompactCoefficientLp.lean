import Continuation.DiracFirstJetImage.MatrixFirstJetBound

/-! Exact continuous compact coefficient L2 multiplier lemma,
fixed IndexTheory 1e3d52bee7b706c1837b2b17510d2269b178a252,
FirstOrderWeakPartials.lean:8–29; no weak-derivative infrastructure imported. -/
noncomputable section
namespace IndexTheory.Index.FirstOrderWeakPartials
open MeasureTheory Filter Set
open scoped ContDiff Topology ENNReal
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "dirs" => (fun i : Fin d => EuclideanSpace.single i (1 : ℝ))

/-- A genuine continuous compact operator field sends every actual L2 input
into L2; its uniform bound is derived internally from compact support. -/
theorem memLp_compact_coefficient_apply
    {a : E → V →L[ℝ] W} (ha : Continuous a) (hc : HasCompactSupport a)
    {u : E → V} (hu : MemLp u 2 volume) :
    MemLp (fun x => a x (u x)) 2 volume := by
  obtain ⟨C,hC⟩ := ha.bounded_above_of_compact_support hc
  apply hu.of_le_mul
    ((ContinuousLinearMap.apply ℝ W).aestronglyMeasurable_comp₂
      hu.aestronglyMeasurable ha.aestronglyMeasurable)
  exact Eventually.of_forall fun x => ((a x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))

end IndexTheory.Index.FirstOrderWeakPartials
