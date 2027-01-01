import Continuation.DiracH1CutoffJets.Analysis.VectorWeakDerivative
import Mathlib.Analysis.Normed.Operator.Extend

/-! Unique extensions of actual smooth coordinate maps; the weak derivative
law follows from one dense sequence in the original domain. -/
noncomputable section
namespace Smoothability.DiracH1CutoffJets
open MeasureTheory Filter Set
open scoped ContDiff Topology

variable {S X W : Type*} [AddCommGroup S] [Module ℂ S]
  [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- The literal norm-controlled extension of the supplied smooth map. -/
def extension (e : S →ₗ[ℂ] X) (f : S →ₗ[ℂ] W) : X →L[ℂ] W :=
  f.extendOfNorm e

/-- A proved uniform bound makes the extension agree with every smooth value. -/
theorem extension_smooth (e : S →ₗ[ℂ] X) (f : S →ₗ[ℂ] W)
    (he : DenseRange e)
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, ‖f s‖ ≤ K * ‖e s‖) (s : S) :
    extension e f (e s) = f s :=
  LinearMap.extendOfNorm_eq he ⟨hb.choose, hb.choose_spec.2⟩ s

/-- The genuine smooth values uniquely characterize the bounded extension. -/
theorem extension_unique (e : S →ₗ[ℂ] X) (f : S →ₗ[ℂ] W)
    (he : DenseRange e)
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ s, ‖f s‖ ≤ K * ‖e s‖)
    (T : X →L[ℂ] W) (hT : ∀ s, T (e s) = f s) :
    T = extension e f :=
  (LinearMap.extendOfNorm_unique he hb.choose hb.choose_spec.2 T
    (by apply LinearMap.ext; intro s; exact hT s)).symm

/-- Simultaneous limits of the literal coordinate values and derivatives
identify the completed derivative by every real linear functional. -/
theorem weak_partial_of_dense_extensions
    {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F]
    (i : Fin d) (e : S →ₗ[ℂ] X) (he : DenseRange e)
    (q : S → EuclideanSpace ℝ (Fin d) → F)
    (hq : ∀ s, ContDiff ℝ 1 (q s))
    (hval : ∀ s, MemLp (q s) 2 volume)
    (hder : ∀ s, MemLp
      (fun y => fderiv ℝ (q s) y (EuclideanSpace.single i 1)) 2 volume)
    (Q T : X →L[ℂ] Lp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hQ : ∀ s, Q (e s) = (hval s).toLp (q s))
    (hT : ∀ s, T (e s) = (hder s).toLp
      (fun y => fderiv ℝ (q s) y (EuclideanSpace.single i 1)))
    (u : X) :
    ∀ L : F →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun y => L (T u y)) (fun y => L (Q u y)) Set.univ := by
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp (he u)
  choose s hs using hz
  have hslim : Tendsto (fun n => e (s n)) atTop (𝓝 u) := by
    simpa only [hs] using ht
  apply IndexTheory.Index.VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume
    i (fun n => hq (s n)) (fun n => hval (s n)) (fun n => hder (s n))
  · have h := (Q.continuous.tendsto u).comp hslim
    simpa only [Function.comp_def, hQ] using h
  · have h := (T.continuous.tendsto u).comp hslim
    simpa only [Function.comp_def, hT] using h

end Smoothability.DiracH1CutoffJets
