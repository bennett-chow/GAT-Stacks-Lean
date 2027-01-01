import Continuation.DiracWeakCutoff.CoefficientPartial
import Continuation.DiracH1CutoffJets.Analysis.VectorWeakDerivative

/-! A first weak-partial product law from one actual dense smooth sequence.
All values are original Euclidean Lp classes. No second derivatives are used. -/
noncomputable section
namespace Smoothability.DiracWeakCutoff
open MeasureTheory Filter Set
open scoped ContDiff Topology
open IndexTheory.Index.FirstOrderWeakPartials
variable {d : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
local notation "E" => EuclideanSpace ℝ (Fin d)

/-- On a smooth input, the actual derivative class is exactly the sum of the two multipliers. -/
theorem coefficient_product_partial_toLp (B : E → V →L[ℝ] W)
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (i : Fin d)
    {q : E → V} (hq : ContDiff ℝ 1 q) (hqL2 : MemLp q 2 volume)
    (hdqL2 : MemLp (fun x => fderiv ℝ q x (EuclideanSpace.single i 1)) 2 volume) :
    (coefficient_product_partial_memLp B hB hBc i hq hqL2 hdqL2).toLp
      (fun x => fderiv ℝ (fun y => B y (q y)) x (EuclideanSpace.single i 1)) =
      compactCoefficientPartialLp B hB hBc i (hqL2.toLp q) +
        compactCoefficientLp B hB.continuous hBc (hdqL2.toLp
          (fun x => fderiv ℝ q x (EuclideanSpace.single i 1))) := by
  apply Lp.ext
  filter_upwards [(coefficient_product_partial_memLp B hB hBc i hq hqL2 hdqL2).coeFn_toLp,
    Lp.coeFn_add (compactCoefficientPartialLp B hB hBc i (hqL2.toLp q))
      (compactCoefficientLp B hB.continuous hBc (hdqL2.toLp _)),
    compactCoefficientPartialLp_apply_ae B hB hBc i (hqL2.toLp q),
    compactCoefficientLp_apply_ae B hB.continuous hBc (hdqL2.toLp _),
    hqL2.coeFn_toLp, hdqL2.coeFn_toLp] with x h₁ h₂ h₃ h₄ h₅ h₆
  rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, h₆]
  exact coefficient_product_partial B hB i hq x

/-- A smooth compact coefficient times an actual completed value has the genuine first weak
partial obtained from the same value and first-partial extensions. No bound on B is assumed. -/
theorem weak_partial_compact_coefficient_of_dense_extensions
    {S X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : S → X) (he : DenseRange e)
    (q : S → E → V) (hq : ∀ s, ContDiff ℝ 1 (q s))
    (hqL2 : ∀ s, MemLp (q s) 2 volume)
    (i : Fin d)
    (hdqL2 : ∀ s, MemLp (fun x => fderiv ℝ (q s) x (EuclideanSpace.single i 1)) 2 volume)
    (Q T : X →L[ℝ] Lp V 2 (volume : Measure E))
    (hQ : ∀ s, Q (e s) = (hqL2 s).toLp (q s))
    (hT : ∀ s, T (e s) = (hdqL2 s).toLp
      (fun x => fderiv ℝ (q s) x (EuclideanSpace.single i 1)))
    (B : E → V →L[ℝ] W) (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (u : X) :
    ∀ L : W →L[ℝ] ℝ, DeGiorgi.HasWeakPartialDeriv i
      (fun x => L ((compactCoefficientPartialLp B hB hBc i (Q u) +
        compactCoefficientLp B hB.continuous hBc (T u)) x))
      (fun x => L (compactCoefficientLp B hB.continuous hBc (Q u) x)) Set.univ := by
  let P := compactCoefficientLp B hB.continuous hBc
  let P' := compactCoefficientPartialLp B hB hBc i
  let v := fun s x => B x (q s x)
  have hv (s : S) : ContDiff ℝ 1 (v s) :=
    (hB.of_le (by simp) : ContDiff ℝ 1 B).clm_apply (hq s)
  have hvL2 (s : S) : MemLp (v s) 2 volume :=
    memLp_compact_coefficient_apply hB.continuous hBc (hqL2 s)
  have hdvL2 (s : S) : MemLp
      (fun x => fderiv ℝ (v s) x (EuclideanSpace.single i 1)) 2 volume :=
    coefficient_product_partial_memLp B hB hBc i (hq s) (hqL2 s) (hdqL2 s)
  have hval (s : S) : (hvL2 s).toLp (v s) = P (Q (e s)) := by
    rw [hQ]
    exact (compactCoefficientLp_toLp B hB.continuous hBc (hqL2 s)).symm
  have hder (s : S) : (hdvL2 s).toLp
      (fun x => fderiv ℝ (v s) x (EuclideanSpace.single i 1)) =
      P' (Q (e s)) + P (T (e s)) := by
    rw [hQ, hT]
    exact coefficient_product_partial_toLp B hB hBc i (hq s) (hqL2 s) (hdqL2 s)
  obtain ⟨z, hz, ht⟩ := mem_closure_iff_seq_limit.mp (he u)
  choose σ hσ using hz
  have hσlim : Tendsto (fun n => e (σ n)) atTop (𝓝 u) := by
    simpa only [hσ] using ht
  have hQlim := (Q.continuous.tendsto u).comp hσlim
  have hTlim := (T.continuous.tendsto u).comp hσlim
  apply IndexTheory.Index.VectorWeakDerivative.hasWeakPartialDeriv_of_smooth_tendsto_toLp_volume
    i (fun n => hv (σ n)) (fun n => hvL2 (σ n)) (fun n => hdvL2 (σ n))
  · have h := (P.continuous.tendsto (Q u)).comp hQlim
    simpa only [Function.comp_def, hval] using h
  · have h := ((P'.continuous.tendsto (Q u)).comp hQlim).add
      ((P.continuous.tendsto (T u)).comp hTlim)
    simpa only [Function.comp_def, hder] using h

/-- The two-term L2 product partial has the literal first product-rule representative. -/
theorem compactCoefficientProductPartialLp_apply_ae (B : E → V →L[ℝ] W)
    (hB : ContDiff ℝ ∞ B) (hBc : HasCompactSupport B) (i : Fin d)
    (U T : Lp V 2 (volume : Measure E)) :
    (compactCoefficientPartialLp B hB hBc i U +
      compactCoefficientLp B hB.continuous hBc T) =ᵐ[volume]
      fun x => (fderiv ℝ B x (EuclideanSpace.single i 1)) (U x) + B x (T x) := by
  filter_upwards [Lp.coeFn_add (compactCoefficientPartialLp B hB hBc i U)
      (compactCoefficientLp B hB.continuous hBc T),
    compactCoefficientPartialLp_apply_ae B hB hBc i U,
    compactCoefficientLp_apply_ae B hB.continuous hBc T] with x hsum hpartial hvalue
  rw [hsum, Pi.add_apply, hpartial, hvalue]

end Smoothability.DiracWeakCutoff
