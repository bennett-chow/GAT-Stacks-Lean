import Continuation.DiracHeatKernel.HeatSeries
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Recover a vector in its original regularity space from a convergent original mode series. -/
noncomputable section
open scoped Topology
namespace HilbertBasis
variable {ι H W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A summable lifted mode series with the actual Hilbert coefficients recovers the
original vector whenever the original inclusion is faithful. -/
theorem hasSum_lifted_modes (b : HilbertBasis ι ℂ H) (i : W →L[ℂ] H)
    (hi : Function.Injective i) (mode : ι → W) (hm : ∀ j, i (mode j) = b j)
    (c : ι → ℂ) (hs : Summable (fun j => c j • mode j)) (w : W)
    (hc : ∀ j, b.repr (i w) j = c j) : HasSum (fun j => c j • mode j) w := by
  have hsum : HasSum (fun j => c j • b j) (i (∑' j, c j • mode j)) := by
    simpa only [map_smul, hm] using (hs.hasSum.mapL i)
  have hw : HasSum (fun j => c j • b j) (i w) := by
    simpa only [hc] using b.hasSum_repr (i w)
  have he : (∑' j, c j • mode j) = w := hi (hsum.unique hw)
  exact he ▸ hs.hasSum

/-- A continuous evaluation of the recovered original vector is the corresponding
convergent evaluated mode series. -/
theorem hasSum_evaluated_lifted_modes {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (b : HilbertBasis ι ℂ H) (i : W →L[ℂ] H) (hi : Function.Injective i)
    (mode : ι → W) (hm : ∀ j, i (mode j) = b j)
    (c : ι → ℂ) (hs : Summable (fun j => c j • mode j)) (w : W)
    (hc : ∀ j, b.repr (i w) j = c j) (ev : W →L[ℂ] F) :
    HasSum (fun j => c j • ev (mode j)) (ev w) := by
  have h := (hasSum_lifted_modes b i hi mode hm c hs w hc).mapL ev
  simpa only [map_smul] using h
end HilbertBasis
