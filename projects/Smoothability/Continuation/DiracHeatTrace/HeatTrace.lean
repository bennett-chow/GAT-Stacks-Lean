import Continuation.DiracHeat.Analysis.EnergyHeat
import Continuation.DiracHeatTrace.DiagonalTrace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Analytic diagonal traces of the constructed heat operators

Summability is used before claiming a heat trace. The complex diagonal series
converges absolutely in every Hilbert basis and has the spectral heat sum as
its value. The comparison with a smooth bundle-kernel diagonal integral is a
separate geometric step.
-/

noncomputable section

open scoped InnerProductSpace NNReal

namespace HilbertBasis

variable {ι κ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The complex heat diagonal series has the spectral sum as its value in
every Hilbert basis, including bases unrelated to the heat eigenbasis. -/
theorem spectralHeat_hasSum_diagonal (b : HilbertBasis ι ℂ H)
    (e : HilbertBasis κ ℂ H) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (t : ℝ≥0) (hs : Summable (fun i => Real.exp (-rate i * t))) :
    HasSum (fun j => inner ℂ (e j) (b.spectralHeat rate hrate t (e j)))
      ((∑' i, Real.exp (-rate i * t) : ℝ) : ℂ) := by
  apply b.hasSum_diagonal_boundedDiagonal e _ (fun _ => (Real.exp_pos _).le) hs

/-- The diagonal trace converges absolutely as a complex series. -/
theorem spectralHeat_summable_norm_diagonal (b : HilbertBasis ι ℂ H)
    (e : HilbertBasis κ ℂ H) (rate : ι → ℝ) (hrate : ∀ i, 0 ≤ rate i)
    (t : ℝ≥0) (hs : Summable (fun i => Real.exp (-rate i * t))) :
    Summable (fun j => ‖inner ℂ (e j) (b.spectralHeat rate hrate t (e j))‖) :=
  (b.spectralHeat_hasSum_diagonal e rate hrate t hs).summable.norm

end HilbertBasis

namespace ContinuousLinearMap

variable {κ V H F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The trace of the heat family constructed from the original complex energy
realization is the sum of the original resolvent's heat weights. -/
theorem energyHeat_hasSum_diagonal (i : V →L[ℂ] H) (D : V →L[ℂ] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i)
    (e : HilbertBasis κ ℂ H) (t : ℝ≥0)
    (hs : Summable (fun j => Real.exp (-energyEigenrate i D h j * t))) :
    HasSum (fun j => inner ℂ (e j) (energyHeat i D h hc hd t (e j)))
      ((∑' j, Real.exp (-energyEigenrate i D h j * t) : ℝ) : ℂ) :=
  HilbertBasis.spectralHeat_hasSum_diagonal _ e _ _ t hs

end ContinuousLinearMap
