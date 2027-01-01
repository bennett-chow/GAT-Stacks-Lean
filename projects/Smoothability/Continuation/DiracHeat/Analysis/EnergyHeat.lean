import Continuation.DiracHeat.Analysis.EnergyEigenbasisTail
import Continuation.DiracHeat.Analysis.SpectralHeatSemigroup

/-!
# Heat operators of the same energy realization

The Hilbert basis, rates and heat operators are all constructed from the
original inclusion and differential. Geometric H¹ data, compactness, density
and coercivity remain visible inputs. No smooth kernel or local heat expansion
is asserted in this module.
-/

noncomputable section

open scoped NNReal

namespace ContinuousLinearMap

variable {𝕜 V H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- The heat operator constructed from the actual compact energy resolvent. -/
def energyHeat (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t : ℝ≥0) : H →L[𝕜] H :=
  (energyEigenbasis i D h hc hd).spectralHeat (energyEigenrate i D h)
    (energyEigenrate_nonneg i D h hd) t

/-- Its defining coefficient law uses the same original resolvent rates. -/
theorem energyHeat_repr (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t : ℝ≥0)
    (x : H) (j : EnergyEigenmode i D h) :
    (energyEigenbasis i D h hc hd).repr (energyHeat i D h hc hd t x) j =
      (Real.exp (-energyEigenrate i D h j * t) : 𝕜) *
        (energyEigenbasis i D h hc hd).repr x j :=
  HilbertBasis.spectralHeat_repr _ _ _ _ _ _

/-- Heat evolution is the identity at the initial time on the original carrier. -/
theorem energyHeat_zero (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) :
    energyHeat i D h hc hd 0 = ContinuousLinearMap.id 𝕜 H :=
  HilbertBasis.spectralHeat_zero _ _ _

/-- The same constructed heat family obeys the semigroup law. -/
theorem energyHeat_add (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t s : ℝ≥0) :
    energyHeat i D h hc hd (t + s) =
      (energyHeat i D h hc hd t).comp (energyHeat i D h hc hd s) :=
  HilbertBasis.spectralHeat_add _ _ _ _ _

/-- The energy heat operators are contractions. -/
theorem energyHeat_norm_le (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t : ℝ≥0) :
    ‖energyHeat i D h hc hd t‖ ≤ 1 :=
  HilbertBasis.spectralHeat_norm_le _ _ _ _

/-- Strong continuity includes zero without any eigenvalue-counting hypothesis. -/
theorem energyHeat_continuous (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (x : H) :
    Continuous (fun t : ℝ≥0 => energyHeat i D h hc hd t x) :=
  HilbertBasis.spectralHeat_continuous _ _ _ _

/-- The original energy heat operators are positive over the original field. -/
theorem energyHeat_isPositive (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t : ℝ≥0) :
    (energyHeat i D h hc hd t).IsPositive :=
  HilbertBasis.spectralHeat_isPositive _ _ _ _

/-- Heat evolution commutes with the very resolvent used to construct it. -/
theorem energyHeat_commute_resolvent (i : V →L[𝕜] H) (D : V →L[𝕜] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (t : ℝ≥0) :
    Commute (energyResolvent i D h) (energyHeat i D h hc hd t) := by
  change (energyResolvent i D h).comp (energyHeat i D h hc hd t) =
    (energyHeat i D h hc hd t).comp (energyResolvent i D h)
  apply (energyEigenbasis i D h hc hd).continuousLinearMap_ext
  intro j
  simp only [comp_apply, energyHeat, HilbertBasis.spectralHeat_apply_basis,
    energyEigenbasis_apply, map_smul, smul_smul]
  rw [mul_comm]

end ContinuousLinearMap
