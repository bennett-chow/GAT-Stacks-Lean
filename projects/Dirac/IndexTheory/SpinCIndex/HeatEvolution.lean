import IndexTheory.SpinCIndex.HeatTimeDerivative
import IndexTheory.SpinCIndex.EnergyHeat

/-!
# Time evolution of the same constructed energy heat operator

These statements identify the differentiated series with the original heat
family, rather than defining a new family by the desired differential law.
The Hilbert basis and rates in the energy specialization come from the same
original compact resolvent. Spatial/geometric generator identification is a
separate obligation.
-/

noncomputable section

open Filter IndexTheory.SpinCIndex
open scoped NNReal Topology ContDiff

namespace HilbertBasis

variable {ι H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The original Fourier coefficient vector is bounded by the original norm. -/
theorem norm_repr_smul_basis_le (b : HilbertBasis ι ℂ H) (x : H) (j : ι) :
    ‖b.repr x j • b j‖ ≤ ‖x‖ := by
  rw [norm_smul, b.orthonormal.norm_eq_one, mul_one, b.repr_apply_apply]
  simpa only [b.orthonormal.norm_eq_one, one_mul] using norm_inner_le_norm (b j) x

/-- The zeroth jet is the already constructed Hilbert heat operator, including
at time zero where only Hilbert convergence, not absolute convergence, is used. -/
theorem spectralHeat_eq_heatSeriesJet (b : HilbertBasis ι ℂ H)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (t : ℝ≥0) (x : H) :
    b.spectralHeat rate hrate t x =
      heatSeriesJet rate (fun j => b.repr x j • b j) 0 (t : ℝ) := by
  rw [heatSeriesJet_zero]
  calc
    _ = ∑' j, ((Real.exp (-rate j * t) : ℂ) * b.repr x j) • b j :=
      (b.spectralHeat_hasSum rate hrate t x).tsum_eq.symm
    _ = _ := by
      apply tsum_congr
      intro j
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul]
      have he : -rate j * (t : ℝ) = -(t : ℝ) * rate j := by ring
      rw [he]
      rfl

variable [CompleteSpace H]

/-- At positive times the derivative of the SAME Hilbert heat family is its
convergent first rate-weighted series. The nonnegative-time extension is used
only to give a globally typed real parameter and does not affect this derivative. -/
theorem hasDerivAt_spectralHeat (b : HilbertBasis ι ℂ H)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (x : H)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j => Real.exp (-(t / 4) * rate j))) :
    HasDerivAt (fun s : ℝ => b.spectralHeat rate hrate s.toNNReal x)
      (heatSeriesJet rate (fun j => b.repr x j • b j) 1 t) t := by
  have hb (j : ι) : ‖b.repr x j • b j‖ ≤ ‖x‖ * (rate j + 1) ^ 0 := by
    simpa only [pow_zero, mul_one] using b.norm_repr_smul_basis_le x j
  have hd := hasDerivAt_heatSeriesJet rate hrate (fun j => b.repr x j • b j)
    ‖x‖ (norm_nonneg _) 0 0 hb ht hs
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with s hs'
  exact (b.spectralHeat_eq_heatSeriesJet rate hrate s.toNNReal x).trans
    (congrArg (heatSeriesJet rate (fun j => b.repr x j • b j) 0)
      (Real.coe_toNNReal s hs'.le))

/-- The constructed complex heat operator is smooth in positive real time on
every original vector, using the proved all-order time jets. -/
theorem contDiffOn_spectralHeat (b : HilbertBasis ι ℂ H)
    (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j) (x : H)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun j => Real.exp (-t * rate j))) :
    ContDiffOn ℝ ∞ (fun s : ℝ => b.spectralHeat rate hrate s.toNNReal x) (Set.Ioi 0) := by
  have hb (j : ι) : ‖b.repr x j • b j‖ ≤ ‖x‖ * (rate j + 1) ^ 0 := by
    simpa only [pow_zero, mul_one] using b.norm_repr_smul_basis_le x j
  apply (contDiffOn_heatSeries rate hrate (fun j => b.repr x j • b j)
    ‖x‖ (norm_nonneg _) 0 hb hs).congr
  intro s hs'
  exact (b.spectralHeat_eq_heatSeriesJet rate hrate s.toNNReal x).trans
    (congrArg (heatSeriesJet rate (fun j => b.repr x j • b j) 0)
      (Real.coe_toNNReal s hs'.le))

end HilbertBasis

namespace ContinuousLinearMap

variable {V H F : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Positive-time differentiation of the original compact-energy heat family.
Its rate-weighted series uses the original resolvent eigenbasis and coefficients. -/
theorem hasDerivAt_energyHeat (i : V →L[ℂ] H) (D : V →L[ℂ] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (x : H)
    {t : ℝ} (ht : 0 < t)
    (hs : Summable (fun j : EnergyEigenmode i D h =>
      Real.exp (-(t / 4) * energyEigenrate i D h j))) :
    HasDerivAt (fun s : ℝ => energyHeat i D h hc hd s.toNNReal x)
      (heatSeriesJet (energyEigenrate i D h)
        (fun j => (energyEigenbasis i D h hc hd).repr x j •
          energyEigenbasis i D h hc hd j) 1 t) t :=
  HilbertBasis.hasDerivAt_spectralHeat _ _ _ _ ht hs

/-- Smooth positive-time evolution for the same original complex energy
realization; the global geometric heat equation is not an assumption here. -/
theorem contDiffOn_energyHeat (i : V →L[ℂ] H) (D : V →L[ℂ] F)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ‖i v‖ ^ 2 + ‖D v‖ ^ 2)
    (hc : IsCompactOperator i) (hd : DenseRange i) (x : H)
    (hs : ∀ t : ℝ, 0 < t → Summable (fun j : EnergyEigenmode i D h =>
      Real.exp (-t * energyEigenrate i D h j))) :
    ContDiffOn ℝ ∞ (fun s : ℝ => energyHeat i D h hc hd s.toNNReal x) (Set.Ioi 0) :=
  HilbertBasis.contDiffOn_spectralHeat _ _ _ _ hs

end ContinuousLinearMap
