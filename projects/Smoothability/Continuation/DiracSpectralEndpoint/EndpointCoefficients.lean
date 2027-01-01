import Continuation.DiracHeat.Analysis.SpectralHeatSemigroup

/-! Exact coefficients of a genuine backward-heat endpoint in the original Hilbert space. -/
noncomputable section
open Filter Set
open scoped Topology
namespace HilbertBasis
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A genuine endpoint limit and the original initial coefficient limits determine every
backward-heat endpoint coefficient, with its exact exponential multiplier. -/
theorem backwardHeat_endpoint_repr
    (b : HilbertBasis ι ℂ H) (rate : ι → ℝ) (hrate : ∀ j, 0 ≤ rate j)
    (u v : ℝ → H) (v0 : H) (A : ι → ℂ) {T : ℝ} (hT : 0 < T)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 v0))
    (he : ∀ t ∈ Ioo 0 T, v t = b.spectralHeat rate hrate (T - t).toNNReal (u t))
    (hu : ∀ j, Tendsto (fun t => b.repr (u t) j) (𝓝[>] 0) (𝓝 (A j))) (j : ι) :
    b.repr v0 j = (Real.exp (-rate j * T) : ℂ) * A j := by
  have hleft : Tendsto (fun t => b.repr (v t) j) (𝓝[>] 0) (𝓝 (b.repr v0 j)) := by
    simp only [b.repr_apply_apply]
    exact tendsto_const_nhds.inner hv
  have hc : Continuous (fun t : ℝ =>
      (Real.exp (-rate j * (T - t).toNNReal) : ℂ)) := by fun_prop
  have hfactor : Tendsto (fun t : ℝ =>
      (Real.exp (-rate j * (T - t).toNNReal) : ℂ)) (𝓝[>] 0)
      (𝓝 (Real.exp (-rate j * T) : ℂ)) := by
    simpa only [sub_zero, Real.coe_toNNReal T hT.le] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hright := hfactor.mul (hu j)
  have heq : (fun t => b.repr (v t) j) =ᶠ[𝓝[>] 0]
      (fun t => (Real.exp (-rate j * (T - t).toNNReal) : ℂ) * b.repr (u t) j) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hT).filter_mono nhdsWithin_le_nhds] with t ht htT
    rw [he t ⟨ht, htT⟩, b.spectralHeat_repr]
    rfl
  exact tendsto_nhds_unique hleft (hright.congr' heq.symm)

end HilbertBasis
