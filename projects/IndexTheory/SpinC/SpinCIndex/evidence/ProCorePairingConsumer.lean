import IndexTheory.SpinCIndex.SmoothEnergyCore

/-! Consequences of the already retained smooth-core contracts. These abstract
extensions do not prove the geometric Green formula or construct Sobolev spaces.
They avoid requesting the same consequences a second time from Pro. -/

noncomputable section
open RCLike ContinuousLinearMap
namespace IndexTheory.SpinCIndex.ProCorePairingConsumer

variable {𝕜 E E' V W H F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E']
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  {i : V →L[𝕜] H} {D : V →L[𝕜] F}
  {j : W →L[𝕜] F} {D' : W →L[𝕜] H}
  {f : E →ₗ[𝕜] E'} {g : E' →ₗ[𝕜] E}

/-- Density of the canonical smooth L² embedding implies density of the
form-domain inclusion. The smooth lift need not be L²-bounded. -/
theorem inclusion_denseRange (C : SmoothEnergyCore i D f g)
    (hsource : DenseRange C.sourceEmbedding) : DenseRange i := by
  apply DenseRange.of_comp (g := C.lift)
  simpa only [Function.comp_def, C.inclusion_eq] using hsource

/-- Smooth Green pairing extends to BOTH original domains by their dense
smooth lifts, retaining both target/source identifications explicitly. -/
theorem pairing_of_matched_smooth_cores
    (Cp : SmoothEnergyCore i D f g) (Cn : SmoothEnergyCore j D' g f)
    (htargetp : Cp.targetEmbedding = Cn.sourceEmbedding)
    (htargetn : Cn.targetEmbedding = Cp.sourceEmbedding) :
    ∀ u v, inner 𝕜 (D u) (j v) = inner 𝕜 (i u) (D' v) := by
  have hs : ∀ x y, inner 𝕜 (D (Cp.lift x)) (j (Cn.lift y)) =
      inner 𝕜 (i (Cp.lift x)) (D' (Cn.lift y)) := by
    intro x y
    rw [Cp.differential_eq, Cn.inclusion_eq, Cp.inclusion_eq, Cn.differential_eq,
      htargetp, htargetn]
    simpa only [Cn.sourceEmbedding.inner_map_map, Cp.sourceEmbedding.inner_map_map]
      using Cp.formal_pairing x y
  intro u v
  refine Cp.denseRange.induction_on u ?_ ?_
  · exact isClosed_eq (D.continuous.inner continuous_const) (i.continuous.inner continuous_const)
  · intro x
    refine Cn.denseRange.induction_on v ?_ ?_
    · exact isClosed_eq (continuous_const.inner j.continuous) (continuous_const.inner D'.continuous)
    · intro y
      exact hs x y

#check @inclusion_denseRange
#print axioms inclusion_denseRange
#check @pairing_of_matched_smooth_cores
#print axioms pairing_of_matched_smooth_cores

/-- The opposite inclusion is injective from the original Green pairing,
density of the first inclusion and the opposite shifted coercivity estimate.
No cokernel statement or spectral theorem is used for this consequence. -/
theorem second_inclusion_injective_of_pairing
    (hdense : DenseRange i)
    (hpair : ∀ u v, inner 𝕜 (D u) (j v) = inner 𝕜 (i u) (D' v))
    (hcoercive : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖j v‖^2 + ‖D' v‖^2) :
    Function.Injective j := by
  have hz : ∀ v, j v = 0 → v = 0 := by
    intro v hj
    have hall : ∀ w : H, inner 𝕜 w (D' v) = 0 := by
      intro w
      refine hdense.induction_on w ?_ ?_
      · exact isClosed_eq (continuous_id.inner continuous_const) continuous_const
      · intro u
        rw [← hpair, hj, inner_zero_right]
    have hDv : D' v = 0 := inner_self_eq_zero.mp (hall (D' v))
    obtain ⟨c, hc, hbound⟩ := hcoercive
    have h := hbound v
    rw [hj, hDv] at h
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at h
    have hzero : c * ‖v‖^2 = 0 := le_antisymm h (mul_nonneg hc.le (sq_nonneg _))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_left hc.ne'))
  intro u v huv
  apply sub_eq_zero.mp
  apply hz
  simp only [map_sub, huv, sub_self]

#check @second_inclusion_injective_of_pairing
#print axioms second_inclusion_injective_of_pairing

end IndexTheory.SpinCIndex.ProCorePairingConsumer
