import DifferentialGeometry.Tensor.Exterior.Defs
import DifferentialGeometry.Topology.Manifold.Orientation
import DifferentialGeometry.Tensor.Alternating.Orientation

/-! # The orientation determined by a nonvanishing top form -/

open Bundle Manifold Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DifferentialGeometry.DifferentialForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

private def chartForm (α : DifferentialForm I M n) (p x : M) :
    E [⋀^Fin n]→L[ℝ] ℝ :=
  (trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin n) E (TangentSpace I)
      ℝ (Bundle.Trivial M ℝ)) p ⟨x, α x⟩).2

omit [FiniteDimensional ℝ E] in
private theorem chartForm_ne_zero (α : DifferentialForm I M n)
    (hα : ∀ x, α x ≠ 0) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    (chartForm α p x).toAlternatingMap ≠ 0 := by
  rw [chartForm, continuousAlternatingMap_trivializationAt_apply]
  let e := (trivializationAt E (TangentSpace I) p).linearEquivAt ℝ x hx
  have he : (α x).toAlternatingMap.compLinearMap e.symm.toLinearMap ≠ 0 := by
    apply mt ((α x).toAlternatingMap.compLinearEquiv_eq_zero_iff e.symm).mp
    exact fun h => hα x (ContinuousAlternatingMap.toAlternatingMap_injective h)
  have heq : ((α x).compContinuousLinearMap
      ((trivializationAt E (TangentSpace I) p).symmL ℝ x)).toAlternatingMap =
      (α x).toAlternatingMap.compLinearMap e.symm.toLinearMap := by
    apply AlternatingMap.ext
    intro v
    change α x (fun i => (trivializationAt E (TangentSpace I) p).symmL ℝ x (v i)) =
      α x (fun i => e.symm (v i))
    congr 1
    funext i
    rw [Trivialization.symmL_apply _ hx]
    exact (Trivialization.linearEquivAt_symm_apply (R := ℝ) _ x hx (v i)).symm
  rwa [heq]

omit [FiniteDimensional ℝ E] in
private theorem chartForm_ray (α : DifferentialForm I M n)
    (hα : ∀ x, α x ≠ 0) (p x : M)
    (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet) :
    Orientation.map (Fin n) (tangentChartEquiv I M p x hx)
        (rayOfNeZero ℝ (α x).toAlternatingMap
          (fun h => hα x (ContinuousAlternatingMap.toAlternatingMap_injective h))) =
      rayOfNeZero ℝ (chartForm α p x).toAlternatingMap (chartForm_ne_zero α hα p x hx) := by
  rw [Orientation.map_apply]
  congr 1
  apply AlternatingMap.ext
  intro v
  rw [chartForm, continuousAlternatingMap_trivializationAt_apply]
  change α x (fun i => (tangentChartEquiv I M p x hx).symm (v i)) =
    α x (fun i => (trivializationAt E (TangentSpace I) p).symmL ℝ x (v i))
  congr 1
  funext i
  rw [Trivialization.symmL_apply _ hx]
  exact Trivialization.linearEquivAt_symm_apply (R := ℝ) _ x hx (v i)

omit [FiniteDimensional ℝ E] in
private theorem chartForm_coefficient_continuousAt (α : DifferentialForm I M n)
    (p x : M) (hx : x ∈ (trivializationAt E (TangentSpace I) p).baseSet)
    (b : Basis (Fin n) ℝ E) : ContinuousAt (fun y => chartForm α p y b) x := by
  let A := trivializationAt (E [⋀^Fin n]→L[ℝ] ℝ)
    (Bundle.continuousAlternatingMap ℝ (Fin n) E (TangentSpace I)
      ℝ (Bundle.Trivial M ℝ)) p
  have hxA : x ∈ A.baseSet := ⟨hx, mem_univ x⟩
  have hs := (A.contMDiffAt_section_iff hxA).mp (α.contMDiff x)
  exact (ContinuousAlternatingMap.apply ℝ E ℝ b).continuous.continuousAt.comp hs.continuousAt

/-- A nowhere-zero smooth top form determines an orientation. The chart
compatibility follows from continuity and nonvanishing, without an orientation
or a choice of metric supplied as input. -/
def orientation (α : DifferentialForm I M n) (hdim : finrank ℝ E = n)
    (hα : ∀ x, α x ≠ 0) : ManifoldOrientation I M n where
  dimension_eq := hdim
  orientation x := rayOfNeZero ℝ (α x).toAlternatingMap
    (fun h => hα x (ContinuousAlternatingMap.toAlternatingMap_injective h))
  locally_constant p x hx := by
    let b := finBasisOfFinrankEq ℝ E hdim
    let c : M → ℝ := fun y => chartForm α p y b
    have hc : ContinuousAt c x := chartForm_coefficient_continuousAt α p x hx b
    have hcx : c x ≠ 0 :=
      ((chartForm α p x).toAlternatingMap.map_basis_ne_zero_iff b).mpr
        (chartForm_ne_zero α hα p x hx)
    have hpos : ∀ᶠ y in 𝓝 x, 0 < c y / c x :=
      (hc.div_const (c x)) (isOpen_Ioi.mem_nhds (by simp [hcx]))
    let t := trivializationAt E (TangentSpace I) p
    obtain ⟨U, hUsub, hUopen, hxU⟩ := mem_nhds_iff.mp
      (Filter.inter_mem (t.open_baseSet.mem_nhds hx) hpos)
    refine ⟨U, hUopen, hxU, fun y hy => (hUsub hy).1, ?_⟩
    intro y hy
    rw [chartForm_ray α hα p y (hUsub hy).1, chartForm_ray α hα p x hx]
    apply (ray_eq_iff _ _).mpr
    have heq : (chartForm α p y).toAlternatingMap =
        (c y / c x) • (chartForm α p x).toAlternatingMap := by
      rw [(chartForm α p y).toAlternatingMap.eq_smul_basis_det b,
        (chartForm α p x).toAlternatingMap.eq_smul_basis_det b, smul_smul]
      change c y • b.det = (c y / c x * c x) • b.det
      rw [div_mul_cancel₀ _ hcx]
    rw [heq]
    exact SameRay.sameRay_pos_smul_left _ (hUsub hy).2

@[simp]
theorem orientation_orientation (α : DifferentialForm I M n) (hdim : finrank ℝ E = n)
    (hα : ∀ x, α x ≠ 0) (x : M) :
    (α.orientation hdim hα).orientation x =
      rayOfNeZero ℝ (α x).toAlternatingMap
        (fun h => hα x (ContinuousAlternatingMap.toAlternatingMap_injective h)) := rfl

/-- Positivity on a basis characterizes the orientation defined by the form. -/
theorem basis_orientation_eq_iff (α : DifferentialForm I M n) (hdim : finrank ℝ E = n)
    (hα : ∀ x, α x ≠ 0) (x : M) (b : Basis (Fin n) ℝ (TangentSpace I x)) :
    b.orientation = (α.orientation hdim hα).orientation x ↔ 0 < α x b := by
  classical
  rw [Basis.orientation, orientation_orientation, ray_eq_iff]
  constructor
  · intro h
    obtain ⟨c, hc, he⟩ := h.symm.exists_pos_right
      (fun hz => hα x (ContinuousAlternatingMap.toAlternatingMap_injective hz)) b.det_ne_zero
    have hv := congrArg (fun a : TangentSpace I x [⋀^Fin n]→ₗ[ℝ] ℝ => a b) he
    change α x b = c * b.det b at hv
    rw [b.det_self, mul_one] at hv
    exact hv ▸ hc
  · intro h
    rw [(α x).toAlternatingMap.eq_smul_basis_det b]
    exact SameRay.sameRay_pos_smul_right _ h

end DifferentialGeometry.DifferentialForm
