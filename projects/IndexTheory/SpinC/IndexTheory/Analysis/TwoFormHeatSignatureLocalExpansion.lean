import IndexTheory.Analysis.TwoFormHeatSignatureLimit

/-! # The de Rham signature from a locally uniform star-trace expansion

A linear-in-time remainder for the diagonal star trace of the actual heat
kernel, uniform on a neighbourhood of every point, is uniform on the compact
manifold. It gives both the uniform bound and the pointwise limit required by
the integrated signature limit. The local expansion itself is a hypothesis.
-/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory Filter Set
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
variable (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- If near every point the diagonal star trace of the actual two-form heat
kernel differs from a continuous density by at most a constant times the time,
for times in `(0,1]` and with the constant uniform on a neighbourhood, then the
signature of the de Rham wedge pairing is the integral of that density. -/
theorem deRham_signature_eq_integral_of_local_starTrace_expansion
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hloc : ∀ c : M, ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ U, ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        |LinearMap.trace ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o p).comp
            (twoFormHeatKernel g o t ht p p)).toLinearMap - ρ p| ≤ C * t) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) =
      ∫ x, ρ x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  choose U hUo hcU C hC hbound using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => mem_iUnion.mpr ⟨x, hcU x⟩)
  let C₀ := ∑ c ∈ s, C c
  have hC₀ : ∀ c ∈ s, C c ≤ C₀ := fun c hc => Finset.single_le_sum (fun i _ => hC i) hc
  have hC₀nn : 0 ≤ C₀ := Finset.sum_nonneg fun i _ => hC i
  obtain ⟨R, hR⟩ := isCompact_univ.exists_bound_of_continuousOn hρ.continuousOn
  have huniform : ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ x : M,
      |LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp
          (twoFormHeatKernel g o t ht x x)).toLinearMap - ρ x| ≤ C₀ * t := by
    intro t ht ht1 x
    obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact (hbound c x hxc t ht ht1).trans
      (mul_le_mul_of_nonneg_right (hC₀ c hcs) ht.le)
  apply deRham_signature_eq_integral_of_tendsto_twoFormHeatKernel_starTrace g o ρ 1
    (C₀ + R) one_pos
  · intro t ht ht1 x
    have h1 := huniform t ht ht1 x
    have h2 : |ρ x| ≤ R := by
      simpa only [Real.norm_eq_abs] using hR x (mem_univ x)
    have h3 : C₀ * t ≤ C₀ := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 hC₀nn
    have h4 := abs_sub_abs_le_abs_sub
      (LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o x).comp
          (twoFormHeatKernel g o t ht x x)).toLinearMap) (ρ x)
    linarith
  · intro x
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖(if ht : 0 < t then
        LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o x).comp
            (twoFormHeatKernel g o t ht x x)).toLinearMap else 0) - ρ x‖ ≤ C₀ * t := by
      filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht
      rw [dite_eq_left ht.1, Real.norm_eq_abs]
      exact huniform t ht.1 ht.2 x
    have hzero : Tendsto (fun t : ℝ => C₀ * t) (𝓝[>] 0) (𝓝 0) := by
      have h := (tendsto_const_nhds (x := C₀) (f := 𝓝 (0 : ℝ))).mul tendsto_id
      simpa only [mul_zero, id_eq] using h.mono_left nhdsWithin_le_nhds
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hev hzero)

end IndexTheory.Analysis
