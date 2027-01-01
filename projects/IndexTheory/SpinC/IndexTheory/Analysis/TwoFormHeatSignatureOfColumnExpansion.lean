import IndexTheory.Analysis.RadialHeatStarTraceExpansion
import IndexTheory.Analysis.TwoFormHeatSignatureLocalExpansion
import IndexTheory.Geometry.SignatureCurvatureDensity4
import IndexTheory.Algebra.TwoFormCoordinates

/-! # The de Rham signature from a centre-uniform diagonal column expansion

Suppose that near every point the diagonal columns of the actual two-form heat
kernel agree with the Gaussian-normalized finite sum of the radial heat
coefficients up to `A * t`, and that the coefficients themselves are bounded by
`A` at the centre, for all input covectors of tensor fibre norm squared at most
two and with `A` uniform on a neighbourhood. Then the signature of the de Rham
wedge pairing is the integral of the intrinsic signature density.

The six basis covectors of a positive orthonormal tangent basis have tensor
fibre norm squared exactly two, so the column hypothesis applies to them. The
pointwise star-trace expansion then has a constant depending only on `A` and
the order, and the locally uniform expansion theorem finishes the proof. The
uniform column expansion is a hypothesis here.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology

namespace IndexTheory
open CurvatureCoordinates4 Analysis

/-! ### Elementary algebra -/

private theorem le_uniform_constant_mul (N : ℕ) (A : ℝ) (y : ℕ → Fin 6 → ℝ) {t X c₀ : ℝ}
    (ht : 0 ≤ t) (hc₀ : 0 ≤ c₀)
    (hX : X ≤ (∑ _i : Fin 6, A + c₀ * ∑ j ∈ Finset.Ico 3 (N + 1), |∑ i, y j i|) * t)
    (hy : ∀ j ≤ N, ∀ i, |y j i| ≤ A) :
    X ≤ (6 * A + c₀ * (N * (6 * A))) * t := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (hy 0 (Nat.zero_le N) 0)
  have h6A : 0 ≤ 6 * A := mul_nonneg (by norm_num) hA
  have hsumA : ∑ _i : Fin 6, A = 6 * A := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hτ (j : ℕ) (hj : j ∈ Finset.Ico 3 (N + 1)) : |∑ i, y j i| ≤ 6 * A := by
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    calc |∑ i, y j i| ≤ ∑ i, |y j i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 6, A := Finset.sum_le_sum fun i _ => hy j hjN i
      _ = 6 * A := hsumA
  have hcard : ∑ j ∈ Finset.Ico 3 (N + 1), |∑ i, y j i| ≤ N * (6 * A) := by
    calc ∑ j ∈ Finset.Ico 3 (N + 1), |∑ i, y j i|
        ≤ ∑ _j ∈ Finset.Ico 3 (N + 1), 6 * A := Finset.sum_le_sum hτ
      _ = ((Finset.Ico 3 (N + 1)).card : ℝ) * (6 * A) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * (6 * A) := by
        refine mul_le_mul_of_nonneg_right ?_ h6A
        rw [Nat.card_Ico]
        exact Nat.cast_le.mpr (by omega)
  refine hX.trans (mul_le_mul_of_nonneg_right ?_ ht)
  rw [hsumA]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcard hc₀)

private theorem sum_fin_two_arrow {α : Type*} [Fintype α] (f : (Fin 2 → α) → ℝ) :
    ∑ j : Fin 2 → α, f j = ∑ m : α, ∑ n : α, f ![m, n] :=
  (Equiv.sum_comp (finTwoArrowEquiv α).symm f).symm.trans (Fintype.sum_prod_type _)

private def pairDelta (p : Fin 6) (m n : Fin 4) : ℝ :=
  (if pairLeft p = m then 1 else 0) * (if pairRight p = n then 1 else 0) -
    (if pairLeft p = n then 1 else 0) * (if pairRight p = m then 1 else 0)

private theorem sum_pairDelta_mul_self (p : Fin 6) :
    ∑ m : Fin 4, ∑ n : Fin 4, pairDelta p m n * pairDelta p m n = 2 := by
  fin_cases p <;> norm_num [pairDelta, Fin.sum_univ_four, pairLeft, pairRight]

private theorem pairLeft_ne_pairRight : ∀ i : Fin 6, pairLeft i ≠ pairRight i := by decide

private theorem elementaryCovector_pair_apply_basis {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (b : Module.Basis (Fin 4) ℝ V)
    (p : Fin 6) (i j : Fin 4) :
    elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] ![b i, b j] =
      pairDelta p i j := by
  rw [elementaryCovector_apply]
  change Matrix.det !![b.cDualBasis (pairLeft p) (b i), b.cDualBasis (pairLeft p) (b j);
    b.cDualBasis (pairRight p) (b i), b.cDualBasis (pairRight p) (b j)] = _
  rw [Matrix.det_fin_two]
  change b.cDualBasis (pairLeft p) (b i) * b.cDualBasis (pairRight p) (b j) -
    b.cDualBasis (pairLeft p) (b j) * b.cDualBasis (pairRight p) (b i) = _
  simp only [b.cDualBasis_apply_self]
  rfl

private theorem sum_elementaryCovector_pair_mul_self {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (b : Module.Basis (Fin 4) ℝ V) (p : Fin 6) :
    ∑ j : Fin 2 → Fin 4,
      elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] (fun i => b (j i)) *
        elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] (fun i => b (j i)) = 2 := by
  have h (j : Fin 2 → Fin 4) :
      elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] (fun i => b (j i)) =
        pairDelta p (j 0) (j 1) := by
    have hv : (fun i => b (j i)) = ![b (j 0), b (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [hv, elementaryCovector_pair_apply_basis]
  have hsum : ∑ j : Fin 2 → Fin 4,
      elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] (fun i => b (j i)) *
        elementaryCovector b.cDualBasis ![pairLeft p, pairRight p] (fun i => b (j i)) =
      ∑ j : Fin 2 → Fin 4, pairDelta p (j 0) (j 1) * pairDelta p (j 0) (j 1) :=
    Finset.sum_congr rfl fun j _ => by rw [h j]
  rw [hsum]
  exact (sum_fin_two_arrow fun j : Fin 2 → Fin 4 =>
    pairDelta p (j 0) (j 1) * pairDelta p (j 0) (j 1)).trans (sum_pairDelta_mul_self p)

/-! ### The basis covectors of an orthonormal basis -/

section Fibre
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

omit [T2Space M] in
/- Pasted: this lemma is private in `IndexTheory.Geometry.TwoFormStarTraceBound`, in
`IndexTheory.Analysis.TwoFormHeatKernelStarTrace` and in
`IndexTheory.Analysis.RadialHeatStarTraceExpansion`. -/
private theorem fiber_inner_exterior (g : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    (twoFormMetricData g x).inner v w = 2 * metricExteriorInnerAt g x v w := by
  rw [twoFormMetricData_inner]
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g x
  erw [inner0S_identity_eq_sum g x 2 b (metricInverseInBasis_of_orthonormal g b hb)]
  change (∑ j : Fin 2 → Fin (Module.finrank ℝ (TangentSpace I x)),
    v (fun i => b (j i)) * w (fun i => b (j i))) = _
  simpa only [show (Nat.factorial 2 : ℝ) = 2 by norm_num] using
    (factorial_mul_metricExteriorInnerAt g x b hb v w).symm

omit [T2Space M] in
/-- Each of the six basis two-covectors of an orthonormal tangent basis has
tensor fibre norm squared two (its exterior norm squared is one). -/
theorem twoFormMetricData_inner_elementaryCovector_pair
    (g : SmoothRiemannianMetric I M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (p : Fin 6) :
    (twoFormMetricData g x).inner
      (elementaryCovector b.cDualBasis ![pairLeft p, pairRight p])
      (elementaryCovector b.cDualBasis ![pairLeft p, pairRight p]) = 2 := by
  have h := (factorial_mul_metricExteriorInnerAt g x b hb _ _).trans
    (sum_elementaryCovector_pair_mul_self b p)
  rw [show (Nat.factorial 2 : ℝ) = 2 by norm_num] at h
  rw [fiber_inner_exterior]
  exact h

end Fibre

/-! ### The star-trace expansion with a constant depending only on the column bound -/

section Expansion
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- **Star-trace expansion from columns on the fibre ball of radius `√2`.** If at
the point `p` the column expansion of the diagonal heat kernel through order
`N ≥ 2` holds with remainder `A * t`, and the radial coefficients are bounded by
`A` at the centre, for every input covector of tensor fibre norm squared at most
two, then the diagonal star trace is within an explicit multiple of `t` of the
signature density. The constant depends only on `A` and `N`. -/
theorem abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le_of_column_bound
    [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M) (N : ℕ) (hN : 2 ≤ N)
    (A : ℝ) (hA0 : 0 ≤ A)
    (hcol : ∀ a : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ,
      (twoFormMetricData g p).inner a a ≤ 2 →
      (∀ j ≤ N, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j a p)
          (radialHeatCoefficientSection g p j a p) ≤ A ^ 2) ∧
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (twoFormHeatKernel g o t ht p p a -
            ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j a p)
          (twoFormHeatKernel g o t ht p p a -
            ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j a p)
          ≤ (A * t) ^ 2)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    |LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o p).comp
          (twoFormHeatKernel g o t ht p p)).toLinearMap -
      metricSignatureDensity4 g o p| ≤
      (6 * A + (1 / (4 * Real.pi) ^ 2) * (N * (6 * A))) * t := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o p (by norm_num)
  have h := fun i : Fin 6 =>
    hcol (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
      (twoFormMetricData_inner_elementaryCovector_pair g p b hON i).le
  exact le_uniform_constant_mul N A _ ht.le (by positivity)
    (abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le g o p b hON hpos N hN
      (fun _ => A) (fun _ => hA0) t ht ht1 (fun i => (h i).2 t ht ht1))
    (fun j hj i => abs_metricHodgeStarTwoFormEndomorphism_apply_orthonormal_pair_le g o p b hON _
      (pairLeft_ne_pairRight i) hA0 ((h i).1 j hj))

end Expansion

end IndexTheory

/-! ### The signature theorem from the uniform column expansion -/

namespace IndexTheory.Analysis
open MeasureTheory Set DifferentialGeometry.Integral.Measure

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **The de Rham signature from a centre-uniform column expansion.** If near
every point the diagonal columns of the actual two-form heat kernel agree with
the Gaussian-normalized sum of the radial coefficients through order `N ≥ 2` up
to `A * t`, and the coefficients are bounded by `A` at the centre, for input
covectors of tensor fibre norm squared at most two and with `A` uniform on a
neighbourhood, then the signature of the de Rham wedge pairing is the integral
of the signature curvature density. -/
theorem deRham_signature_eq_integral_metricSignatureDensity4_of_uniform_column_expansion
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (N : ℕ) (hN : 2 ≤ N)
    (hloc : ∀ c : M, ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ a : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner a a ≤ 2 →
        (∀ j ≤ N, (twoFormMetricData g p).inner (radialHeatCoefficientSection g p j a p)
            (radialHeatCoefficientSection g p j a p) ≤ A ^ 2) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel g o t ht p p a -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j a p)
            (twoFormHeatKernel g o t ht p p a -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j a p)
            ≤ (A * t) ^ 2) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
        (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) =
      ∫ x, metricSignatureDensity4 g o x
        ∂riemannianVolumeMeasure (I := 𝓘(ℝ, Euclidean4)) (M := M) g := by
  refine deRham_signature_eq_integral_of_local_starTrace_expansion g o
    (metricSignatureDensity4 g o) (metricSignatureDensity4_contMDiff g o).continuous ?_
  intro c
  obtain ⟨U, hUo, hcU, A, hA0, hU⟩ := hloc c
  refine ⟨U, hUo, hcU, 6 * A + (1 / (4 * Real.pi) ^ 2) * (N * (6 * A)), by positivity, ?_⟩
  intro p hp t ht ht1
  exact abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le_of_column_bound
    g o p N hN A hA0 (hU p hp) t ht ht1

end IndexTheory.Analysis
