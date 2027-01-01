import IndexTheory.Geometry.RadialHeatSignatureDensity
import IndexTheory.Geometry.RadialHeatCoefficient
import IndexTheory.Geometry.RadialHeatFirstTraceIntegral
import IndexTheory.Geometry.TwoFormStarTraceBound
import IndexTheory.Analysis.TwoFormHeatKernel
import IndexTheory.Geometry.MetricFormPairing
import IndexTheory.Geometry.MetricHodgeStarEndomorphism

/-! # From the diagonal column expansion to the pointwise star-trace expansion

At a point `p` of a compact oriented Riemannian four-manifold, suppose that the
diagonal value of the actual two-form heat kernel applied to each fixed input
covector agrees with the Gaussian-normalized finite sum of the radial heat
coefficients up to an error of size `A * t` for the tensor fibre metric. Then
the star trace of the diagonal heat kernel differs from the intrinsic signature
density by at most `C * t`, and in particular tends to it as `t → 0⁺`.

The column expansion is a hypothesis here. The algebra uses the three
coefficient identities already proved: the star has zero trace, the first
coefficient has zero star trace at the centre, and the second coefficient gives
the signature density.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators RealInnerProductSpace Topology

namespace IndexTheory
open CurvatureCoordinates4 Analysis

/-! ### Elementary real and linear algebra -/

private theorem gaussian_rpow_eq {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t) ^ (-(4 : ℝ) / 2) = ((4 * Real.pi * t) ^ 2)⁻¹ := by
  have hpos : 0 ≤ 4 * Real.pi * t := by positivity
  rw [show (-(4 : ℝ) / 2) = -(2 : ℝ) by norm_num, Real.rpow_neg hpos, Real.rpow_two]

private theorem gaussian_inv_mul {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ 2 * x) = (1 / (4 * Real.pi) ^ 2) * x := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht.ne'
  rw [mul_pow, mul_inv, one_div, mul_assoc, inv_mul_cancel_left₀ ht2]

private theorem abs_gaussian_coefficient_tail_le (N : ℕ) (hN : 2 ≤ N) (τ : ℕ → ℝ)
    (h0 : τ 0 = 0) (h1 : τ 1 = 0) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    |((4 * Real.pi * t) ^ 2)⁻¹ * ∑ j ∈ Finset.range (N + 1), t ^ j * τ j -
        (1 / (4 * Real.pi) ^ 2) * τ 2| ≤
      ((1 / (4 * Real.pi) ^ 2) * ∑ j ∈ Finset.Ico 3 (N + 1), |τ j|) * t := by
  have hc : (0 : ℝ) < 1 / (4 * Real.pi) ^ 2 := by positivity
  have h3 : ∑ j ∈ Finset.range 3, t ^ j * τ j = t ^ 2 * τ 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
    ring
  have hsplit : ∑ j ∈ Finset.range (N + 1), t ^ j * τ j =
      t ^ 2 * τ 2 + ∑ j ∈ Finset.Ico 3 (N + 1), t ^ j * τ j := by
    rw [← Finset.sum_range_add_sum_Ico (fun j => t ^ j * τ j) (by omega : 3 ≤ N + 1), h3]
  have hterm (j : ℕ) (hj : j ∈ Finset.Ico 3 (N + 1)) :
      |((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ j * τ j)| ≤ (1 / (4 * Real.pi) ^ 2) * |τ j| * t := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hj).1
    have hk : t ^ (k + 1) ≤ t := pow_le_of_le_one ht.le ht1 (Nat.succ_ne_zero k)
    have hk0 : 0 ≤ t ^ (k + 1) := pow_nonneg ht.le _
    have he : ((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ (3 + k) * τ (3 + k)) =
        (1 / (4 * Real.pi) ^ 2) * τ (3 + k) * t ^ (k + 1) := by
      rw [show t ^ (3 + k) * τ (3 + k) = t ^ 2 * (τ (3 + k) * t ^ (k + 1)) by ring,
        gaussian_inv_mul ht]
      ring
    rw [he, abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_pos hc]
    exact mul_le_mul_of_nonneg_left hk (mul_nonneg hc.le (abs_nonneg _))
  have hmain : ((4 * Real.pi * t) ^ 2)⁻¹ * ∑ j ∈ Finset.range (N + 1), t ^ j * τ j -
      (1 / (4 * Real.pi) ^ 2) * τ 2 =
      ∑ j ∈ Finset.Ico 3 (N + 1), ((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ j * τ j) := by
    rw [hsplit, mul_add, gaussian_inv_mul ht, Finset.mul_sum]
    ring
  rw [hmain]
  calc |∑ j ∈ Finset.Ico 3 (N + 1), ((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ j * τ j)|
      ≤ ∑ j ∈ Finset.Ico 3 (N + 1), |((4 * Real.pi * t) ^ 2)⁻¹ * (t ^ j * τ j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.Ico 3 (N + 1), (1 / (4 * Real.pi) ^ 2) * |τ j| * t :=
        Finset.sum_le_sum hterm
    _ = ((1 / (4 * Real.pi) ^ 2) * ∑ j ∈ Finset.Ico 3 (N + 1), |τ j|) * t := by
        rw [Finset.mul_sum, Finset.sum_mul]

private theorem abs_sub_le_of_gaussian_split {ι : Type*} [Fintype ι] (N : ℕ) (hN : 2 ≤ N)
    (τ : ℕ → ℝ) (h0 : τ 0 = 0) (h1 : τ 1 = 0) (ρ A : ι → ℝ) {t c T D : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hc : c = ((4 * Real.pi * t) ^ 2)⁻¹)
    (hT : T = ∑ i, ρ i + c * ∑ j ∈ Finset.range (N + 1), t ^ j * τ j)
    (hD : (1 / (4 * Real.pi) ^ 2) * τ 2 = D) (hρ : ∀ i, |ρ i| ≤ A i * t) :
    |T - D| ≤
      (∑ i, A i + (1 / (4 * Real.pi) ^ 2) * ∑ j ∈ Finset.Ico 3 (N + 1), |τ j|) * t := by
  subst hc hT hD
  have htail := abs_gaussian_coefficient_tail_le N hN τ h0 h1 ht ht1
  have hsum : |∑ i, ρ i| ≤ (∑ i, A i) * t := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hρ i)
  rw [add_sub_assoc, add_mul]
  exact (abs_add_le _ _).trans (add_le_add hsum htail)

private theorem sum_functional_split {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]
    (L : ι → V →ₗ[ℝ] ℝ) (k : ι → V) (u : ℕ → ι → V) (c t : ℝ) (s : Finset ℕ) :
    ∑ i, L i (k i) = ∑ i, L i (k i - c • ∑ j ∈ s, t ^ j • u j i) +
      c * ∑ j ∈ s, t ^ j * ∑ i, L i (u j i) := by
  have h (i : ι) : L i (k i) = L i (k i - c • ∑ j ∈ s, t ^ j • u j i) +
      c * ∑ j ∈ s, t ^ j * L i (u j i) := by
    simp only [_root_.map_sub, _root_.map_smul, _root_.map_sum, smul_eq_mul]
    ring
  calc ∑ i, L i (k i) = ∑ i, (L i (k i - c • ∑ j ∈ s, t ^ j • u j i) +
        c * ∑ j ∈ s, t ^ j * L i (u j i)) := Finset.sum_congr rfl (fun i _ => h i)
    _ = ∑ i, L i (k i - c • ∑ j ∈ s, t ^ j • u j i) +
        c * ∑ i, ∑ j ∈ s, t ^ j * L i (u j i) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

private theorem abs_functional_remainder_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] ℝ) (k : V) (w : ℕ → V) (s : Finset ℕ) (c t : ℝ) {δ : ℝ}
    (h : |L (k - c • ∑ j ∈ s, t ^ j • w j)| ≤ δ) :
    |L k - c * ∑ j ∈ s, t ^ j * L (w j)| ≤ δ := by
  have e : L (k - c • ∑ j ∈ s, t ^ j • w j) = L k - c * ∑ j ∈ s, t ^ j * L (w j) := by
    simp only [_root_.map_sub, _root_.map_smul, _root_.map_sum, smul_eq_mul]
  rw [← e]
  exact h

private theorem abs_sum_sub_le_of_columns {ι : Type*} [Fintype ι] (N : ℕ) (hN : 2 ≤ N)
    (x : ι → ℝ) (y : ℕ → ι → ℝ) (A : ι → ℝ) {t c T D : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hc : c = ((4 * Real.pi * t) ^ 2)⁻¹) (hT : T = ∑ i, x i)
    (hx : ∀ i, |x i - c * ∑ j ∈ Finset.range (N + 1), t ^ j * y j i| ≤ A i * t)
    (h0 : ∑ i, y 0 i = 0) (h1 : ∑ i, y 1 i = 0)
    (hD : (1 / (4 * Real.pi) ^ 2) * ∑ i, y 2 i = D) :
    |T - D| ≤ (∑ i, A i + (1 / (4 * Real.pi) ^ 2) *
      ∑ j ∈ Finset.Ico 3 (N + 1), |∑ i, y j i|) * t := by
  refine abs_sub_le_of_gaussian_split N hN (fun j => ∑ i, y j i) h0 h1
    (fun i => x i - c * ∑ j ∈ Finset.range (N + 1), t ^ j * y j i) A ht ht1 hc ?_ hD hx
  have hswap : ∑ i, ∑ j ∈ Finset.range (N + 1), t ^ j * y j i =
      ∑ j ∈ Finset.range (N + 1), t ^ j * ∑ i, y j i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [hT, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap, sub_add_cancel]

private theorem pairLeft_ne_pairRight : ∀ i : Fin 6, pairLeft i ≠ pairRight i := by decide

private theorem trace_twoForm_eq_sum {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : Module.Basis (Fin 4) ℝ V)
    (A : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] V [⋀^Fin 2]→L[ℝ] ℝ) :
    LinearMap.trace ℝ _ A = ∑ i : Fin 6,
      A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
        ![b (pairLeft i), b (pairRight i)] := by
  let : FiniteDimensional ℝ (V [⋀^Fin 2]→L[ℝ] ℝ) :=
    (elementaryCovectorBasis (k := 2) b).finiteDimensional_of_finite
  let ev (i : Fin 6) : (V [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun a => a ![b (pairLeft i), b (pairRight i)]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heq : A = ∑ i : Fin 6, (ev i).smulRight
      (A (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) := by
    apply LinearMap.ext
    intro a
    have h := congrArg A (twoFormOfCoordinates_coordinates b a)
    simpa only [twoFormOfCoordinates, _root_.map_sum, _root_.map_smul,
      LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.coe_mk, AddHom.coe_mk, ev,
      twoFormCoordinates] using h.symm
  have ht := congrArg (LinearMap.trace ℝ (V [⋀^Fin 2]→L[ℝ] ℝ)) heq
  simp only [_root_.map_sum, LinearMap.trace_smulRight] at ht
  exact ht

/-! ### The star endomorphism in one fibre -/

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
/- Pasted: this lemma is private in `IndexTheory.Geometry.TwoFormStarTraceBound` and in
`IndexTheory.Analysis.TwoFormHeatKernelStarTrace`. -/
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

/-- The metric star endomorphism of two-forms has zero trace in every fibre. -/
theorem metricHodgeStarTwoFormEndomorphism_trace_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M) :
    LinearMap.trace ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      (metricHodgeStarTwoFormEndomorphism g o x).toLinearMap = 0 := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  exact (LinearMap.trace_conj'
    (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap
    (exteriorPower.musicalEquiv 2).toLinearEquiv).trans (metric_hodgeStar_trace_eq_zero g o x)

omit [T2Space M] in
/-- In an orthonormal tangent basis, the value of a two-covector on a pair of
distinct basis vectors is bounded by its exterior norm. -/
theorem sq_apply_orthonormal_pair_le_metricExteriorInnerAt
    (g : SmoothRiemannianMetric I M) (x : M) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (α : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {l r : ι} (hlr : l ≠ r) :
    (α ![b l, b r]) ^ 2 ≤ metricExteriorInnerAt g x α α := by
  have h := factorial_mul_metricExteriorInnerAt g x b hb α α
  have hne : (![l, r] : Fin 2 → ι) ≠ ![r, l] := fun h => hlr (congrFun h 0)
  have e1 : α (fun i => b ((![l, r] : Fin 2 → ι) i)) = α ![b l, b r] := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have e2 : α (fun i => b ((![r, l] : Fin 2 → ι) i)) = α ![b r, b l] := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have hskew : α ![b r, b l] = -α ![b l, b r] := by
    have hs := α.map_swap (v := ![b l, b r]) (i := (0 : Fin 2)) (j := 1) (by decide)
    have hv : (![b l, b r] ∘ Equiv.swap 0 1) = ![b r, b l] := by
      funext a
      fin_cases a <;> rfl
    rw [hv] at hs
    exact hs
  have hsum := Finset.add_le_sum (s := Finset.univ)
    (f := fun j : Fin 2 → ι => α (fun i => b (j i)) * α (fun i => b (j i)))
    (fun j _ => mul_self_nonneg _) (Finset.mem_univ ![l, r]) (Finset.mem_univ ![r, l]) hne
  rw [← h] at hsum
  have hsum' : α ![b l, b r] * α ![b l, b r] + α ![b r, b l] * α ![b r, b l] ≤
      (Nat.factorial 2 : ℝ) * metricExteriorInnerAt g x α α := by
    rw [← e1, ← e2]
    exact hsum
  rw [hskew, show (Nat.factorial 2 : ℝ) = 2 by norm_num] at hsum'
  nlinarith [hsum']

/-- If a two-covector is small for the tensor fibre metric, then its metric
star takes small values on pairs of distinct orthonormal basis vectors. -/
theorem abs_metricHodgeStarTwoFormEndomorphism_apply_orthonormal_pair_le
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (R : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) {l r : ι} (hlr : l ≠ r) {δ : ℝ} (hδ : 0 ≤ δ)
    (hR : (twoFormMetricData g x).inner R R ≤ δ ^ 2) :
    |metricHodgeStarTwoFormEndomorphism g o x R ![b l, b r]| ≤ δ := by
  refine abs_le_of_sq_le_sq ?_ hδ
  have h1 := (sq_apply_orthonormal_pair_le_metricExteriorInnerAt g x b hb
    (metricHodgeStarTwoFormEndomorphism g o x R) hlr).trans_eq
    (metricExteriorInnerAt_hodgeStarTwoFormEndomorphism g o x R R)
  have h2 := fiber_inner_exterior g x R R
  have h3 := metricExteriorInnerAt_self_nonneg g x R
  linarith

private def starEvalLinear (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
  { toFun := fun α => metricHodgeStarTwoFormEndomorphism g o x α v
    map_add' := by intro α β; simp only [_root_.map_add, ContinuousAlternatingMap.add_apply]
    map_smul' := by
      intro r α; simp only [_root_.map_smul, ContinuousAlternatingMap.smul_apply]; rfl }

/-- If a fibre element differs from a scaled finite sum `c • ∑ t ^ j • w j` by a
small amount for the tensor fibre metric, then the star-evaluations on a pair of
distinct orthonormal basis vectors differ by at most the same amount. -/
theorem abs_metricHodgeStarTwoFormEndomorphism_apply_sub_scaled_sum_le
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (x : M)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (k : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (w : ℕ → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (s : Finset ℕ) (c t : ℝ) {l r : ι} (hlr : l ≠ r) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : (twoFormMetricData g x).inner (k - c • ∑ j ∈ s, t ^ j • w j)
      (k - c • ∑ j ∈ s, t ^ j • w j) ≤ δ ^ 2) :
    |metricHodgeStarTwoFormEndomorphism g o x k ![b l, b r] -
      c * ∑ j ∈ s, t ^ j * metricHodgeStarTwoFormEndomorphism g o x (w j) ![b l, b r]| ≤ δ :=
  abs_functional_remainder_le (starEvalLinear g o x ![b l, b r]) k w s c t
    (abs_metricHodgeStarTwoFormEndomorphism_apply_orthonormal_pair_le g o x b hb _ hlr hδ h)

end Fibre

/-! ### The star trace of the diagonal heat kernel -/

section Expansion
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- Exact splitting of the diagonal star trace of the actual heat kernel, in any
tangent basis and for any normalizing scalar `c`: the six column remainders plus
the star traces of the radial coefficients at the centre. -/
theorem twoFormHeatKernel_starTrace_eq_remainder_add_coefficients [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (N : ℕ) (c t : ℝ) (ht : 0 < t) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o p).comp
          (twoFormHeatKernel g o t ht p p)).toLinearMap =
      ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
          (twoFormHeatKernel g o t ht p p
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) -
            c • ∑ j ∈ Finset.range (N + 1), t ^ j •
              radialHeatCoefficientSection g p j
                (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
          ![b (pairLeft i), b (pairRight i)] +
        c * ∑ j ∈ Finset.range (N + 1), t ^ j *
          ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
            (radialHeatCoefficientSection g p j
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
            ![b (pairLeft i), b (pairRight i)] := by
  refine (trace_twoForm_eq_sum b ((metricHodgeStarTwoFormEndomorphism g o p).comp
    (twoFormHeatKernel g o t ht p p)).toLinearMap).trans ?_
  exact sum_functional_split
    (fun i => starEvalLinear g o p ![b (pairLeft i), b (pairRight i)])
    (fun i => twoFormHeatKernel g o t ht p p
      (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]))
    (fun j i => radialHeatCoefficientSection g p j
      (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
    c t (Finset.range (N + 1))

/-- The star trace of the `j`-th radial coefficient at its centre, in a basis. -/
private def starCoefficientTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) (j : ℕ) : ℝ :=
  ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
    (radialHeatCoefficientSection g p j
      (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
    ![b (pairLeft i), b (pairRight i)]

private theorem starCoefficientTrace_zero
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) :
    starCoefficientTrace g o p b 0 = 0 := by
  have h := (trace_twoForm_eq_sum b
    (metricHodgeStarTwoFormEndomorphism g o p).toLinearMap).symm.trans
    (metricHodgeStarTwoFormEndomorphism_trace_eq_zero g o p)
  unfold starCoefficientTrace
  simp only [radialHeatCoefficientSection_zero, radialHeatLeadingSection_center]
  exact h

private theorem starCoefficientTrace_one
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    starCoefficientTrace g o p b 1 = 0 := by
  unfold starCoefficientTrace
  simp only [radialHeatCoefficientSection_one]
  exact radialHeatFirstSection_hodgeStar_trace_center g o p b hON hpos

private theorem starCoefficientTrace_two
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (1 / (4 * Real.pi) ^ 2) * starCoefficientTrace g o p b 2 =
      metricSignatureDensity4 g o p := by
  unfold starCoefficientTrace
  simp only [radialHeatCoefficientSection_two]
  exact radialHeatSecondSection_hodgeStar_trace_eq_metricSignatureDensity4 g o p b hON hpos

private theorem abs_star_column_sub_le [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (N : ℕ) (t : ℝ) (ht : 0 < t) (i : Fin 6) {δ : ℝ} (hδ : 0 ≤ δ)
    (hR : (twoFormMetricData g p).inner
      (twoFormHeatKernel g o t ht p p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) -
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) • ∑ j ∈ Finset.range (N + 1), t ^ j •
          radialHeatCoefficientSection g p j
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      (twoFormHeatKernel g o t ht p p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) -
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) • ∑ j ∈ Finset.range (N + 1), t ^ j •
          radialHeatCoefficientSection g p j
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p) ≤ δ ^ 2) :
    |metricHodgeStarTwoFormEndomorphism g o p
          (twoFormHeatKernel g o t ht p p
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]))
          ![b (pairLeft i), b (pairRight i)] -
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) * ∑ j ∈ Finset.range (N + 1), t ^ j *
          metricHodgeStarTwoFormEndomorphism g o p
            (radialHeatCoefficientSection g p j
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
            ![b (pairLeft i), b (pairRight i)]| ≤ δ :=
  abs_metricHodgeStarTwoFormEndomorphism_apply_sub_scaled_sum_le g o p b hON _ _ _ _ _
    (pairLeft_ne_pairRight i) hδ hR

/-- **Star-trace expansion with an explicit constant.** In a positive
orthonormal tangent basis at `p`, if the six basis columns of the diagonal heat
kernel agree at time `t ∈ (0, 1]` with the Gaussian-normalized sum of the radial
coefficients through order `N ≥ 2` up to `A i * t` in the tensor fibre metric,
then the diagonal star trace is within an explicit multiple of `t` of the
signature density. The constant is the sum of the column constants plus the
normalized star traces of the coefficients of order three and higher. -/
theorem abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p)
    (N : ℕ) (hN : 2 ≤ N) (A : Fin 6 → ℝ) (hA0 : ∀ i, 0 ≤ A i)
    (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hcol : ∀ i : Fin 6, (twoFormMetricData g p).inner
      (twoFormHeatKernel g o t ht p p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) -
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) • ∑ j ∈ Finset.range (N + 1), t ^ j •
          radialHeatCoefficientSection g p j
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      (twoFormHeatKernel g o t ht p p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) -
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) • ∑ j ∈ Finset.range (N + 1), t ^ j •
          radialHeatCoefficientSection g p j
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p) ≤ (A i * t) ^ 2) :
    |LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
        ((metricHodgeStarTwoFormEndomorphism g o p).comp
          (twoFormHeatKernel g o t ht p p)).toLinearMap -
      metricSignatureDensity4 g o p| ≤
      (∑ i, A i + (1 / (4 * Real.pi) ^ 2) * ∑ j ∈ Finset.Ico 3 (N + 1),
        |∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
          (radialHeatCoefficientSection g p j
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
          ![b (pairLeft i), b (pairRight i)]|) * t :=
  abs_sum_sub_le_of_columns N hN _ _ A ht ht1 (gaussian_rpow_eq ht)
    (trace_twoForm_eq_sum b ((metricHodgeStarTwoFormEndomorphism g o p).comp
      (twoFormHeatKernel g o t ht p p)).toLinearMap)
    (fun i => abs_star_column_sub_le g o p b hON N t ht i (mul_nonneg (hA0 i) ht.le) (hcol i))
    (starCoefficientTrace_zero g o p b) (starCoefficientTrace_one g o p b hON hpos)
    (starCoefficientTrace_two g o p b hON hpos)

/-- **Pointwise star-trace expansion.** If at the diagonal point `p` every
column of the actual two-form heat kernel agrees with the Gaussian-normalized
sum of the radial coefficients through order `N ≥ 2` up to `A * t` in the
tensor fibre metric, with a constant that may depend on the input covector,
then the diagonal star trace is within `C * t` of the signature density. -/
theorem exists_abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M) (N : ℕ) (hN : 2 ≤ N)
    (hcol : ∀ a : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (twoFormHeatKernel g o t ht p p a -
            ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j a p)
          (twoFormHeatKernel g o t ht p p a -
            ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j a p)
          ≤ (A * t) ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      |LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o p).comp
            (twoFormHeatKernel g o t ht p p)).toLinearMap -
        metricSignatureDensity4 g o p| ≤ C * t := by
  obtain ⟨b, hON, hpos⟩ := exists_pos_metricOrthonormalBasis g o p (by norm_num)
  choose A hA0 hA using fun i : Fin 6 =>
    hcol (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
  refine ⟨∑ i, A i + (1 / (4 * Real.pi) ^ 2) *
    ∑ j ∈ Finset.Ico 3 (N + 1), |starCoefficientTrace g o p b j|, ?_, ?_⟩
  · have h1 : 0 ≤ ∑ i, A i := Finset.sum_nonneg fun i _ => hA0 i
    have h2 : 0 ≤ ∑ j ∈ Finset.Ico 3 (N + 1), |starCoefficientTrace g o p b j| :=
      Finset.sum_nonneg fun j _ => abs_nonneg _
    positivity
  intro t ht ht1
  exact abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le g o p b hON hpos N hN
    A hA0 t ht ht1 (fun i => hA i t ht ht1)

/-- **Pointwise small-time limit.** Under the same diagonal column expansion,
the star trace of the diagonal heat kernel tends to the signature density. -/
theorem tendsto_twoFormHeatKernel_starTrace_metricSignatureDensity4 [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M) (N : ℕ) (hN : 2 ≤ N)
    (hcol : ∀ a : TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ, ∃ A : ℝ, 0 ≤ A ∧
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (twoFormHeatKernel g o t ht p p a -
            ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j a p)
          (twoFormHeatKernel g o t ht p p a -
            ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • radialHeatCoefficientSection g p j a p)
          ≤ (A * t) ^ 2) :
    Tendsto (fun t : ℝ => if ht : 0 < t then
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o p).comp
            (twoFormHeatKernel g o t ht p p)).toLinearMap else 0)
      (𝓝[>] 0) (𝓝 (metricSignatureDensity4 g o p)) := by
  obtain ⟨C, -, hC⟩ :=
    exists_abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le g o p N hN hcol
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun t : ℝ => C * t) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => C * t) (𝓝 0) (𝓝 (C * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hlim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [dite_eq_left ht.1, Real.norm_eq_abs]
  exact hC t ht.1 ht.2


end Expansion

end IndexTheory
