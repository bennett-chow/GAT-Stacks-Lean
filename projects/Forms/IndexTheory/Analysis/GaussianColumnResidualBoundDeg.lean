import IndexTheory.Connection.GaussianConnectionIteration
import IndexTheory.Geometry.MetricFormPairingParameter
import IndexTheory.Analysis.BundleGaussianPolynomial
import IndexTheory.Connection.ConnectionPotentialLaplacianLinearity
import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating
import DifferentialGeometry.Analysis.Calculus.ExponentialAsymptotics

/-!
# Degree-generic Gaussian bounds and Gaussian-column residual bounds

Degree-`m` versions, for the heat generator `L σ = rawBundleConnLap (LC.alternating m) σ − K σ`
with an arbitrary smooth potential `K`, of `TwoFormGaussianCompactBounds`,
`TwoFormGaussianOffDiagonal`, `GaussianColumnResidualBound` and
`GaussianColumnResidualBoundParameter`: uniform Gaussian bounds for generator powers, and the
compact-family bound `|R|² ≤ A s⁴` (with control of `(c₁ − L)² R`) for the heat residual of a
cut-off Gaussian column over a compact parameter family. With `m = 0, K = 0` this is the
zero-form case and with `m = 1, K = Ric` the one-form case.
-/

noncomputable section

namespace IndexTheory


section PortDegTwoFormGaussianCompactBounds
open Bundle CovariantDerivative Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [T2Space P]
variable {K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)}
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (m : ℕ) : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- A compact family controls the rescaled generator powers with their Gaussian
factor retained. This estimate is uniform as nonzero time approaches zero. -/
theorem exists_compact_gaussian_bound_iterate_formHeatOperatorDeg
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)} (hU : IsOpen U)
    {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (r : ℕ) :
    let L := fun s x => rawBundleConnLap g ((LeviCivita g).alternating m) s x -
      K x (s x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ≠ 0 → ∀ j ≤ r,
      let v := τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
      metricExteriorInnerAt g z.2 v v ≤ A * Real.exp (-e z.1 z.2 / τ z.1) := by
  classical
  let cov := (LeviCivita g).alternating m
  let K := K
  let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
  let B := fun p => gaussianConjugatedConnLap g cov K (e p) (τ p)
  let a := fun j p => ((B p)^[j]) (σ p)
  have ha (j : ℕ) : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, a j z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U :=
    contMDiffOn_iterate_gaussianConjugatedConnLap_partial g cov K K.contMDiff hU he hτ hσ j
  let f := fun j (z : P × M) => metricExteriorInnerAt g z.2 (a j z.1 z.2) (a j z.1 z.2)
  have hf (j : ℕ) : ContinuousOn (f j) C :=
    (contMDiffOn_metricExteriorInnerAt_partial g (ha j) (ha j)).continuousOn.mono hCU
  choose D hD using fun j : Fin (r + 1) => hC.exists_bound_of_continuousOn (hf j)
  refine ⟨∑ j, max (D j) 0, Finset.sum_nonneg (fun j _ => le_max_right _ _), ?_⟩
  intro z hz ht j hj
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hb : f j z ≤ ∑ j, max (D j) 0 := by
    have h : f j z ≤ D i := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hD i z hz)
    exact h.trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun k _ => le_max_right (D k) 0) (Finset.mem_univ i)))
  let S : Set M := {x | (z.1, x) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
  have heS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) S :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hsS : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, σ z.1 x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun y => TangentSpace I y [⋀^Fin m]→L[ℝ] ℝ))) S :=
    hσ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hid := gaussianConjugatedConnLap_iterate_eq g cov K K.contMDiff hS heS hsS
    ht j (hCU hz)
  change τ z.1 ^ (2 * j) • ((L^[j])
    (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2 =
      Real.exp (-e z.1 z.2 / (2 * τ z.1)) • a j z.1 z.2 at hid
  change metricExteriorInnerAt g z.2
    (τ z.1 ^ (2 * j) • ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2)
    (τ z.1 ^ (2 * j) • ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2) ≤ _
  rw [hid, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm,
    metricExteriorInnerAt_smul_left]
  have hidexp : Real.exp (-e z.1 z.2 / (2 * τ z.1)) *
      Real.exp (-e z.1 z.2 / (2 * τ z.1)) = Real.exp (-e z.1 z.2 / τ z.1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hidexp]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- A single compact-family bound controls every prescribed finite collection of
rescaled heat-generator powers of a Gaussian section. Time may tend to zero in
the compact parameter family; the bound is independent of its positive value. -/
theorem exists_compact_bound_iterate_formHeatOperator_gaussianDeg
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)} (hU : IsOpen U)
    {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (he0 : ∀ z ∈ C, 0 ≤ e z.1 z.2) (r : ℕ) :
    let L := fun s x => rawBundleConnLap g ((LeviCivita g).alternating m) s x -
      K x (s x)
    ∃ A ≥ 0, ∀ z ∈ C, 0 < τ z.1 → ∀ j ≤ r,
      let v := τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
      metricExteriorInnerAt g z.2 v v ≤ A := by
  obtain ⟨A, hA, hb⟩ := exists_compact_gaussian_bound_iterate_formHeatOperatorDeg
    g hU he hτ hσ hC hCU r
  refine ⟨A, hA, ?_⟩
  intro z hz ht j hj
  have hle : Real.exp (-e z.1 z.2 / τ z.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (he0 z hz)) ht.le)
  exact (hb z hz ht.ne' j hj).trans (mul_le_of_le_one_right hA hle)

end PortDegTwoFormGaussianCompactBounds


section PortDegTwoFormGaussianOffDiagonal
open Bundle CovariantDerivative Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [T2Space P]
variable {K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)}
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (m : ℕ) : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- A positive phase gap makes every fixed finite collection of heat-generator
powers decay faster than any prescribed time power, uniformly on a compact
parameter family. Any additional real power of time is allowed on the left. -/
theorem exists_compact_bound_iterate_formHeatOperator_gaussian_offDiagonalDeg
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)} (hU : IsOpen U)
    {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    {c : ℝ} (hc : 0 < c) (hec : ∀ z ∈ C, c ≤ e z.1 z.2)
    (r : ℕ) (a b T : ℝ) :
    let L := fun s x => rawBundleConnLap g ((LeviCivita g).alternating m) s x -
      K x (s x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc 0 T → ∀ j ≤ r,
      let v := ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
      τ z.1 ^ a * metricExteriorInnerAt g z.2 v v ≤ A * τ z.1 ^ b := by
  classical
  obtain ⟨A, hA, hb⟩ := exists_compact_gaussian_bound_iterate_formHeatOperatorDeg
    g hU he hτ hσ hC hCU r
  choose D hD hd using fun j : Fin (r + 1) =>
    Real.exists_rpow_mul_exp_neg_div_le_rpow (a - (4 * (j : ℕ) : ℕ)) b T hc
  refine ⟨A * ∑ j, D j, mul_nonneg hA (Finset.sum_nonneg (fun j _ => (hD j).le)), ?_⟩
  intro z hz ht j hj
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let L := fun s x => rawBundleConnLap g ((LeviCivita g).alternating m) s x -
    K x (s x)
  let v := ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
  let n := metricExteriorInnerAt g z.2 v v
  have hbz := hb z hz ht.1.ne' j hj
  change metricExteriorInnerAt g z.2 (τ z.1 ^ (2*j) • v) (τ z.1 ^ (2*j) • v) ≤ _ at hbz
  rw [metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm,
    metricExteriorInnerAt_smul_left, ← mul_assoc, ← pow_add] at hbz
  have hn : τ z.1 ^ (4*j) * n ≤ A * Real.exp (-e z.1 z.2 / τ z.1) := by
    simpa only [show 2*j+2*j=4*j by omega] using hbz
  change τ z.1 ^ a * n ≤ _
  have hp : τ z.1 ^ a * n = τ z.1 ^ (a - (4*j : ℕ)) * (τ z.1 ^ (4*j) * n) := by
    rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add ht.1]
    congr 2
    ring
  rw [hp]
  calc
    τ z.1 ^ (a - (4*j : ℕ)) * (τ z.1 ^ (4*j) * n) ≤
        τ z.1 ^ (a - (4*j : ℕ)) * (A * Real.exp (-e z.1 z.2 / τ z.1)) :=
      mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg ht.1.le _)
    _ = A * (τ z.1 ^ (a - (4*j : ℕ)) * Real.exp (-e z.1 z.2 / τ z.1)) := by ring
    _ ≤ A * (D i * τ z.1 ^ b) :=
      mul_le_mul_of_nonneg_left (hd i (τ z.1) ht (e z.1 z.2) (hec z hz)) hA
    _ ≤ (A * ∑ j, D j) * τ z.1 ^ b := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => (hD j).le) (Finset.mem_univ i))
        (Real.rpow_nonneg ht.1.le _)) hA

end PortDegTwoFormGaussianOffDiagonal


section PortDegGaussianColumnResidualBound
open Bundle CovariantDerivative Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology BigOperators

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
variable {K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)}
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (m : ℕ) : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-! ### Iterates of a connection Laplacian with potential on an open set -/
section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private theorem iterate_smoothOn_DGaussianColumnResidualBound
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U) (j : ℕ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (T% ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] σ)) U := by
  have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.2⟩ : TotalSpace F V)) (univ ×ˢ U) :=
    hσ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have h := contMDiffOn_iterate_rawBundleConnLap_sub_partial (IP := 𝓘(ℝ, ℝ))
    g cov hc K hK (isOpen_univ.prod hU) (σ := fun _ => σ) hp j
  exact h.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_id)
    (fun _ hx => ⟨mem_univ _, hx⟩)

private theorem iterate_congr_on_DGaussianColumnResidualBound
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ τ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U)
    (hστ : ∀ y ∈ U, σ y = τ y) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] σ) q =
      ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] τ) q := by
  let L := fun (s : ∀ x, V x) x => rawBundleConnLap g cov s x - K x (s x)
  have hs (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) σ)) U :=
    iterate_smoothOn_DGaussianColumnResidualBound g cov hc K hK hU hσ j
  change ((L^[j]) σ) q = ((L^[j]) τ) q
  induction j generalizing q with
  | zero => exact hστ q hq
  | succ j ih =>
    have heq : ∀ᶠ y in 𝓝 q, ((L^[j]) σ) y = ((L^[j]) τ) y := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact ih hy
    have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hc
      (((hs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    simp only [Function.iterate_succ_apply']
    change rawBundleConnLap g cov ((L^[j]) σ) q - K q (((L^[j]) σ) q) =
      rawBundleConnLap g cov ((L^[j]) τ) q - K q (((L^[j]) τ) q)
    rw [hlap, ih hq]

private theorem iterate_add_on_DGaussianColumnResidualBound
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ τ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U)
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% τ) U) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] (σ + τ)) q =
      ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] σ) q +
        ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] τ) q := by
  let L := fun (s : ∀ x, V x) x => rawBundleConnLap g cov s x - K x (s x)
  have hs (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) σ)) U :=
    iterate_smoothOn_DGaussianColumnResidualBound g cov hc K hK hU hσ j
  have ht (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) τ)) U :=
    iterate_smoothOn_DGaussianColumnResidualBound g cov hc K hK hU hτ j
  have hst (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) (σ + τ))) U :=
    iterate_smoothOn_DGaussianColumnResidualBound g cov hc K hK hU (hσ.add_section hτ) j
  change ((L^[j]) (σ + τ)) q = ((L^[j]) σ) q + ((L^[j]) τ) q
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    have heq : ∀ᶠ y in 𝓝 q, ((L^[j]) (σ + τ)) y = ((L^[j]) σ + (L^[j]) τ) y := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact ih hy
    have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hc
      (((hst j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    simp only [Function.iterate_succ_apply']
    change rawBundleConnLap g cov ((L^[j]) (σ + τ)) q - K q (((L^[j]) (σ + τ)) q) =
      (rawBundleConnLap g cov ((L^[j]) σ) q - K q (((L^[j]) σ) q)) +
        (rawBundleConnLap g cov ((L^[j]) τ) q - K q (((L^[j]) τ) q))
    rw [hlap, ih hq, rawBundleConnLap_add_at g cov hc
      (((hs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))
      (((ht j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)), map_add]
    abel

private theorem iterate_eq_smul_of_eqOn_DGaussianColumnResidualBound
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ r : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U) (a : ℝ)
    (hr : ∀ y ∈ U, r y = a • σ y) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] r) q =
      a • ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] σ) q := by
  let L := fun (s : ∀ x, V x) x => rawBundleConnLap g cov s x - K x (s x)
  have hσ' : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (a • σ)) U :=
    (contMDiffOn_const (c := a)).smul_section hσ
  have hcongr : ((L^[j]) (a • σ)) q = ((L^[j]) r) q :=
    iterate_congr_on_DGaussianColumnResidualBound g cov hc K hK hU hσ' (fun y hy => (hr y hy).symm) j hq
  have h1 : ((L^[j]) (a • σ)) q = a • ((L^[j]) σ) q :=
    iterate_rawBundleConnLap_sub_const_smul g cov hc K hK hU hσ a j hq
  exact hcongr.symm.trans h1

private theorem iterate_eq_smul_sub_of_eqOn_DGaussianColumnResidualBound
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ τ r : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U)
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% τ) U) (a : ℝ)
    (hr : ∀ y ∈ U, r y = a • σ y - τ y) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] r) q =
      a • ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] σ) q -
        ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] τ) q := by
  let L := fun (s : ∀ x, V x) x => rawBundleConnLap g cov s x - K x (s x)
  have hσ' : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (a • σ)) U :=
    (contMDiffOn_const (c := a)).smul_section hσ
  have hτ' : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((-1 : ℝ) • τ)) U :=
    (contMDiffOn_const (c := (-1 : ℝ))).smul_section hτ
  have hcongr : ((L^[j]) (a • σ + (-1 : ℝ) • τ)) q = ((L^[j]) r) q :=
    iterate_congr_on_DGaussianColumnResidualBound g cov hc K hK hU (hσ'.add_section hτ') (fun y hy => by
      rw [hr y hy]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_one_smul,
        sub_eq_add_neg]) j hq
  have hadd : ((L^[j]) (a • σ + (-1 : ℝ) • τ)) q =
      ((L^[j]) (a • σ)) q + ((L^[j]) ((-1 : ℝ) • τ)) q :=
    iterate_add_on_DGaussianColumnResidualBound g cov hc K hK hU hσ' hτ' j hq
  have h1 : ((L^[j]) (a • σ)) q = a • ((L^[j]) σ) q :=
    iterate_rawBundleConnLap_sub_const_smul g cov hc K hK hU hσ a j hq
  have h2 : ((L^[j]) ((-1 : ℝ) • τ)) q = (-1 : ℝ) • ((L^[j]) τ) q :=
    iterate_rawBundleConnLap_sub_const_smul g cov hc K hK hU hτ (-1) j hq
  change ((L^[j]) r) q = a • ((L^[j]) σ) q - ((L^[j]) τ) q
  rw [← hcongr, hadd, h1, h2, neg_one_smul ℝ, sub_eq_add_neg]

end General

/-! ### The two-form heat generator -/

local notation "SmoothOn(" σ ", " U ")" =>
  ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x => (TotalSpace.mk x (σ x) : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U

local notation "Smooth(" σ ")" =>
  ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x => (TotalSpace.mk x (σ x) : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))

/-- The pointwise heat generator on raw two-form sections. -/
private abbrev heatGen_DGaussianColumnResidualBound (K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)) (g : SmoothRiemannianMetric I M)
    (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) :
    TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ :=
  rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
    K x (σ x)

private theorem heatGen_iterate_smoothOn_DGaussianColumnResidualBound (g : SmoothRiemannianMetric I M) {U : Set M}
    (hU : IsOpen U) {σ : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : SmoothOn(σ, U)) (j : ℕ) : SmoothOn(((heatGen_DGaussianColumnResidualBound K g)^[j]) σ, U) :=
  iterate_smoothOn_DGaussianColumnResidualBound g ((LeviCivita g).alternating m) inferInstance
    K K.contMDiff hU hσ j

private theorem heatGen_iterate_eq_smul_of_eqOn_DGaussianColumnResidualBound (g : SmoothRiemannianMetric I M) {U : Set M}
    (hU : IsOpen U) {σ r : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : SmoothOn(σ, U)) (a : ℝ) (hr : ∀ y ∈ U, r y = a • σ y) (j : ℕ) {q : M}
    (hq : q ∈ U) : ((heatGen_DGaussianColumnResidualBound K g)^[j]) r q = a • ((heatGen_DGaussianColumnResidualBound K g)^[j]) σ q :=
  iterate_eq_smul_of_eqOn_DGaussianColumnResidualBound g ((LeviCivita g).alternating m) inferInstance
    K K.contMDiff
    hU hσ a hr j hq

private theorem heatGen_iterate_eq_smul_sub_of_eqOn_DGaussianColumnResidualBound (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {σ τ r : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : SmoothOn(σ, U)) (hτ : SmoothOn(τ, U)) (a : ℝ)
    (hr : ∀ y ∈ U, r y = a • σ y - τ y) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((heatGen_DGaussianColumnResidualBound K g)^[j]) r q = a • ((heatGen_DGaussianColumnResidualBound K g)^[j]) σ q - ((heatGen_DGaussianColumnResidualBound K g)^[j]) τ q :=
  iterate_eq_smul_sub_of_eqOn_DGaussianColumnResidualBound g ((LeviCivita g).alternating m) inferInstance
    K K.contMDiff
    hU hσ hτ a hr j hq

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem smoothOn_gaussian_smul_DGaussianColumnResidualBound {U : Set M} {e : M → ℝ}
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U) (s : ℝ)
    {σ : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} (hσ : SmoothOn(σ, U)) :
    SmoothOn(fun x => Real.exp (-e x / (2 * s)) • σ x, U) :=
  (Real.contDiff_exp.contMDiff.comp_contMDiffOn (he.neg.div_const (2 * s))).smul_section hσ

/-! ### Fibre norm algebra -/

omit [T2Space M] [I.Boundaryless] in
private theorem inner_smul_self_DGaussianColumnResidualBound {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (r • α) (r • α) = r ^ 2 * metricExteriorInnerAt g x α α := by
  rw [metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm g x α (r • α),
    metricExteriorInnerAt_smul_left]
  ring

omit [T2Space M] [I.Boundaryless] in
private theorem inner_sub_self_le_DGaussianColumnResidualBound {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (α - β) (α - β) ≤
      2 * metricExteriorInnerAt g x α α + 2 * metricExteriorInnerAt g x β β := by
  have hr : ∀ a b c : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ,
      metricExteriorInnerAt g x a (b + c) =
        metricExteriorInnerAt g x a b + metricExteriorInnerAt g x a c := by
    intro a b c
    rw [metricExteriorInnerAt_symm g x a (b + c), metricExteriorInnerAt_add_left,
      metricExteriorInnerAt_symm g x b a, metricExteriorInnerAt_symm g x c a]
  have hsr : ∀ (r : ℝ) (a b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ),
      metricExteriorInnerAt g x a (r • b) = r * metricExteriorInnerAt g x a b := by
    intro r a b
    rw [metricExteriorInnerAt_symm g x a (r • b), metricExteriorInnerAt_smul_left,
      metricExteriorInnerAt_symm g x b a]
  have hp := metricExteriorInnerAt_self_nonneg g x (α + β)
  have hm : α - β = α + (-1 : ℝ) • β := by rw [neg_one_smul ℝ β, sub_eq_add_neg]
  have hs := metricExteriorInnerAt_symm g x α β
  rw [hm]
  simp only [metricExteriorInnerAt_add_left, hr, metricExteriorInnerAt_smul_left, hsr] at hp ⊢
  linarith

/-! ### Scalar estimates -/

private theorem gaussPref_sq_mul_le_DGaussianColumnResidualBound {d s : ℝ} (hd : d ≤ 4) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ((4 * Real.pi * s) ^ (-d / 2)) ^ 2 * s ^ 4 ≤ (4 * Real.pi) ^ (-d) := by
  have h4π : (0 : ℝ) < 4 * Real.pi := by positivity
  have hb : (0 : ℝ) ≤ 4 * Real.pi * s := by positivity
  have he : -d / 2 * ((2 : ℕ) : ℝ) = -d := by push_cast; ring
  have h1 : ((4 * Real.pi * s) ^ (-d / 2)) ^ 2 = (4 * Real.pi) ^ (-d) * s ^ (-d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb, he, Real.mul_rpow h4π.le hs0.le]
  have he2 : -d + ((4 : ℕ) : ℝ) = 4 - d := by push_cast; ring
  have h2 : s ^ (-d) * s ^ 4 = s ^ (4 - d) := by
    rw [← Real.rpow_natCast s 4, ← Real.rpow_add hs0, he2]
  have h3 : s ^ (4 - d) ≤ 1 := Real.rpow_le_one hs0.le hs1 (by linarith)
  calc ((4 * Real.pi * s) ^ (-d / 2)) ^ 2 * s ^ 4
      = (4 * Real.pi) ^ (-d) * (s ^ (-d) * s ^ 4) := by rw [h1, mul_assoc]
    _ = (4 * Real.pi) ^ (-d) * s ^ (4 - d) := by rw [h2]
    _ ≤ (4 * Real.pi) ^ (-d) * 1 :=
      mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg h4π.le _)
    _ = (4 * Real.pi) ^ (-d) := mul_one _

private theorem near_arith_DGaussianColumnResidualBound {s G C A X : ℝ} {N j : ℕ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hN : 6 ≤ N) (hG : G ^ 2 * s ^ 4 ≤ C) (hA : 0 ≤ A)
    (hX : (s ^ (2 * j)) ^ 2 * X ≤ A) :
    s ^ (4 * j) * ((-G * s ^ N) ^ 2 * X) ≤ A * C * s ^ 8 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  have hm : s ^ (2 * m) ≤ 1 := pow_le_one₀ hs0.le hs1
  have hG0 : 0 ≤ G ^ 2 * s ^ 4 := by positivity
  have hcoef : G ^ 2 * s ^ 4 * s ^ (2 * m) ≤ C :=
    calc G ^ 2 * s ^ 4 * s ^ (2 * m) ≤ G ^ 2 * s ^ 4 * 1 := mul_le_mul_of_nonneg_left hm hG0
      _ = G ^ 2 * s ^ 4 := mul_one _
      _ ≤ C := hG
  calc s ^ (4 * j) * ((-G * s ^ (6 + m)) ^ 2 * X)
      = (G ^ 2 * s ^ 4 * s ^ (2 * m) * s ^ 8) * ((s ^ (2 * j)) ^ 2 * X) := by ring
    _ ≤ (G ^ 2 * s ^ 4 * s ^ (2 * m) * s ^ 8) * A :=
      mul_le_mul_of_nonneg_left hX (by positivity)
    _ = A * s ^ 8 * (G ^ 2 * s ^ 4 * s ^ (2 * m)) := by ring
    _ ≤ A * s ^ 8 * C := mul_le_mul_of_nonneg_left hcoef (by positivity)
    _ = A * C * s ^ 8 := by ring

private theorem far_arith_DGaussianColumnResidualBound {s G C A₁ A₂ X₁ X₂ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hG : G ^ 2 * s ^ 4 ≤ C) (hC : 0 ≤ C) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (h₁ : X₁ ≤ A₁ * s ^ 12) (h₂ : X₂ ≤ A₂ * s ^ 12) :
    2 * ((G * (s ^ 2)⁻¹) ^ 2 * X₂) + 2 * (G ^ 2 * X₁) ≤ (2 * A₂ + 2 * A₁) * C * s ^ 4 := by
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hinv : (s ^ 2)⁻¹ * s ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have t2 : (G * (s ^ 2)⁻¹) ^ 2 * X₂ ≤ A₂ * C * s ^ 4 :=
    calc (G * (s ^ 2)⁻¹) ^ 2 * X₂ ≤ (G * (s ^ 2)⁻¹) ^ 2 * (A₂ * s ^ 12) :=
          mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _ = (G ^ 2 * s ^ 4) * (A₂ * s ^ 4) * ((s ^ 2)⁻¹ * s ^ 2) ^ 2 := by ring
      _ = (G ^ 2 * s ^ 4) * (A₂ * s ^ 4) := by rw [hinv, one_pow, mul_one]
      _ ≤ C * (A₂ * s ^ 4) := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = A₂ * C * s ^ 4 := by ring
  have t1 : G ^ 2 * X₁ ≤ A₁ * C * s ^ 4 :=
    calc G ^ 2 * X₁ ≤ G ^ 2 * (A₁ * s ^ 12) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ = (G ^ 2 * s ^ 4) * (A₁ * s ^ 4 * s ^ 4) := by ring
      _ ≤ C * (A₁ * s ^ 4 * s ^ 4) := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = A₁ * C * s ^ 4 * s ^ 4 := by ring
      _ ≤ A₁ * C * s ^ 4 * 1 := mul_le_mul_of_nonneg_left hs4 (by positivity)
      _ = A₁ * C * s ^ 4 := mul_one _
  linarith

private theorem near_split_DGaussianColumnResidualBound {s A n₀ n₁ n₂ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hA : 0 ≤ A)
    (h0 : s ^ (4 * 0) * n₀ ≤ A * s ^ 8) (h1 : s ^ (4 * 1) * n₁ ≤ A * s ^ 8)
    (h2 : s ^ (4 * 2) * n₂ ≤ A * s ^ 8) :
    n₀ ≤ A * s ^ 4 ∧ n₁ ≤ A * s ^ 4 ∧ n₂ ≤ A := by
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hp4 : 0 < s ^ 4 := by positivity
  have hp8 : 0 < s ^ 8 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc n₀ = s ^ (4 * 0) * n₀ := by norm_num
      _ ≤ A * s ^ 8 := h0
      _ = A * s ^ 4 * s ^ 4 := by ring
      _ ≤ A * s ^ 4 * 1 := mul_le_mul_of_nonneg_left hs4 (by positivity)
      _ = A * s ^ 4 := mul_one _
  · refine le_of_mul_le_mul_left (a := s ^ 4) ?_ hp4
    calc s ^ 4 * n₁ = s ^ (4 * 1) * n₁ := by norm_num
      _ ≤ A * s ^ 8 := h1
      _ = s ^ 4 * (A * s ^ 4) := by ring
  · refine le_of_mul_le_mul_left (a := s ^ 8) ?_ hp8
    calc s ^ 8 * n₂ = s ^ (4 * 2) * n₂ := by norm_num
      _ ≤ A * s ^ 8 := h2
      _ = s ^ 8 * A := by ring

private theorem shift_arith_DGaussianColumnResidualBound {c A n₀ n₁ n₂ x y T : ℝ} (h0 : n₀ ≤ A) (h1 : n₁ ≤ A)
    (h2 : n₂ ≤ A) (hx : x ≤ 2 * (c ^ 2 * n₀) + 2 * n₁)
    (hy : y ≤ 2 * (c ^ 2 * n₁) + 2 * n₂) (hT : T ≤ 2 * (c ^ 2 * x) + 2 * y) :
    T ≤ A * (4 * c ^ 4 + 8 * c ^ 2 + 4) := by
  have hc : 0 ≤ c ^ 2 := sq_nonneg c
  have h0' := mul_le_mul_of_nonneg_left h0 hc
  have h1' := mul_le_mul_of_nonneg_left h1 hc
  have hx' : x ≤ 2 * (c ^ 2 * A) + 2 * A := by linarith
  have hcx := mul_le_mul_of_nonneg_left hx' hc
  calc T ≤ 2 * (c ^ 2 * x) + 2 * y := hT
    _ ≤ 2 * (c ^ 2 * (2 * (c ^ 2 * A) + 2 * A)) + 2 * (2 * (c ^ 2 * A) + 2 * A) := by
      linarith
    _ = A * (4 * c ^ 4 + 8 * c ^ 2 + 4) := by ring

/-! ### The two estimates on compact parameter families -/
section Parameter
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [T2Space P]

private theorem near_bound_DGaussianColumnResidualBound (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {ρ : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hρ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, ρ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (he0 : ∀ z ∈ C, 0 ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    (R : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (hR : ∀ z ∈ U, 0 < τ z.1 → R z.1 z.2 =
      (-((4 * Real.pi * τ z.1) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * τ z.1))) *
        τ z.1 ^ N) • ρ z.1 z.2) :
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc (0 : ℝ) 1 → ∀ j ≤ 2,
      τ z.1 ^ (4 * j) * metricExteriorInnerAt g z.2 (((heatGen_DGaussianColumnResidualBound K g)^[j]) (R z.1) z.2)
        (((heatGen_DGaussianColumnResidualBound K g)^[j]) (R z.1) z.2) ≤ A * τ z.1 ^ 8 := by
  obtain ⟨A, hA, hb⟩ := exists_compact_bound_iterate_formHeatOperator_gaussianDeg
    g hU he hτ hρ hC hCU he0 2
  refine ⟨A * (4 * Real.pi) ^ (-d),
    mul_nonneg hA (Real.rpow_nonneg (by positivity) _), ?_⟩
  intro z hz ht j hj
  let S : Set M := {x | (z.1, x) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
  have hzS : z.2 ∈ S := hCU hz
  have heS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) S :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hρS : SmoothOn(ρ z.1, S) :=
    hρ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  let u : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ :=
    fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • ρ z.1 x
  have hu : SmoothOn(u, S) := smoothOn_gaussian_smul_DGaussianColumnResidualBound heS (τ z.1) hρS
  have hbz : metricExteriorInnerAt g z.2 (τ z.1 ^ (2 * j) • ((heatGen_DGaussianColumnResidualBound K g)^[j]) u z.2)
      (τ z.1 ^ (2 * j) • ((heatGen_DGaussianColumnResidualBound K g)^[j]) u z.2) ≤ A := hb z hz ht.1 j hj
  have hRu : ∀ y ∈ S, R z.1 y = (-((4 * Real.pi * τ z.1) ^ (-d / 2)) * τ z.1 ^ N) • u y := by
    intro y hy
    have hRy : R z.1 y = (-((4 * Real.pi * τ z.1) ^ (-d / 2) *
        Real.exp (-e z.1 y / (2 * τ z.1))) * τ z.1 ^ N) • ρ z.1 y := hR (z.1, y) hy ht.1
    rw [hRy]
    change _ = (-((4 * Real.pi * τ z.1) ^ (-d / 2)) * τ z.1 ^ N) •
      (Real.exp (-e z.1 y / (2 * τ z.1)) • ρ z.1 y)
    rw [smul_smul]
    congr 1
    ring
  have h1 : ((heatGen_DGaussianColumnResidualBound K g)^[j]) (R z.1) z.2 =
      (-((4 * Real.pi * τ z.1) ^ (-d / 2)) * τ z.1 ^ N) • ((heatGen_DGaussianColumnResidualBound K g)^[j]) u z.2 :=
    heatGen_iterate_eq_smul_of_eqOn_DGaussianColumnResidualBound g hS hu _ hRu j hzS
  rw [h1, inner_smul_self_DGaussianColumnResidualBound]
  rw [inner_smul_self_DGaussianColumnResidualBound] at hbz
  exact near_arith_DGaussianColumnResidualBound ht.1 ht.2 hN (gaussPref_sq_mul_le_DGaussianColumnResidualBound hd ht.1 ht.2) hA hbz

private theorem far_bound_DGaussianColumnResidualBound (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ₁ σ₂ : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ₁ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ₁ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    (hσ₂ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ₂ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    {c : ℝ} (hc : 0 < c) (hec : ∀ z ∈ C, c ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4)
    (R : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (hR : ∀ z ∈ U, 0 < τ z.1 → R z.1 z.2 =
      ((4 * Real.pi * τ z.1) ^ (-d / 2) * (τ z.1 ^ 2)⁻¹) •
          (Real.exp (-e z.1 z.2 / (2 * τ z.1)) • σ₂ z.1 z.2) -
        heatGen_DGaussianColumnResidualBound K g (fun x => (4 * Real.pi * τ z.1) ^ (-d / 2) •
          (Real.exp (-e z.1 x / (2 * τ z.1)) • σ₁ z.1 x)) z.2) :
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc (0 : ℝ) 1 → ∀ j ≤ 2,
      metricExteriorInnerAt g z.2 (((heatGen_DGaussianColumnResidualBound K g)^[j]) (R z.1) z.2)
        (((heatGen_DGaussianColumnResidualBound K g)^[j]) (R z.1) z.2) ≤ A * τ z.1 ^ 4 := by
  obtain ⟨A₁, hA₁, hb₁⟩ :=
    exists_compact_bound_iterate_formHeatOperator_gaussian_offDiagonalDeg
      g hU he hτ hσ₁ hC hCU hc hec 3 0 ((12 : ℕ) : ℝ) 1
  obtain ⟨A₂, hA₂, hb₂⟩ :=
    exists_compact_bound_iterate_formHeatOperator_gaussian_offDiagonalDeg
      g hU he hτ hσ₂ hC hCU hc hec 2 0 ((12 : ℕ) : ℝ) 1
  have hC0 : (0 : ℝ) ≤ (4 * Real.pi) ^ (-d) := Real.rpow_nonneg (by positivity) _
  refine ⟨(2 * A₂ + 2 * A₁) * (4 * Real.pi) ^ (-d), mul_nonneg (by positivity) hC0, ?_⟩
  intro z hz ht j hj
  let S : Set M := {x | (z.1, x) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
  have hzS : z.2 ∈ S := hCU hz
  have heS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) S :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hσ₁S : SmoothOn(σ₁ z.1, S) :=
    hσ₁.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hσ₂S : SmoothOn(σ₂ z.1, S) :=
    hσ₂.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  let u₁ : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ :=
    fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ₁ z.1 x
  let u₂ : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ :=
    fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ₂ z.1 x
  have hu₁ : SmoothOn(u₁, S) := smoothOn_gaussian_smul_DGaussianColumnResidualBound heS (τ z.1) hσ₁S
  have hu₂ : SmoothOn(u₂, S) := smoothOn_gaussian_smul_DGaussianColumnResidualBound heS (τ z.1) hσ₂S
  have h₁ : τ z.1 ^ (0 : ℝ) * metricExteriorInnerAt g z.2 (((heatGen_DGaussianColumnResidualBound K g)^[j + 1]) u₁ z.2)
      (((heatGen_DGaussianColumnResidualBound K g)^[j + 1]) u₁ z.2) ≤ A₁ * τ z.1 ^ ((12 : ℕ) : ℝ) :=
    hb₁ z hz ht (j + 1) (by omega)
  have h₂ : τ z.1 ^ (0 : ℝ) * metricExteriorInnerAt g z.2 (((heatGen_DGaussianColumnResidualBound K g)^[j]) u₂ z.2)
      (((heatGen_DGaussianColumnResidualBound K g)^[j]) u₂ z.2) ≤ A₂ * τ z.1 ^ ((12 : ℕ) : ℝ) :=
    hb₂ z hz ht j hj
  rw [Real.rpow_zero, one_mul, Real.rpow_natCast] at h₁ h₂
  have hGu : SmoothOn((4 * Real.pi * τ z.1) ^ (-d / 2) • u₁, S) :=
    (contMDiffOn_const (c := (4 * Real.pi * τ z.1) ^ (-d / 2))).smul_section hu₁
  have hLu : SmoothOn(heatGen_DGaussianColumnResidualBound K g ((4 * Real.pi * τ z.1) ^ (-d / 2) • u₁), S) :=
    heatGen_iterate_smoothOn_DGaussianColumnResidualBound g hS hGu 1
  have hLj : ((heatGen_DGaussianColumnResidualBound K g)^[j]) (heatGen_DGaussianColumnResidualBound K g ((4 * Real.pi * τ z.1) ^ (-d / 2) • u₁)) z.2 =
      (4 * Real.pi * τ z.1) ^ (-d / 2) • ((heatGen_DGaussianColumnResidualBound K g)^[j + 1]) u₁ z.2 :=
    heatGen_iterate_eq_smul_of_eqOn_DGaussianColumnResidualBound g hS hu₁ ((4 * Real.pi * τ z.1) ^ (-d / 2))
      (r := (4 * Real.pi * τ z.1) ^ (-d / 2) • u₁) (fun _ _ => rfl) (j + 1) hzS
  have hid : ((heatGen_DGaussianColumnResidualBound K g)^[j]) (R z.1) z.2 =
      ((4 * Real.pi * τ z.1) ^ (-d / 2) * (τ z.1 ^ 2)⁻¹) • ((heatGen_DGaussianColumnResidualBound K g)^[j]) u₂ z.2 -
        (4 * Real.pi * τ z.1) ^ (-d / 2) • ((heatGen_DGaussianColumnResidualBound K g)^[j + 1]) u₁ z.2 := by
    rw [← hLj]
    exact heatGen_iterate_eq_smul_sub_of_eqOn_DGaussianColumnResidualBound g hS hu₂ hLu _
      (fun y hy => hR (z.1, y) hy ht.1) j hzS
  rw [hid]
  refine (inner_sub_self_le_DGaussianColumnResidualBound g z.2 _ _).trans ?_
  rw [inner_smul_self_DGaussianColumnResidualBound, inner_smul_self_DGaussianColumnResidualBound]
  exact far_arith_DGaussianColumnResidualBound ht.1 ht.2 (gaussPref_sq_mul_le_DGaussianColumnResidualBound hd ht.1 ht.2) hC0 hA₁ hA₂ h₁ h₂

/-- **The near estimate (`K₁`).** On a compact parameter family `C` inside an open
domain `U` on which the section `R` is the single Gaussian source
`-((4πτ)^(-d/2) exp(-e/(2τ)) τ^N) • ρ` with a jointly smooth `ρ` and a nonnegative
phase, the first three powers of the two-form heat generator satisfy
`τ^(4j) |L^j R|² ≤ A τ^8` for `0 < τ ≤ 1`, provided `d ≤ 4` and `6 ≤ N`. The only
analytic input is the compact-family Gaussian bound. -/
theorem exists_compact_bound_iterate_formHeatOperator_gaussian_sourceDeg
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {ρ : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hρ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, ρ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (he0 : ∀ z ∈ C, 0 ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    (R : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (hR : ∀ z ∈ U, 0 < τ z.1 → R z.1 z.2 =
      (-((4 * Real.pi * τ z.1) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * τ z.1))) *
        τ z.1 ^ N) • ρ z.1 z.2) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
        K x (σ x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc (0 : ℝ) 1 → ∀ j ≤ 2,
      τ z.1 ^ (4 * j) * metricExteriorInnerAt g z.2 ((L^[j]) (R z.1) z.2)
        ((L^[j]) (R z.1) z.2) ≤ A * τ z.1 ^ 8 :=
  near_bound_DGaussianColumnResidualBound g hU he hτ hρ hC hCU he0 hd hN R hR

/-- **The far estimate (`K₂`).** On a compact parameter family `C` with a positive
phase gap, inside an open domain `U` on which the section `R` is the residual
`(4πτ)^(-d/2) τ^(-2) exp(-e/(2τ)) • σ₂ - L ((4πτ)^(-d/2) exp(-e/(2τ)) • σ₁)` of two
jointly smooth families, the first three powers of the two-form heat generator satisfy
`|L^j R|² ≤ A τ^4` for `0 < τ ≤ 1`, provided `d ≤ 4`. The only analytic input is the
compact-family off-diagonal Gaussian bound. -/
theorem exists_compact_bound_iterate_formHeatOperator_gaussian_column_offDiagonalDeg
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ₁ σ₂ : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ₁ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ₁ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    (hσ₂ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ₂ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    {c : ℝ} (hc : 0 < c) (hec : ∀ z ∈ C, c ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4)
    (R : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
        K x (σ x)
    (∀ z ∈ U, 0 < τ z.1 → R z.1 z.2 =
      ((4 * Real.pi * τ z.1) ^ (-d / 2) * (τ z.1 ^ 2)⁻¹) •
          (Real.exp (-e z.1 z.2 / (2 * τ z.1)) • σ₂ z.1 z.2) -
        L (fun x => (4 * Real.pi * τ z.1) ^ (-d / 2) •
          (Real.exp (-e z.1 x / (2 * τ z.1)) • σ₁ z.1 x)) z.2) →
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc (0 : ℝ) 1 → ∀ j ≤ 2,
      metricExteriorInnerAt g z.2 ((L^[j]) (R z.1) z.2) ((L^[j]) (R z.1) z.2) ≤
        A * τ z.1 ^ 4 := by
  intro L hR
  exact far_bound_DGaussianColumnResidualBound g hU he hτ hσ₁ hσ₂ hC hCU hc hec hd R hR

/-- The exact power of time in a Gaussian source is retained in every finite collection
of generator estimates. The constant is uniform over the compact parameter family. -/
theorem exists_compact_bound_iterate_gaussian_source_rate (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {ρ : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hρ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, ρ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (he0 : ∀ z ∈ C, 0 ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 2 ≤ N) (r : ℕ)
    (R : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (hR : ∀ z ∈ U, 0 < τ z.1 → R z.1 z.2 =
      (-((4 * Real.pi * τ z.1) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * τ z.1))) *
        τ z.1 ^ N) • ρ z.1 z.2) :
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc (0 : ℝ) 1 → ∀ j ≤ r,
      τ z.1 ^ (4 * j) * metricExteriorInnerAt g z.2 (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x))^[j]) (R z.1) z.2)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x))^[j]) (R z.1) z.2) ≤ A * τ z.1 ^ (2 * (N - 2)) := by
  obtain ⟨A, hA, hb⟩ := exists_compact_bound_iterate_formHeatOperator_gaussianDeg
    g hU he hτ hρ hC hCU he0 r
  refine ⟨A * (4 * Real.pi) ^ (-d),
    mul_nonneg hA (Real.rpow_nonneg (by positivity) _), ?_⟩
  intro z hz ht j hj
  let S : Set M := {x | (z.1, x) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
  have hzS : z.2 ∈ S := hCU hz
  have heS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) S :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hρS : SmoothOn(ρ z.1, S) :=
    hρ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  let u : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ :=
    fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • ρ z.1 x
  have hu : SmoothOn(u, S) := smoothOn_gaussian_smul_DGaussianColumnResidualBound heS (τ z.1) hρS
  have hbz : metricExteriorInnerAt g z.2 (τ z.1 ^ (2 * j) • ((heatGen_DGaussianColumnResidualBound K g)^[j]) u z.2)
      (τ z.1 ^ (2 * j) • ((heatGen_DGaussianColumnResidualBound K g)^[j]) u z.2) ≤ A := hb z hz ht.1 j hj
  have hRu : ∀ y ∈ S, R z.1 y = (-((4 * Real.pi * τ z.1) ^ (-d / 2)) * τ z.1 ^ N) • u y := by
    intro y hy
    have hRy : R z.1 y = (-((4 * Real.pi * τ z.1) ^ (-d / 2) *
        Real.exp (-e z.1 y / (2 * τ z.1))) * τ z.1 ^ N) • ρ z.1 y := hR (z.1, y) hy ht.1
    rw [hRy]
    change _ = (-((4 * Real.pi * τ z.1) ^ (-d / 2)) * τ z.1 ^ N) •
      (Real.exp (-e z.1 y / (2 * τ z.1)) • ρ z.1 y)
    rw [smul_smul]
    congr 1
    ring
  have h1 : ((heatGen_DGaussianColumnResidualBound K g)^[j]) (R z.1) z.2 =
      (-((4 * Real.pi * τ z.1) ^ (-d / 2)) * τ z.1 ^ N) • ((heatGen_DGaussianColumnResidualBound K g)^[j]) u z.2 :=
    heatGen_iterate_eq_smul_of_eqOn_DGaussianColumnResidualBound g hS hu _ hRu j hzS
  rw [h1, inner_smul_self_DGaussianColumnResidualBound]
  rw [inner_smul_self_DGaussianColumnResidualBound] at hbz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hN
  have hpow : N - 2 = n := by omega
  have ht0 : 0 ≤ τ z.1 := ht.1.le
  have hpref := gaussPref_sq_mul_le_DGaussianColumnResidualBound hd ht.1 ht.2
  rw [hpow]
  calc
    _ = (((4 * Real.pi * τ z.1) ^ (-d / 2)) ^ 2 * τ z.1 ^ 4) *
        τ z.1 ^ (2 * n) * ((τ z.1 ^ (2 * j)) ^ 2 *
          metricExteriorInnerAt g z.2 (((heatGen_DGaussianColumnResidualBound K g)^[j]) u z.2)
            (((heatGen_DGaussianColumnResidualBound K g)^[j]) u z.2)) := by rw [hn]; ring
    _ ≤ (((4 * Real.pi * τ z.1) ^ (-d / 2)) ^ 2 * τ z.1 ^ 4) *
        τ z.1 ^ (2 * n) * A := mul_le_mul_of_nonneg_left hbz (by positivity)
    _ ≤ (4 * Real.pi) ^ (-d) * τ z.1 ^ (2 * n) * A :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpref (by positivity)) hA
    _ = _ := by ring



private theorem far_rate_arith {s G C A₁ A₂ X₁ X₂ : ℝ} (q : ℕ) (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hG : G ^ 2 * s ^ 4 ≤ C) (hC : 0 ≤ C) (hA₁ : 0 ≤ A₁) (hA₂ : 0 ≤ A₂)
    (h₁ : X₁ ≤ A₁ * s ^ (q + 8)) (h₂ : X₂ ≤ A₂ * s ^ (q + 8)) :
    2 * ((G * (s ^ 2)⁻¹) ^ 2 * X₂) + 2 * (G ^ 2 * X₁) ≤ (2 * A₂ + 2 * A₁) * C * s ^ q := by
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hinv : (s ^ 2)⁻¹ * s ^ 2 = 1 := inv_mul_cancel₀ (by positivity)
  have t2 : (G * (s ^ 2)⁻¹) ^ 2 * X₂ ≤ A₂ * C * s ^ q :=
    calc (G * (s ^ 2)⁻¹) ^ 2 * X₂ ≤ (G * (s ^ 2)⁻¹) ^ 2 * (A₂ * s ^ (q + 8)) :=
          mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
      _ = (G ^ 2 * s ^ 4) * (A₂ * s ^ q) * ((s ^ 2)⁻¹ * s ^ 2) ^ 2 := by ring
      _ = (G ^ 2 * s ^ 4) * (A₂ * s ^ q) := by rw [hinv, one_pow, mul_one]
      _ ≤ C * (A₂ * s ^ q) := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = A₂ * C * s ^ q := by ring
  have t1 : G ^ 2 * X₁ ≤ A₁ * C * s ^ q :=
    calc G ^ 2 * X₁ ≤ G ^ 2 * (A₁ * s ^ (q + 8)) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ = (G ^ 2 * s ^ 4) * (A₁ * s ^ q * s ^ 4) := by ring
      _ ≤ C * (A₁ * s ^ q * s ^ 4) := mul_le_mul_of_nonneg_right hG (by positivity)
      _ = A₁ * C * s ^ q * s ^ 4 := by ring
      _ ≤ A₁ * C * s ^ q * 1 := mul_le_mul_of_nonneg_left hs4 (by positivity)
      _ = A₁ * C * s ^ q := mul_one _
  linarith

/-- Away from a positive phase gap, every prescribed finite collection of generator
powers of a Gaussian residual decays at every prescribed polynomial rate. -/
theorem exists_compact_bound_iterate_gaussian_residual_offDiagonal (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ₁ σ₂ : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ₁ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ₁ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    (hσ₂ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ₂ z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    {c : ℝ} (hc : 0 < c) (hec : ∀ z ∈ C, c ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4)
    (r q : ℕ) (R : P → ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (hR : ∀ z ∈ U, 0 < τ z.1 → R z.1 z.2 =
      ((4 * Real.pi * τ z.1) ^ (-d / 2) * (τ z.1 ^ 2)⁻¹) •
          (Real.exp (-e z.1 z.2 / (2 * τ z.1)) • σ₂ z.1 z.2) -
        (fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x)) (fun x => (4 * Real.pi * τ z.1) ^ (-d / 2) •
          (Real.exp (-e z.1 x / (2 * τ z.1)) • σ₁ z.1 x)) z.2) :
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc (0 : ℝ) 1 → ∀ j ≤ r,
      metricExteriorInnerAt g z.2 ((((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x)))^[j]) (R z.1) z.2)
        ((((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x - K x (σ x)))^[j]) (R z.1) z.2) ≤ A * τ z.1 ^ q := by
  obtain ⟨A₁, hA₁, hb₁⟩ :=
    exists_compact_bound_iterate_formHeatOperator_gaussian_offDiagonalDeg
      g hU he hτ hσ₁ hC hCU hc hec (r + 1) 0 ((q + 8 : ℕ) : ℝ) 1
  obtain ⟨A₂, hA₂, hb₂⟩ :=
    exists_compact_bound_iterate_formHeatOperator_gaussian_offDiagonalDeg
      g hU he hτ hσ₂ hC hCU hc hec r 0 ((q + 8 : ℕ) : ℝ) 1
  have hC0 : (0 : ℝ) ≤ (4 * Real.pi) ^ (-d) := Real.rpow_nonneg (by positivity) _
  refine ⟨(2 * A₂ + 2 * A₁) * (4 * Real.pi) ^ (-d), mul_nonneg (by positivity) hC0, ?_⟩
  intro z hz ht j hj
  let S : Set M := {x | (z.1, x) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
  have hzS : z.2 ∈ S := hCU hz
  have heS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) S :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hσ₁S : SmoothOn(σ₁ z.1, S) :=
    hσ₁.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hσ₂S : SmoothOn(σ₂ z.1, S) :=
    hσ₂.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  let u₁ : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ :=
    fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ₁ z.1 x
  let u₂ : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ :=
    fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ₂ z.1 x
  have hu₁ : SmoothOn(u₁, S) := smoothOn_gaussian_smul_DGaussianColumnResidualBound heS (τ z.1) hσ₁S
  have hu₂ : SmoothOn(u₂, S) := smoothOn_gaussian_smul_DGaussianColumnResidualBound heS (τ z.1) hσ₂S
  have h₁ : τ z.1 ^ (0 : ℝ) * metricExteriorInnerAt g z.2 (((heatGen_DGaussianColumnResidualBound K g)^[j + 1]) u₁ z.2)
      (((heatGen_DGaussianColumnResidualBound K g)^[j + 1]) u₁ z.2) ≤ A₁ * τ z.1 ^ ((q + 8 : ℕ) : ℝ) :=
    hb₁ z hz ht (j + 1) (by omega)
  have h₂ : τ z.1 ^ (0 : ℝ) * metricExteriorInnerAt g z.2 (((heatGen_DGaussianColumnResidualBound K g)^[j]) u₂ z.2)
      (((heatGen_DGaussianColumnResidualBound K g)^[j]) u₂ z.2) ≤ A₂ * τ z.1 ^ ((q + 8 : ℕ) : ℝ) :=
    hb₂ z hz ht j hj
  rw [Real.rpow_zero, one_mul, Real.rpow_natCast] at h₁ h₂
  have hGu : SmoothOn((4 * Real.pi * τ z.1) ^ (-d / 2) • u₁, S) :=
    (contMDiffOn_const (c := (4 * Real.pi * τ z.1) ^ (-d / 2))).smul_section hu₁
  have hLu : SmoothOn(heatGen_DGaussianColumnResidualBound K g ((4 * Real.pi * τ z.1) ^ (-d / 2) • u₁), S) :=
    heatGen_iterate_smoothOn_DGaussianColumnResidualBound g hS hGu 1
  have hLj : ((heatGen_DGaussianColumnResidualBound K g)^[j]) (heatGen_DGaussianColumnResidualBound K g ((4 * Real.pi * τ z.1) ^ (-d / 2) • u₁)) z.2 =
      (4 * Real.pi * τ z.1) ^ (-d / 2) • ((heatGen_DGaussianColumnResidualBound K g)^[j + 1]) u₁ z.2 :=
    heatGen_iterate_eq_smul_of_eqOn_DGaussianColumnResidualBound g hS hu₁ ((4 * Real.pi * τ z.1) ^ (-d / 2))
      (r := (4 * Real.pi * τ z.1) ^ (-d / 2) • u₁) (fun _ _ => rfl) (j + 1) hzS
  have hid : ((heatGen_DGaussianColumnResidualBound K g)^[j]) (R z.1) z.2 =
      ((4 * Real.pi * τ z.1) ^ (-d / 2) * (τ z.1 ^ 2)⁻¹) • ((heatGen_DGaussianColumnResidualBound K g)^[j]) u₂ z.2 -
        (4 * Real.pi * τ z.1) ^ (-d / 2) • ((heatGen_DGaussianColumnResidualBound K g)^[j + 1]) u₁ z.2 := by
    rw [← hLj]
    exact heatGen_iterate_eq_smul_sub_of_eqOn_DGaussianColumnResidualBound g hS hu₂ hLu _
      (fun y hy => hR (z.1, y) hy ht.1) j hzS
  rw [hid]
  refine (inner_sub_self_le_DGaussianColumnResidualBound g z.2 _ _).trans ?_
  rw [inner_smul_self_DGaussianColumnResidualBound, inner_smul_self_DGaussianColumnResidualBound]
  exact far_rate_arith q ht.1 ht.2 (gaussPref_sq_mul_le_DGaussianColumnResidualBound hd ht.1 ht.2) hC0 hA₁ hA₂ h₁ h₂


end Parameter

/-! ### The Gaussian column over the time parameter -/

/-- The polynomial part of the column. -/
private def colPolyOne_DGaussianColumnResidualBound (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ)
    (s : ℝ) (y : M) : TangentSpace I y [⋀^Fin m]→L[ℝ] ℝ :=
  ∑ k ∈ Finset.range (N + 1), s ^ k • b k y

/-- The polynomial part of `s²` times the time derivative of the column. -/
private def colPolyTwo_DGaussianColumnResidualBound (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ)
    (s : ℝ) (y : M) : TangentSpace I y [⋀^Fin m]→L[ℝ] ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ((e y / 2 - d / 2 * s) * s ^ k + s ^ 2 * ((k : ℝ) * s ^ (k - 1))) • b k y

/-- The fibrewise time derivative of the column. -/
private def colDeriv_DGaussianColumnResidualBound (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ)
    (s : ℝ) (q : M) : TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ :=
  ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
    ((e q / (2 * s ^ 2) - d / (2 * s)) • (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
      ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q)

/-- The heat residual of the column. -/
private def colResidual_DGaussianColumnResidualBound (K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)) (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ)
    (s : ℝ) (q : M) : TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ :=
  colDeriv_DGaussianColumnResidualBound d e b N s q - heatGen_DGaussianColumnResidualBound K g (bundleGaussianPolynomial d e b N s) q

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem bundleGaussianPolynomial_eq_smul_DGaussianColumnResidualBound (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) :
    bundleGaussianPolynomial d e b N s = fun x =>
      (4 * Real.pi * s) ^ (-d / 2) • (Real.exp (-e x / (2 * s)) • colPolyOne_DGaussianColumnResidualBound b N s x) := by
  funext y
  change ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e y / (2 * s))) •
      (∑ k ∈ Finset.range (N + 1), s ^ k • b k y) = _
  exact mul_smul _ _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem colPolyTwo_eq_DGaussianColumnResidualBound (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ) {s : ℝ} (hs : s ≠ 0)
    (q : M) :
    colPolyTwo_DGaussianColumnResidualBound d e b N s q = s ^ 2 • ((e q / (2 * s ^ 2) - d / (2 * s)) •
      (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) := by
  unfold colPolyTwo_DGaussianColumnResidualBound
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, ← add_smul, smul_smul]
  congr 1
  field_simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem colDeriv_eq_DGaussianColumnResidualBound (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ) {s : ℝ} (hs : s ≠ 0)
    (q : M) :
    colDeriv_DGaussianColumnResidualBound d e b N s q = ((4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹) •
      (Real.exp (-e q / (2 * s)) • colPolyTwo_DGaussianColumnResidualBound d e b N s q) := by
  have hinv : (s ^ 2)⁻¹ * s ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hs)
  rw [colPolyTwo_eq_DGaussianColumnResidualBound d e b N hs q, smul_smul, smul_smul]
  unfold colDeriv_DGaussianColumnResidualBound
  congr 1
  calc (4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))
      = (4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s)) * ((s ^ 2)⁻¹ * s ^ 2) := by
        rw [hinv, mul_one]
    _ = (4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹ * Real.exp (-e q / (2 * s)) * s ^ 2 := by
        ring

omit [I.Boundaryless] in
private theorem colResidual_eq_DGaussianColumnResidualBound (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ) {s : ℝ} (hs : 0 < s)
    (q : M) :
    colResidual_DGaussianColumnResidualBound K g d e b N s q =
      ((4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹) •
          (Real.exp (-e q / (2 * s)) • colPolyTwo_DGaussianColumnResidualBound d e b N s q) -
        heatGen_DGaussianColumnResidualBound K g (fun x => (4 * Real.pi * s) ^ (-d / 2) •
          (Real.exp (-e x / (2 * s)) • colPolyOne_DGaussianColumnResidualBound b N s x)) q := by
  unfold colResidual_DGaussianColumnResidualBound
  rw [colDeriv_eq_DGaussianColumnResidualBound d e b N hs.ne' q, bundleGaussianPolynomial_eq_smul_DGaussianColumnResidualBound d e b N s]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem jointSmooth_sum_smul_DGaussianColumnResidualBound
    {b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} (hb : ∀ k, Smooth(b k))
    (S : Finset ℕ) {c : ℕ → ℝ × M → ℝ}
    (hc : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (c k)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, ∑ k ∈ S, c k z • b k z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      univ :=
  (ContMDiff.sum_bundle contMDiff_snd S (fun k _ =>
    (hc k).smul_bundle ((hb k).comp contMDiff_snd))).contMDiffOn

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem smoothOn_colPolyOne_DGaussianColumnResidualBound
    {b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} (hb : ∀ k, Smooth(b k))
    (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, colPolyOne_DGaussianColumnResidualBound b N z.1 z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      univ :=
  jointSmooth_sum_smul_DGaussianColumnResidualBound hb (Finset.range (N + 1)) (c := fun k z => z.1 ^ k)
    (fun k => contMDiff_fst.pow k)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem smoothOn_colPolyTwo_DGaussianColumnResidualBound (d : ℝ) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    {b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} (hb : ∀ k, Smooth(b k))
    (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, colPolyTwo_DGaussianColumnResidualBound d e b N z.1 z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      univ :=
  jointSmooth_sum_smul_DGaussianColumnResidualBound hb (Finset.range (N + 1))
    (c := fun k z => (e z.2 / 2 - d / 2 * z.1) * z.1 ^ k +
      z.1 ^ 2 * ((k : ℝ) * z.1 ^ (k - 1)))
    (fun k => ((((he.comp contMDiff_snd).div_const 2).sub
      (contMDiff_const.mul contMDiff_fst)).mul (contMDiff_fst.pow k)).add
        ((contMDiff_fst.pow 2).mul (contMDiff_const.mul (contMDiff_fst.pow (k - 1)))))

private theorem colResidual_smoothOn_DGaussianColumnResidualBound (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    {b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} (hb : ∀ k, Smooth(b k))
    (d : ℝ) (N : ℕ) {s : ℝ} (hs : 0 < s) : SmoothOn(colResidual_DGaussianColumnResidualBound K g d e b N s, univ) := by
  have h1 : SmoothOn(colPolyOne_DGaussianColumnResidualBound b N s, univ) :=
    (smoothOn_colPolyOne_DGaussianColumnResidualBound hb N).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => mem_univ _)
  have h2 : SmoothOn(colPolyTwo_DGaussianColumnResidualBound d e b N s, univ) :=
    (smoothOn_colPolyTwo_DGaussianColumnResidualBound d he hb N).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => mem_univ _)
  have hu₁ : SmoothOn(fun x => Real.exp (-e x / (2 * s)) • colPolyOne_DGaussianColumnResidualBound b N s x, univ) :=
    smoothOn_gaussian_smul_DGaussianColumnResidualBound he.contMDiffOn s h1
  have hu₂ : SmoothOn(fun x => Real.exp (-e x / (2 * s)) • colPolyTwo_DGaussianColumnResidualBound d e b N s x, univ) :=
    smoothOn_gaussian_smul_DGaussianColumnResidualBound he.contMDiffOn s h2
  have hGu : SmoothOn(fun x => (4 * Real.pi * s) ^ (-d / 2) •
      (Real.exp (-e x / (2 * s)) • colPolyOne_DGaussianColumnResidualBound b N s x), univ) :=
    (contMDiffOn_const (c := (4 * Real.pi * s) ^ (-d / 2))).smul_section hu₁
  have hL : SmoothOn(heatGen_DGaussianColumnResidualBound K g (fun x => (4 * Real.pi * s) ^ (-d / 2) •
      (Real.exp (-e x / (2 * s)) • colPolyOne_DGaussianColumnResidualBound b N s x)), univ) :=
    heatGen_iterate_smoothOn_DGaussianColumnResidualBound g isOpen_univ hGu 1
  have hau : SmoothOn(fun x => ((4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹) •
      (Real.exp (-e x / (2 * s)) • colPolyTwo_DGaussianColumnResidualBound d e b N s x), univ) :=
    (contMDiffOn_const (c := (4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹)).smul_section hu₂
  refine (hau.sub_section hL).congr (fun y _ => ?_)
  exact congrArg (fun v => (TotalSpace.mk y v : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
    (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (colResidual_eq_DGaussianColumnResidualBound g d e b N hs y)

private theorem core_bound_DGaussianColumnResidualBound (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ q, 0 ≤ e q)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (hb : ∀ k, Smooth(b k))
    {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    {W K₁ K₂ : Set M} (hW : IsOpen W) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁W : K₁ ⊆ W) (hcover : K₁ ∪ K₂ = univ) {c : ℝ} (hc : 0 < c)
    (hec : ∀ q ∈ K₂, c ≤ e q)
    (hres : ∀ q ∈ W, ∀ s : ℝ, 0 < s → colResidual_DGaussianColumnResidualBound K g d e b N s q =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        heatGen_DGaussianColumnResidualBound K g (b N) q) :
    ∃ A ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (colResidual_DGaussianColumnResidualBound K g d e b N s q)
        (colResidual_DGaussianColumnResidualBound K g d e b N s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q (heatGen_DGaussianColumnResidualBound K g (colResidual_DGaussianColumnResidualBound K g d e b N s) q)
        (heatGen_DGaussianColumnResidualBound K g (colResidual_DGaussianColumnResidualBound K g d e b N s) q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q (heatGen_DGaussianColumnResidualBound K g (heatGen_DGaussianColumnResidualBound K g (colResidual_DGaussianColumnResidualBound K g d e b N s)) q)
        (heatGen_DGaussianColumnResidualBound K g (heatGen_DGaussianColumnResidualBound K g (colResidual_DGaussianColumnResidualBound K g d e b N s)) q) ≤ A := by
  have he' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun (_ : ℝ) (x : M) => e x)) univ :=
    (he.comp contMDiff_snd).contMDiffOn
  have hρ : Smooth(heatGen_DGaussianColumnResidualBound K g (b N)) :=
    contMDiffOn_univ.mp (heatGen_iterate_smoothOn_DGaussianColumnResidualBound g isOpen_univ (hb N).contMDiffOn 1)
  have hρ' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, heatGen_DGaussianColumnResidualBound K g (b N) z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (univ ×ˢ W) :=
    (hρ.comp contMDiff_snd).contMDiffOn
  obtain ⟨A₁, hA₁, h₁⟩ := near_bound_DGaussianColumnResidualBound (IP := 𝓘(ℝ, ℝ)) g (isOpen_univ.prod hW)
    (e := fun _ x => e x) (τ := fun s => s) (he'.mono (subset_univ _)) contMDiff_id
    (ρ := fun _ => heatGen_DGaussianColumnResidualBound K g (b N)) hρ' (C := Icc (0 : ℝ) 1 ×ˢ K₁)
    (isCompact_Icc.prod hK₁) (prod_mono (subset_univ _) hK₁W) (fun z _ => he0 z.2) hd hN
    (colResidual_DGaussianColumnResidualBound K g d e b N) (fun z hz ht => hres z.2 hz.2 z.1 ht)
  obtain ⟨A₂, hA₂, h₂⟩ := far_bound_DGaussianColumnResidualBound (IP := 𝓘(ℝ, ℝ)) g isOpen_univ
    (e := fun _ x => e x) (τ := fun s => s) he' contMDiff_id
    (smoothOn_colPolyOne_DGaussianColumnResidualBound hb N) (smoothOn_colPolyTwo_DGaussianColumnResidualBound d he hb N)
    (C := Icc (0 : ℝ) 1 ×ˢ K₂) (isCompact_Icc.prod hK₂) (subset_univ _) hc
    (fun z hz => hec z.2 hz.2) hd (colResidual_DGaussianColumnResidualBound K g d e b N)
    (fun z _ ht => colResidual_eq_DGaussianColumnResidualBound g d e b N ht z.2)
  refine ⟨A₁ + A₂, add_nonneg hA₁ hA₂, ?_⟩
  intro s hs q
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have hp4 : (0 : ℝ) ≤ s ^ 4 := by positivity
  have hq : q ∈ K₁ ∪ K₂ := by rw [hcover]; exact mem_univ q
  rcases hq with hq | hq
  · have hz : ((s, q) : ℝ × M) ∈ Icc (0 : ℝ) 1 ×ˢ K₁ := ⟨⟨hs.1.le, hs.2⟩, hq⟩
    obtain ⟨a0, a1, a2⟩ := near_split_DGaussianColumnResidualBound hs.1 hs.2 hA₁ (h₁ (s, q) hz hs 0 (by norm_num))
      (h₁ (s, q) hz hs 1 (by norm_num)) (h₁ (s, q) hz hs 2 le_rfl)
    exact ⟨a0.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) hp4),
      a1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) hp4),
      a2.trans (le_add_of_nonneg_right hA₂)⟩
  · have hz : ((s, q) : ℝ × M) ∈ Icc (0 : ℝ) 1 ×ˢ K₂ := ⟨⟨hs.1.le, hs.2⟩, hq⟩
    have b0 := h₂ (s, q) hz hs 0 (by norm_num)
    have b1 := h₂ (s, q) hz hs 1 (by norm_num)
    have b2 := h₂ (s, q) hz hs 2 le_rfl
    exact ⟨b0.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁) hp4),
      b1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁) hp4),
      (b2.trans (mul_le_of_le_one_right hA₂ hs4)).trans (le_add_of_nonneg_left hA₁)⟩

private theorem shifted_bound_DGaussianColumnResidualBound (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ q, 0 ≤ e q)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (hb : ∀ k, Smooth(b k))
    {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    {W K₁ K₂ : Set M} (hW : IsOpen W) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁W : K₁ ⊆ W) (hcover : K₁ ∪ K₂ = univ) {c : ℝ} (hc : 0 < c)
    (hec : ∀ q ∈ K₂, c ≤ e q) (c₀ : ℝ)
    (hres : ∀ q ∈ W, ∀ s : ℝ, 0 < s → colResidual_DGaussianColumnResidualBound K g d e b N s q =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        heatGen_DGaussianColumnResidualBound K g (b N) q) :
    ∃ A ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (colResidual_DGaussianColumnResidualBound K g d e b N s q)
        (colResidual_DGaussianColumnResidualBound K g d e b N s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q
        (((fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
          c₀ • σ x - heatGen_DGaussianColumnResidualBound K g σ x)^[2]) (colResidual_DGaussianColumnResidualBound K g d e b N s) q)
        (((fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
          c₀ • σ x - heatGen_DGaussianColumnResidualBound K g σ x)^[2]) (colResidual_DGaussianColumnResidualBound K g d e b N s) q) ≤ A := by
  obtain ⟨A, hA, h⟩ := core_bound_DGaussianColumnResidualBound g he he0 b hb hd hN hW hK₁ hK₂ hK₁W hcover hc hec hres
  have hfac : (1 : ℝ) ≤ 4 * c₀ ^ 4 + 8 * c₀ ^ 2 + 4 := by
    nlinarith [sq_nonneg c₀, sq_nonneg (c₀ ^ 2)]
  refine ⟨A * (4 * c₀ ^ 4 + 8 * c₀ ^ 2 + 4), mul_nonneg hA (by positivity), ?_⟩
  intro s hs q
  obtain ⟨h0, h1, h2⟩ := h s hs q
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have hr : SmoothOn(colResidual_DGaussianColumnResidualBound K g d e b N s, univ) :=
    colResidual_smoothOn_DGaussianColumnResidualBound g he hb d N hs.1
  have hLr : SmoothOn(heatGen_DGaussianColumnResidualBound K g (colResidual_DGaussianColumnResidualBound K g d e b N s), univ) :=
    heatGen_iterate_smoothOn_DGaussianColumnResidualBound g isOpen_univ hr 1
  set r := colResidual_DGaussianColumnResidualBound K g d e b N s with hrdef
  refine ⟨h0.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA hfac)
    (by positivity)), ?_⟩
  have hL : heatGen_DGaussianColumnResidualBound K g (fun x => c₀ • r x - heatGen_DGaussianColumnResidualBound K g r x) q =
      c₀ • heatGen_DGaussianColumnResidualBound K g r q - heatGen_DGaussianColumnResidualBound K g (heatGen_DGaussianColumnResidualBound K g r) q :=
    heatGen_iterate_eq_smul_sub_of_eqOn_DGaussianColumnResidualBound g isOpen_univ hr hLr c₀ (fun _ _ => rfl) 1
      (mem_univ q)
  have hexp : ((fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      c₀ • σ x - heatGen_DGaussianColumnResidualBound K g σ x)^[2]) r q =
      c₀ • (c₀ • r q - heatGen_DGaussianColumnResidualBound K g r q) - (c₀ • heatGen_DGaussianColumnResidualBound K g r q - heatGen_DGaussianColumnResidualBound K g (heatGen_DGaussianColumnResidualBound K g r) q) := by
    rw [← hL]
    rfl
  rw [hexp]
  have hT := inner_sub_self_le_DGaussianColumnResidualBound g q (c₀ • (c₀ • r q - heatGen_DGaussianColumnResidualBound K g r q))
    (c₀ • heatGen_DGaussianColumnResidualBound K g r q - heatGen_DGaussianColumnResidualBound K g (heatGen_DGaussianColumnResidualBound K g r) q)
  have hx := inner_sub_self_le_DGaussianColumnResidualBound g q (c₀ • r q) (heatGen_DGaussianColumnResidualBound K g r q)
  have hy := inner_sub_self_le_DGaussianColumnResidualBound g q (c₀ • heatGen_DGaussianColumnResidualBound K g r q) (heatGen_DGaussianColumnResidualBound K g (heatGen_DGaussianColumnResidualBound K g r) q)
  rw [inner_smul_self_DGaussianColumnResidualBound] at hT hx hy
  exact shift_arith_DGaussianColumnResidualBound (h0.trans (mul_le_of_le_one_right hA hs4))
    (h1.trans (mul_le_of_le_one_right hA hs4)) h2 hx hy hT

/-- **Pointwise bounds for the heat residual and its first two generator powers.**
Let `e ≥ 0` be a global smooth phase, `b k` global smooth two-form sections,
`d ≤ 4` and `6 ≤ N`. Let `R s = P' s - L (P s)` be the heat residual of the Gaussian
column `P s = bundleGaussianPolynomial d e b N s` with its explicit time derivative
`P' s`. If `R s` is the single Gaussian source `-((4πs)^(-d/2) exp(-e/(2s)) s^N) • L (b N)`
on an open set `W ⊇ K₁`, and `e ≥ c > 0` on `K₂`, where the compact sets `K₁`, `K₂`
cover the manifold, then `|R s|² ≤ A s⁴`, `|L (R s)|² ≤ A s⁴` and `|L (L (R s))|² ≤ A`
uniformly for `0 < s ≤ 1`. -/
theorem exists_bound_iterate_gaussianColumn_heatResidualDeg
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ q, 0 ≤ e q)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (hb : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, b k x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))))
    {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    {W K₁ K₂ : Set M} (hW : IsOpen W) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁W : K₁ ⊆ W) (hcover : K₁ ∪ K₂ = univ) {c : ℝ} (hc : 0 < c)
    (hec : ∀ q ∈ K₂, c ≤ e q) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
        K x (σ x)
    let R := fun (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
        ((e q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) -
        L (bundleGaussianPolynomial d e b N s) q
    (∀ q ∈ W, ∀ s : ℝ, 0 < s → R s q =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        L (b N) q) →
    ∃ A ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (R s q) (R s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q (L (R s) q) (L (R s) q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q (L (L (R s)) q) (L (L (R s)) q) ≤ A := by
  intro L R hres
  exact core_bound_DGaussianColumnResidualBound g he he0 b hb hd hN hW hK₁ hK₂ hK₁W hcover hc hec hres

/-- **Pointwise bounds for the heat residual of a Gaussian column of sections.**
In the situation of `exists_bound_iterate_gaussianColumn_heatResidualDeg`, for every real
shift `c₀` the residual `R s` satisfies `|R s|² ≤ A s⁴` and
`|(c₀ - L)² (R s)|² ≤ A` uniformly for `0 < s ≤ 1`. -/
theorem exists_bound_gaussianColumn_heatResidual_of_sectionsDeg
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ q, 0 ≤ e q)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (hb : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, b k x⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))))
    {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    {W K₁ K₂ : Set M} (hW : IsOpen W) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁W : K₁ ⊆ W) (hcover : K₁ ∪ K₂ = univ) {c : ℝ} (hc : 0 < c)
    (hec : ∀ q ∈ K₂, c ≤ e q) (c₀ : ℝ) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
        K x (σ x)
    let R := fun (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
        ((e q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) -
        L (bundleGaussianPolynomial d e b N s) q
    let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      c₀ • σ x - L σ x
    (∀ q ∈ W, ∀ s : ℝ, 0 < s → R s q =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        L (b N) q) →
    ∃ A ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (R s q) (R s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q ((Λ₀^[2]) (R s) q) ((Λ₀^[2]) (R s) q) ≤ A := by
  intro L R Λ₀ hres
  exact shifted_bound_DGaussianColumnResidualBound g he he0 b hb hd hN hW hK₁ hK₂ hK₁W hcover hc hec c₀ hres

/-- **Pointwise bounds for the heat residual of a Gaussian column of two-forms.**
Let `e ≥ 0` be a global smooth phase, `β k` global smooth two-forms, `d ≤ 4` and
`6 ≤ N`. Let `R s = P' s - L (P s)` be the heat residual of the Gaussian column
`P s = bundleGaussianPolynomial d e β N s` with its explicit time derivative `P' s`.
If `R s` is the single Gaussian source `-((4πs)^(-d/2) exp(-e/(2s)) s^N) • L (β N)` on
an open set `W ⊇ K₁`, and `e ≥ c > 0` on `K₂`, where the compact sets `K₁`, `K₂` cover
the manifold, then for every real shift `c₀` one has `|R s|² ≤ A s⁴` and
`|(c₀ - L)² (R s)|² ≤ A` uniformly for `0 < s ≤ 1`. -/
theorem exists_bound_gaussianColumn_heatResidualDeg
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ q, 0 ≤ e q)
    (β : ℕ → DifferentialForm I M m)
    {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    {W K₁ K₂ : Set M} (hW : IsOpen W) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁W : K₁ ⊆ W) (hcover : K₁ ∪ K₂ = univ) {c : ℝ} (hc : 0 < c)
    (hec : ∀ q ∈ K₂, c ≤ e q) (c₀ : ℝ) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
        K x (σ x)
    let b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ := fun k x => β k x
    let R := fun (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
        ((e q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) -
        L (bundleGaussianPolynomial d e b N s) q
    let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      c₀ • σ x - L σ x
    (∀ q ∈ W, ∀ s : ℝ, 0 < s → R s q =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        L (b N) q) →
    ∃ A ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (R s q) (R s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q ((Λ₀^[2]) (R s) q) ((Λ₀^[2]) (R s) q) ≤ A := by
  intro L b R Λ₀ hres
  exact shifted_bound_DGaussianColumnResidualBound g he he0 b (fun k => (β k).contMDiff) hd hN hW hK₁ hK₂ hK₁W hcover
    hc hec c₀ hres

end PortDegGaussianColumnResidualBound


section PortDegGaussianColumnResidualBoundParameter
open Bundle CovariantDerivative Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology BigOperators

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
variable {K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)}
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (m : ℕ) : FiniteDimensional ℝ (E [⋀^Fin m]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := m)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-! ### Iterates of a connection Laplacian with potential on an open set -/
section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private theorem iterate_smoothOn_DGaussianColumnResidualBoundParameter
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U) (j : ℕ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (T% ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] σ)) U := by
  have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z : ℝ × M => (⟨z.2, σ z.2⟩ : TotalSpace F V)) (univ ×ˢ U) :=
    hσ.comp contMDiffOn_snd (fun _ hz => hz.2)
  have h := contMDiffOn_iterate_rawBundleConnLap_sub_partial (IP := 𝓘(ℝ, ℝ))
    g cov hc K hK (isOpen_univ.prod hU) (σ := fun _ => σ) hp j
  exact h.comp ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_id)
    (fun _ hx => ⟨mem_univ _, hx⟩)

private theorem iterate_congr_on_DGaussianColumnResidualBoundParameter
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ τ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U)
    (hστ : ∀ y ∈ U, σ y = τ y) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] σ) q =
      ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] τ) q := by
  let L := fun (s : ∀ x, V x) x => rawBundleConnLap g cov s x - K x (s x)
  have hs (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) σ)) U :=
    iterate_smoothOn_DGaussianColumnResidualBoundParameter g cov hc K hK hU hσ j
  change ((L^[j]) σ) q = ((L^[j]) τ) q
  induction j generalizing q with
  | zero => exact hστ q hq
  | succ j ih =>
    have heq : ∀ᶠ y in 𝓝 q, ((L^[j]) σ) y = ((L^[j]) τ) y := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact ih hy
    have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hc
      (((hs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    simp only [Function.iterate_succ_apply']
    change rawBundleConnLap g cov ((L^[j]) σ) q - K q (((L^[j]) σ) q) =
      rawBundleConnLap g cov ((L^[j]) τ) q - K q (((L^[j]) τ) q)
    rw [hlap, ih hq]

private theorem iterate_add_on_DGaussianColumnResidualBoundParameter
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ τ : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U)
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% τ) U) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] (σ + τ)) q =
      ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] σ) q +
        ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] τ) q := by
  let L := fun (s : ∀ x, V x) x => rawBundleConnLap g cov s x - K x (s x)
  have hs (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) σ)) U :=
    iterate_smoothOn_DGaussianColumnResidualBoundParameter g cov hc K hK hU hσ j
  have ht (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) τ)) U :=
    iterate_smoothOn_DGaussianColumnResidualBoundParameter g cov hc K hK hU hτ j
  have hst (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) (σ + τ))) U :=
    iterate_smoothOn_DGaussianColumnResidualBoundParameter g cov hc K hK hU (hσ.add_section hτ) j
  change ((L^[j]) (σ + τ)) q = ((L^[j]) σ) q + ((L^[j]) τ) q
  induction j generalizing q with
  | zero => rfl
  | succ j ih =>
    have heq : ∀ᶠ y in 𝓝 q, ((L^[j]) (σ + τ)) y = ((L^[j]) σ + (L^[j]) τ) y := by
      filter_upwards [hU.mem_nhds hq] with y hy
      exact ih hy
    have hlap := rawBundleConnLap_congr_of_eventuallyEq g cov hc
      (((hst j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    simp only [Function.iterate_succ_apply']
    change rawBundleConnLap g cov ((L^[j]) (σ + τ)) q - K q (((L^[j]) (σ + τ)) q) =
      (rawBundleConnLap g cov ((L^[j]) σ) q - K q (((L^[j]) σ) q)) +
        (rawBundleConnLap g cov ((L^[j]) τ) q - K q (((L^[j]) τ) q))
    rw [hlap, ih hq, rawBundleConnLap_add_at g cov hc
      (((hs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp))
      (((ht j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)), map_add]
    abel

private theorem iterate_eq_smul_sub_of_eqOn_DGaussianColumnResidualBoundParameter
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (hc : ContMDiffCovariantDerivative cov ∞) (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set M} (hU : IsOpen U) {σ τ r : ∀ x, V x}
    (hσ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% σ) U)
    (hτ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% τ) U) (a : ℝ)
    (hr : ∀ y ∈ U, r y = a • σ y - τ y) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] r) q =
      a • ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] σ) q -
        ((fun s x => rawBundleConnLap g cov s x - K x (s x))^[j] τ) q := by
  let L := fun (s : ∀ x, V x) x => rawBundleConnLap g cov s x - K x (s x)
  have hσ' : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% (a • σ)) U :=
    (contMDiffOn_const (c := a)).smul_section hσ
  have hτ' : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((-1 : ℝ) • τ)) U :=
    (contMDiffOn_const (c := (-1 : ℝ))).smul_section hτ
  have hcongr : ((L^[j]) (a • σ + (-1 : ℝ) • τ)) q = ((L^[j]) r) q :=
    iterate_congr_on_DGaussianColumnResidualBoundParameter g cov hc K hK hU (hσ'.add_section hτ') (fun y hy => by
      rw [hr y hy]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_one_smul,
        sub_eq_add_neg]) j hq
  have hadd : ((L^[j]) (a • σ + (-1 : ℝ) • τ)) q =
      ((L^[j]) (a • σ)) q + ((L^[j]) ((-1 : ℝ) • τ)) q :=
    iterate_add_on_DGaussianColumnResidualBoundParameter g cov hc K hK hU hσ' hτ' j hq
  have h1 : ((L^[j]) (a • σ)) q = a • ((L^[j]) σ) q :=
    iterate_rawBundleConnLap_sub_const_smul g cov hc K hK hU hσ a j hq
  have h2 : ((L^[j]) ((-1 : ℝ) • τ)) q = (-1 : ℝ) • ((L^[j]) τ) q :=
    iterate_rawBundleConnLap_sub_const_smul g cov hc K hK hU hτ (-1) j hq
  change ((L^[j]) r) q = a • ((L^[j]) σ) q - ((L^[j]) τ) q
  rw [← hcongr, hadd, h1, h2, neg_one_smul ℝ, sub_eq_add_neg]

end General

/-! ### The two-form heat generator -/

local notation "SmoothOn(" σ ", " U ")" =>
  ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x => (TotalSpace.mk x (σ x) : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
      (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) U

/-- The pointwise heat generator on raw two-form sections. -/
private abbrev heatGen_DGaussianColumnResidualBoundParameter (K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)) (g : SmoothRiemannianMetric I M)
    (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) :
    TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ :=
  rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
    K x (σ x)

private theorem heatGen_iterate_smoothOn_DGaussianColumnResidualBoundParameter (g : SmoothRiemannianMetric I M) {U : Set M}
    (hU : IsOpen U) {σ : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : SmoothOn(σ, U)) (j : ℕ) : SmoothOn(((heatGen_DGaussianColumnResidualBoundParameter K g)^[j]) σ, U) :=
  iterate_smoothOn_DGaussianColumnResidualBoundParameter g ((LeviCivita g).alternating m) inferInstance
    K K.contMDiff hU hσ j

private theorem heatGen_iterate_eq_smul_sub_of_eqOn_DGaussianColumnResidualBoundParameter (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {σ τ r : ∀ x, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hσ : SmoothOn(σ, U)) (hτ : SmoothOn(τ, U)) (a : ℝ)
    (hr : ∀ y ∈ U, r y = a • σ y - τ y) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((heatGen_DGaussianColumnResidualBoundParameter K g)^[j]) r q = a • ((heatGen_DGaussianColumnResidualBoundParameter K g)^[j]) σ q - ((heatGen_DGaussianColumnResidualBoundParameter K g)^[j]) τ q :=
  iterate_eq_smul_sub_of_eqOn_DGaussianColumnResidualBoundParameter g ((LeviCivita g).alternating m) inferInstance
    K K.contMDiff
    hU hσ hτ a hr j hq

/-! ### Fibre norm algebra and scalar estimates -/

omit [T2Space M] [I.Boundaryless] in
private theorem inner_smul_self_DGaussianColumnResidualBoundParameter {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (r • α) (r • α) = r ^ 2 * metricExteriorInnerAt g x α α := by
  rw [metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm g x α (r • α),
    metricExteriorInnerAt_smul_left]
  ring

omit [T2Space M] [I.Boundaryless] in
private theorem inner_sub_self_le_DGaussianColumnResidualBoundParameter {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (α - β) (α - β) ≤
      2 * metricExteriorInnerAt g x α α + 2 * metricExteriorInnerAt g x β β := by
  have hr : ∀ a b c : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ,
      metricExteriorInnerAt g x a (b + c) =
        metricExteriorInnerAt g x a b + metricExteriorInnerAt g x a c := by
    intro a b c
    rw [metricExteriorInnerAt_symm g x a (b + c), metricExteriorInnerAt_add_left,
      metricExteriorInnerAt_symm g x b a, metricExteriorInnerAt_symm g x c a]
  have hsr : ∀ (r : ℝ) (a b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ),
      metricExteriorInnerAt g x a (r • b) = r * metricExteriorInnerAt g x a b := by
    intro r a b
    rw [metricExteriorInnerAt_symm g x a (r • b), metricExteriorInnerAt_smul_left,
      metricExteriorInnerAt_symm g x b a]
  have hp := metricExteriorInnerAt_self_nonneg g x (α + β)
  have hm : α - β = α + (-1 : ℝ) • β := by rw [neg_one_smul ℝ β, sub_eq_add_neg]
  have hs := metricExteriorInnerAt_symm g x α β
  rw [hm]
  simp only [metricExteriorInnerAt_add_left, hr, metricExteriorInnerAt_smul_left, hsr] at hp ⊢
  linarith

private theorem near_split_DGaussianColumnResidualBoundParameter {s A n₀ n₁ n₂ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hA : 0 ≤ A)
    (h0 : s ^ (4 * 0) * n₀ ≤ A * s ^ 8) (h1 : s ^ (4 * 1) * n₁ ≤ A * s ^ 8)
    (h2 : s ^ (4 * 2) * n₂ ≤ A * s ^ 8) :
    n₀ ≤ A * s ^ 4 ∧ n₁ ≤ A * s ^ 4 ∧ n₂ ≤ A := by
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs0.le hs1
  have hp4 : 0 < s ^ 4 := by positivity
  have hp8 : 0 < s ^ 8 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · calc n₀ = s ^ (4 * 0) * n₀ := by norm_num
      _ ≤ A * s ^ 8 := h0
      _ = A * s ^ 4 * s ^ 4 := by ring
      _ ≤ A * s ^ 4 * 1 := mul_le_mul_of_nonneg_left hs4 (by positivity)
      _ = A * s ^ 4 := mul_one _
  · refine le_of_mul_le_mul_left (a := s ^ 4) ?_ hp4
    calc s ^ 4 * n₁ = s ^ (4 * 1) * n₁ := by norm_num
      _ ≤ A * s ^ 8 := h1
      _ = s ^ 4 * (A * s ^ 4) := by ring
  · refine le_of_mul_le_mul_left (a := s ^ 8) ?_ hp8
    calc s ^ 8 * n₂ = s ^ (4 * 2) * n₂ := by norm_num
      _ ≤ A * s ^ 8 := h2
      _ = s ^ 8 * A := by ring

private theorem shift_arith_DGaussianColumnResidualBoundParameter {c A n₀ n₁ n₂ x y T : ℝ} (h0 : n₀ ≤ A) (h1 : n₁ ≤ A)
    (h2 : n₂ ≤ A) (hx : x ≤ 2 * (c ^ 2 * n₀) + 2 * n₁)
    (hy : y ≤ 2 * (c ^ 2 * n₁) + 2 * n₂) (hT : T ≤ 2 * (c ^ 2 * x) + 2 * y) :
    T ≤ A * (4 * c ^ 4 + 8 * c ^ 2 + 4) := by
  have hc : 0 ≤ c ^ 2 := sq_nonneg c
  have h0' := mul_le_mul_of_nonneg_left h0 hc
  have h1' := mul_le_mul_of_nonneg_left h1 hc
  have hx' : x ≤ 2 * (c ^ 2 * A) + 2 * A := by linarith
  have hcx := mul_le_mul_of_nonneg_left hx' hc
  calc T ≤ 2 * (c ^ 2 * x) + 2 * y := hT
    _ ≤ 2 * (c ^ 2 * (2 * (c ^ 2 * A) + 2 * A)) + 2 * (2 * (c ^ 2 * A) + 2 * A) := by
      linarith
    _ = A * (4 * c ^ 4 + 8 * c ^ 2 + 4) := by ring

/-! ### The raw residual of a Gaussian column -/

/-- The raw heat residual `P' - (rawBundleConnLap P - K P)` of the bundle Gaussian polynomial
`P = bundleGaussianPolynomial d e a N s` with raw two-form coefficient sections `a`, where
`P'` is the explicit fibrewise time derivative of `P`. -/
private def rawResidual_DGaussianColumnResidualBoundParameter (K : ContMDiffSection I ((E [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℝ)) ∞
    (fun x : M => (TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) →L[ℝ] TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)) (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M) :
    TangentSpace I q [⋀^Fin m]→L[ℝ] ℝ :=
  ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
      ((e q / (2 * s ^ 2) - d / (2 * s)) • (∑ k ∈ Finset.range (N + 1), s ^ k • a k q) +
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • a k q) -
    (rawBundleConnLap g ((LeviCivita g).alternating m) (bundleGaussianPolynomial d e a N s) q -
      K q (bundleGaussianPolynomial d e a N s q))

private theorem smul_rearrange_DGaussianColumnResidualBoundParameter {V : Type*} [AddCommGroup V] [Module ℝ V] (G X A B t : ℝ)
    (S S' : V) (ht : t ≠ 0) (hA : A = t⁻¹ * B) :
    (G * X) • (A • S + S') = (G * t⁻¹) • (X • (B • S + t • S')) := by
  have h1 : G * X * (t⁻¹ * B) = G * t⁻¹ * (X * B) := by ring
  have h2 : G * X = G * t⁻¹ * (X * t) := by
    have h : t⁻¹ * t = 1 := inv_mul_cancel₀ ht
    calc G * X = G * X * (t⁻¹ * t) := by rw [h, mul_one]
      _ = G * t⁻¹ * (X * t) := by ring
  subst hA
  simp only [smul_add, smul_smul]
  rw [h1, ← h2]

omit [I.Boundaryless] in
/-- The far-region form of the raw residual: both terms carry the Gaussian factor of a
time-polynomial section. -/
private theorem rawResidual_eq_far_DGaussianColumnResidualBoundParameter (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (N : ℕ) {s : ℝ} (hs : 0 < s)
    (q : M) :
    rawResidual_DGaussianColumnResidualBoundParameter K g d e a N s q =
      ((4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹) •
          (Real.exp (-e q / (2 * s)) •
            ((e q / 2 - d / 2 * s) • (∑ k ∈ Finset.range (N + 1), s ^ k • a k q) +
              s ^ 2 • ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • a k q)) -
        heatGen_DGaussianColumnResidualBoundParameter K g (fun x => (4 * Real.pi * s) ^ (-d / 2) •
          (Real.exp (-e x / (2 * s)) • ∑ k ∈ Finset.range (N + 1), s ^ k • a k x)) q := by
  have hfun : bundleGaussianPolynomial d e a N s = fun x => (4 * Real.pi * s) ^ (-d / 2) •
      (Real.exp (-e x / (2 * s)) • ∑ k ∈ Finset.range (N + 1), s ^ k • a k x) := by
    funext x
    exact mul_smul _ _ _
  have hA : e q / (2 * s ^ 2) - d / (2 * s) = (s ^ 2)⁻¹ * (e q / 2 - d / 2 * s) := by
    field_simp
  have h1 := smul_rearrange_DGaussianColumnResidualBoundParameter ((4 * Real.pi * s) ^ (-d / 2)) (Real.exp (-e q / (2 * s)))
    (e q / (2 * s ^ 2) - d / (2 * s)) (e q / 2 - d / 2 * s) (s ^ 2)
    (∑ k ∈ Finset.range (N + 1), s ^ k • a k q)
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • a k q) (pow_ne_zero 2 hs.ne') hA
  have h2 : heatGen_DGaussianColumnResidualBoundParameter K g (bundleGaussianPolynomial d e a N s) q =
      heatGen_DGaussianColumnResidualBoundParameter K g (fun x => (4 * Real.pi * s) ^ (-d / 2) •
        (Real.exp (-e x / (2 * s)) • ∑ k ∈ Finset.range (N + 1), s ^ k • a k x)) q := by
    rw [hfun]
  exact congrArg₂ (· - ·) h1 h2

/-- For smooth data the raw residual is a smooth section. -/
private theorem smoothOn_rawResidual_DGaussianColumnResidualBoundParameter (g : SmoothRiemannianMetric I M) (d : ℝ) {e : M → ℝ}
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e univ)
    {a : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (ha : ∀ k ≤ N, SmoothOn(a k, univ)) (s : ℝ) :
    SmoothOn(rawResidual_DGaussianColumnResidualBoundParameter K g d e a N s, univ) := by
  have hsum : ∀ c : ℕ → ℝ,
      SmoothOn(fun x => ∑ k ∈ Finset.range (N + 1), c k • a k x, univ) := fun c =>
    ContMDiffOn.sum_section (t := fun k x => c k • a k x) (fun k hk =>
      (contMDiffOn_const (c := c k)).smul_section
        (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  have hw : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => (4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e x / (2 * s))) univ :=
    contMDiffOn_const.mul
      (Real.contDiff_exp.contMDiff.comp_contMDiffOn (he.neg.div_const (2 * s)))
  have hq : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun x => e x / (2 * s ^ 2) - d / (2 * s)) univ :=
    (he.div_const (2 * s ^ 2)).sub contMDiffOn_const
  have hP : SmoothOn(bundleGaussianPolynomial d e a N s, univ) :=
    hw.smul_section (hsum (fun k => s ^ k))
  have hLP : SmoothOn(heatGen_DGaussianColumnResidualBoundParameter K g (bundleGaussianPolynomial d e a N s), univ) :=
    heatGen_iterate_smoothOn_DGaussianColumnResidualBoundParameter g isOpen_univ hP 1
  have hP' := hw.smul_section ((hq.smul_section (hsum (fun k => s ^ k))).add_section
    (hsum (fun k => (k : ℝ) * s ^ (k - 1))))
  exact hP'.sub_section hLP

/-- The shifted square of the generator on a smooth section is controlled by the first
three generator powers. -/
private theorem shifted_sq_bound_DGaussianColumnResidualBoundParameter (g : SmoothRiemannianMetric I M)
    {R : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} (hR : SmoothOn(R, univ)) (c : ℝ)
    {A : ℝ} (q : M)
    (h0 : metricExteriorInnerAt g q (R q) (R q) ≤ A)
    (h1 : metricExteriorInnerAt g q (heatGen_DGaussianColumnResidualBoundParameter K g R q) (heatGen_DGaussianColumnResidualBoundParameter K g R q) ≤ A)
    (h2 : metricExteriorInnerAt g q (heatGen_DGaussianColumnResidualBoundParameter K g (heatGen_DGaussianColumnResidualBoundParameter K g R) q)
      (heatGen_DGaussianColumnResidualBoundParameter K g (heatGen_DGaussianColumnResidualBoundParameter K g R) q) ≤ A) :
    metricExteriorInnerAt g q
        (((fun σ y => c • σ y - (rawBundleConnLap g ((LeviCivita g).alternating m) σ y -
          K y (σ y)))^[2]) R q)
        (((fun σ y => c • σ y - (rawBundleConnLap g ((LeviCivita g).alternating m) σ y -
          K y (σ y)))^[2]) R q) ≤
      A * (4 * c ^ 4 + 8 * c ^ 2 + 4) := by
  have hLR : SmoothOn(heatGen_DGaussianColumnResidualBoundParameter K g R, univ) := heatGen_iterate_smoothOn_DGaussianColumnResidualBoundParameter g isOpen_univ hR 1
  have hL : heatGen_DGaussianColumnResidualBoundParameter K g (fun y => c • R y - heatGen_DGaussianColumnResidualBoundParameter K g R y) q =
      c • heatGen_DGaussianColumnResidualBoundParameter K g R q - heatGen_DGaussianColumnResidualBoundParameter K g (heatGen_DGaussianColumnResidualBoundParameter K g R) q :=
    heatGen_iterate_eq_smul_sub_of_eqOn_DGaussianColumnResidualBoundParameter g isOpen_univ hR hLR c
      (r := fun y => c • R y - heatGen_DGaussianColumnResidualBoundParameter K g R y) (fun _ _ => rfl) 1 (mem_univ q)
  have hΛ : ((fun σ y => c • σ y - (rawBundleConnLap g ((LeviCivita g).alternating m) σ y -
        K y (σ y)))^[2]) R q =
      c • (c • R q - heatGen_DGaussianColumnResidualBoundParameter K g R q) - heatGen_DGaussianColumnResidualBoundParameter K g (fun y => c • R y - heatGen_DGaussianColumnResidualBoundParameter K g R y) q := rfl
  rw [hΛ, hL]
  have hx := inner_sub_self_le_DGaussianColumnResidualBoundParameter g q (c • R q) (heatGen_DGaussianColumnResidualBoundParameter K g R q)
  have hy := inner_sub_self_le_DGaussianColumnResidualBoundParameter g q (c • heatGen_DGaussianColumnResidualBoundParameter K g R q) (heatGen_DGaussianColumnResidualBoundParameter K g (heatGen_DGaussianColumnResidualBoundParameter K g R) q)
  have hT := inner_sub_self_le_DGaussianColumnResidualBoundParameter g q (c • (c • R q - heatGen_DGaussianColumnResidualBoundParameter K g R q))
    (c • heatGen_DGaussianColumnResidualBoundParameter K g R q - heatGen_DGaussianColumnResidualBoundParameter K g (heatGen_DGaussianColumnResidualBoundParameter K g R) q)
  rw [inner_smul_self_DGaussianColumnResidualBoundParameter] at hx hy hT
  exact shift_arith_DGaussianColumnResidualBoundParameter h0 h1 h2 hx hy hT

/-! ### Compact parameter families -/
section ParameterFamily
variable {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  {HQ : Type*} [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} [IQ.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q] [T2Space Q]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
/-- Forgetting the time variable of the time–parameter manifold is smooth. -/
private theorem contMDiff_dropTime_DGaussianColumnResidualBoundParameter :
    ContMDiff ((𝓘(ℝ, ℝ).prod IQ).prod I) (IQ.prod I) ∞
      (fun z : (ℝ × Q) × M => (z.1.2, z.2)) :=
  (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
private theorem contMDiff_timeFun_DGaussianColumnResidualBoundParameter {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContMDiff ((𝓘(ℝ, ℝ).prod IQ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : (ℝ × Q) × M => c z.1.1) :=
  hc.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
private theorem pullback_energy_DGaussianColumnResidualBoundParameter {Q₀ : Set Q} {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun p : ℝ × Q => e p.2))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
  he.comp contMDiff_dropTime_DGaussianColumnResidualBoundParameter.contMDiffOn (fun _ hz => ⟨hz.1.2, mem_univ _⟩)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
private theorem pullback_section_DGaussianColumnResidualBoundParameter {Q₀ : Set Q}
    {b : Q → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hb : ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, b z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × Q) × M => (⟨z.2, b z.1.2 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
  hb.comp contMDiff_dropTime_DGaussianColumnResidualBoundParameter.contMDiffOn (fun _ hz => ⟨hz.1.2, mem_univ _⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
private theorem slice_energy_DGaussianColumnResidualBoundParameter {Q₀ : Set Q} {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {ζ : Q} (hζ : ζ ∈ Q₀) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e ζ) univ :=
  he.comp ((contMDiffOn_const (c := ζ)).prodMk contMDiffOn_id)
    (fun x _ => ⟨hζ, mem_univ x⟩)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
private theorem slice_section_DGaussianColumnResidualBoundParameter {Q₀ : Set Q}
    {b : Q → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ}
    (hb : ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, b z.1 z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {ζ : Q} (hζ : ζ ∈ Q₀) : SmoothOn(b ζ, univ) :=
  hb.comp ((contMDiffOn_const (c := ζ)).prodMk contMDiffOn_id)
    (fun x _ => ⟨hζ, mem_univ x⟩)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
/-- A time-polynomial combination of jointly smooth coefficient families is jointly smooth
on the time–parameter manifold. -/
private theorem smooth_timePolynomial_DGaussianColumnResidualBoundParameter {Q₀ : Set Q}
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    (c : ℕ → ℝ → ℝ) (hc : ∀ k, ContDiff ℝ ∞ (c k)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × Q) × M =>
        (⟨z.2, ∑ k ∈ Finset.range (N + 1), c k z.1.1 • β z.1.2 k z.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
  ContMDiffOn.sum_bundle (b := fun z : (ℝ × Q) × M => z.2)
    (V := fun x : M => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
    (u := fun k (z : (ℝ × Q) × M) => c k z.1.1 • β z.1.2 k z.2) contMDiffOn_snd
    (Finset.range (N + 1))
    (fun k hk => ContMDiffOn.smul_bundle (b := fun z : (ℝ × Q) × M => z.2)
      (V := fun x : M => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)
      (f := fun z : (ℝ × Q) × M => c k z.1.1) (s := fun z : (ℝ × Q) × M => β z.1.2 k z.2)
      (contMDiff_timeFun_DGaussianColumnResidualBoundParameter (IQ := IQ) (I := I) (M := M) (hc k)).contMDiffOn
      (pullback_section_DGaussianColumnResidualBoundParameter (IQ := IQ) (b := fun ζ => β ζ k)
        (hβ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))))

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
/-- The second far-region section is jointly smooth on the time–parameter manifold. -/
private theorem smooth_farDerivSection_DGaussianColumnResidualBoundParameter {Q₀ : Set Q} {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M))) (d : ℝ) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × Q) × M => (⟨z.2,
        (e z.1.2 z.2 / 2 - d / 2 * z.1.1) •
            (∑ k ∈ Finset.range (N + 1), z.1.1 ^ k • β z.1.2 k z.2) +
          z.1.1 ^ 2 •
            ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * z.1.1 ^ (k - 1)) • β z.1.2 k z.2⟩ :
          TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) := by
  have hscal : ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × Q) × M => e z.1.2 z.2 / 2 - d / 2 * z.1.1)
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
    ((pullback_energy_DGaussianColumnResidualBoundParameter he).div_const 2).sub
      (contMDiff_timeFun_DGaussianColumnResidualBoundParameter (IQ := IQ) (I := I) (M := M)
        (contDiff_const.mul contDiff_id)).contMDiffOn
  exact (hscal.smul_bundle
    (smooth_timePolynomial_DGaussianColumnResidualBoundParameter hβ (fun k s => s ^ k) (fun k => contDiff_id.pow k))).add_bundle
    ((contMDiff_timeFun_DGaussianColumnResidualBoundParameter (IQ := IQ) (I := I) (M := M) (contDiff_id.pow 2)).contMDiffOn.smul_bundle
      (smooth_timePolynomial_DGaussianColumnResidualBoundParameter hβ (fun k s => (k : ℝ) * s ^ (k - 1))
        (fun k => contDiff_const.mul (contDiff_id.pow (k - 1)))))

variable [CompactSpace M]

/-- The near bound for the raw residual over a compact set of parameters. -/
private theorem near_param_DGaussianColumnResidualBoundParameter
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβN : ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 N z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N)
    (hres : ∀ z ∈ W, ∀ s : ℝ, 0 < s →
      rawResidual_DGaussianColumnResidualBoundParameter K g d (e z.1) (β z.1) N s z.2 =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (β z.1 N) z.2 -
            K z.2 (β z.1 N z.2))) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M, (ζ, q) ∈ K₁ → ∀ j ≤ 2,
      s ^ (4 * j) * metricExteriorInnerAt g q
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[j])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[j])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q) ≤ A * s ^ 8 := by
  have hρQ := contMDiffOn_iterate_rawBundleConnLap_sub_partial (IP := IQ) g
    ((LeviCivita g).alternating m) inferInstance K
    K.contMDiff (hQ₀.prod isOpen_univ)
    (σ := fun ζ => β ζ N) hβN 1
  have hρ : ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × Q) × M => (⟨z.2, heatGen_DGaussianColumnResidualBoundParameter K g (β z.1.2 N) z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
    pullback_section_DGaussianColumnResidualBoundParameter (b := fun ζ => heatGen_DGaussianColumnResidualBoundParameter K g (β ζ N)) hρQ
  let U : Set ((ℝ × Q) × M) := (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) ∩
    (fun z : (ℝ × Q) × M => (z.1.2, z.2)) ⁻¹' W
  have hU : IsOpen U := ((isOpen_univ.prod hQ₀).prod isOpen_univ).inter
    (hW.preimage (contMDiff_dropTime_DGaussianColumnResidualBoundParameter (IQ := IQ) (I := I)).continuous)
  let C : Set ((ℝ × Q) × M) := ((Icc (0 : ℝ) 1 ×ˢ KQ) ×ˢ (univ : Set M)) ∩
    (fun z : (ℝ × Q) × M => (z.1.2, z.2)) ⁻¹' K₁
  have hC : IsCompact C := ((isCompact_Icc.prod hKQ).prod isCompact_univ).inter_right
    (hK₁.preimage (contMDiff_dropTime_DGaussianColumnResidualBoundParameter (IQ := IQ) (I := I)).continuous)
  have hCU : C ⊆ U := fun z hz =>
    ⟨⟨⟨mem_univ _, hKQ₀ hz.1.1.2⟩, mem_univ _⟩, hK₁W hz.2⟩
  obtain ⟨A, hA, hb⟩ := exists_compact_bound_iterate_formHeatOperator_gaussian_sourceDeg g hU
    (e := fun p : ℝ × Q => e p.2) (τ := Prod.fst)
    ((pullback_energy_DGaussianColumnResidualBoundParameter he).mono inter_subset_left) contMDiff_fst
    (ρ := fun p : ℝ × Q => heatGen_DGaussianColumnResidualBoundParameter K g (β p.2 N)) (hρ.mono inter_subset_left) hC hCU
    (fun z hz => he0 z.1.2 hz.1.1.2 z.2) hd hN
    (fun p : ℝ × Q => rawResidual_DGaussianColumnResidualBoundParameter K g d (e p.2) (β p.2) N p.1)
    (fun z hz hpos => hres (z.1.2, z.2) hz.2 z.1.1 hpos)
  refine ⟨A, hA, fun ζ hζ s hs q hq j hj => ?_⟩
  exact hb ((s, ζ), q) ⟨⟨⟨⟨hs.1.le, hs.2⟩, hζ⟩, mem_univ _⟩, hq⟩ hs j hj

/-- The far bound for the raw residual over a compact set of parameters. -/
private theorem far_param_DGaussianColumnResidualBoundParameter
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    {K₂ : Set (Q × M)} (hK₂ : IsClosed K₂) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M, (ζ, q) ∈ K₂ → ∀ j ≤ 2,
      metricExteriorInnerAt g q
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[j])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[j])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q) ≤ A * s ^ 4 := by
  let C : Set ((ℝ × Q) × M) := ((Icc (0 : ℝ) 1 ×ˢ KQ) ×ˢ (univ : Set M)) ∩
    (fun z : (ℝ × Q) × M => (z.1.2, z.2)) ⁻¹' K₂
  have hC : IsCompact C := ((isCompact_Icc.prod hKQ).prod isCompact_univ).inter_right
    (hK₂.preimage (contMDiff_dropTime_DGaussianColumnResidualBoundParameter (IQ := IQ) (I := I)).continuous)
  have hCU : C ⊆ ((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M) := fun z hz =>
    ⟨⟨mem_univ _, hKQ₀ hz.1.1.2⟩, mem_univ _⟩
  obtain ⟨A, hA, hb⟩ :=
    exists_compact_bound_iterate_formHeatOperator_gaussian_column_offDiagonalDeg g
    ((isOpen_univ.prod hQ₀).prod isOpen_univ)
    (e := fun p : ℝ × Q => e p.2) (τ := Prod.fst) (pullback_energy_DGaussianColumnResidualBoundParameter he) contMDiff_fst
    (σ₁ := fun p x => ∑ k ∈ Finset.range (N + 1), p.1 ^ k • β p.2 k x)
    (σ₂ := fun p x => (e p.2 x / 2 - d / 2 * p.1) •
        (∑ k ∈ Finset.range (N + 1), p.1 ^ k • β p.2 k x) +
      p.1 ^ 2 • ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * p.1 ^ (k - 1)) • β p.2 k x)
    (smooth_timePolynomial_DGaussianColumnResidualBoundParameter hβ (fun k s => s ^ k) (fun k => contDiff_id.pow k))
    (smooth_farDerivSection_DGaussianColumnResidualBoundParameter he hβ d) hC hCU hc₀
    (fun z hz => hgap (z.1.2, z.2) hz.2 hz.1.1.2) hd
    (fun p : ℝ × Q => rawResidual_DGaussianColumnResidualBoundParameter K g d (e p.2) (β p.2) N p.1)
    (fun z _ hpos => rawResidual_eq_far_DGaussianColumnResidualBoundParameter g d (e z.1.2) (β z.1.2) N hpos z.2)
  refine ⟨A, hA, fun ζ hζ s hs q hq j hj => ?_⟩
  exact hb ((s, ζ), q) ⟨⟨⟨⟨hs.1.le, hs.2⟩, hζ⟩, mem_univ _⟩, hq⟩ hs j hj

/-- The first three generator powers of the raw residual over a compact set of parameters. -/
private theorem iterate_param_DGaussianColumnResidualBoundParameter
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N)
    (hres : ∀ z ∈ W, ∀ s : ℝ, 0 < s →
      rawResidual_DGaussianColumnResidualBoundParameter K g d (e z.1) (β z.1) N s z.2 =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (β z.1 N) z.2 -
            K z.2 (β z.1 N z.2))) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s q)
        (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[1])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[1])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[2])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[2])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q) ≤ A := by
  obtain ⟨A₁, hA₁, h₁⟩ := near_param_DGaussianColumnResidualBoundParameter g hQ₀ he
    (hβ N le_rfl) hKQ hKQ₀ he0 hW hK₁ hK₁W hd hN hres
  obtain ⟨A₂, hA₂, h₂⟩ := far_param_DGaussianColumnResidualBoundParameter g hQ₀ he hβ
    hKQ hKQ₀ hK₂ hc₀ hgap hd
  refine ⟨A₁ + A₂, add_nonneg hA₁ hA₂, fun ζ hζ s hs q => ?_⟩
  have hs4 : (0 : ℝ) ≤ s ^ 4 := pow_nonneg hs.1.le 4
  have hs41 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  rcases hcover (⟨hζ, mem_univ q⟩ : (ζ, q) ∈ KQ ×ˢ (univ : Set M)) with hq | hq
  · obtain ⟨n0, n1, n2⟩ := near_split_DGaussianColumnResidualBoundParameter hs.1 hs.2 hA₁
      (h₁ ζ hζ s hs q hq 0 (by norm_num)) (h₁ ζ hζ s hs q hq 1 (by norm_num))
      (h₁ ζ hζ s hs q hq 2 le_rfl)
    exact ⟨n0.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) hs4),
      n1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) hs4),
      n2.trans (le_add_of_nonneg_right hA₂)⟩
  · have f0 := h₂ ζ hζ s hs q hq 0 (by norm_num)
    have f1 := h₂ ζ hζ s hs q hq 1 (by norm_num)
    have f2 := h₂ ζ hζ s hs q hq 2 le_rfl
    exact ⟨f0.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁) hs4),
      f1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁) hs4),
      f2.trans ((mul_le_of_le_one_right hA₂ hs41).trans (le_add_of_nonneg_left hA₁))⟩

/-- The shifted square of the generator on the raw residual over a compact set of
parameters. -/
private theorem shifted_param_DGaussianColumnResidualBoundParameter
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N)
    (hres : ∀ z ∈ W, ∀ s : ℝ, 0 < s →
      rawResidual_DGaussianColumnResidualBoundParameter K g d (e z.1) (β z.1) N s z.2 =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (β z.1 N) z.2 -
            K z.2 (β z.1 N z.2)))
    (c₁ : ℝ) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s q)
        (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q
        (((fun σ y => c₁ • σ y - (rawBundleConnLap g ((LeviCivita g).alternating m) σ y -
          K y (σ y)))^[2])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q)
        (((fun σ y => c₁ • σ y - (rawBundleConnLap g ((LeviCivita g).alternating m) σ y -
          K y (σ y)))^[2])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q) ≤ A := by
  obtain ⟨A, hA, h⟩ := iterate_param_DGaussianColumnResidualBoundParameter g hQ₀ he hβ
    hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap hd hN hres
  have hfac : (1 : ℝ) ≤ 4 * c₁ ^ 4 + 8 * c₁ ^ 2 + 4 := by
    nlinarith [sq_nonneg c₁, sq_nonneg (c₁ ^ 2)]
  refine ⟨A * (4 * c₁ ^ 4 + 8 * c₁ ^ 2 + 4), mul_nonneg hA (by positivity),
    fun ζ hζ s hs q => ?_⟩
  obtain ⟨n0, n1, n2⟩ := h ζ hζ s hs q
  have hs4 : (0 : ℝ) ≤ s ^ 4 := pow_nonneg hs.1.le 4
  have hs41 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have hAA : A ≤ A * (4 * c₁ ^ 4 + 8 * c₁ ^ 2 + 4) := le_mul_of_one_le_right hA hfac
  have hR := smoothOn_rawResidual_DGaussianColumnResidualBoundParameter (K := K) g d (slice_energy_DGaussianColumnResidualBoundParameter he (hKQ₀ hζ))
    (fun k hk => slice_section_DGaussianColumnResidualBoundParameter (IQ := IQ) (b := fun ζ => β ζ k) (hβ k hk) (hKQ₀ hζ)) s
    (N := N)
  exact ⟨n0.trans (mul_le_mul_of_nonneg_right hAA hs4),
    shifted_sq_bound_DGaussianColumnResidualBoundParameter g hR c₁ q (n0.trans (mul_le_of_le_one_right hA hs41))
      (n1.trans (mul_le_of_le_one_right hA hs41)) n2⟩

/-- **Near bound.** Let `R ζ s = P' ζ s - L (P ζ s)` be the heat residual of the Gaussian
column `P ζ s = bundleGaussianPolynomial d (e ζ) (β ζ) N s` with its explicit time
derivative `P' ζ s`, for parameters `ζ` in a manifold `Q`. On a closed set `K₁` of
parameter–point pairs inside an open set `W` on which `R ζ s` is the single Gaussian
source `-((4πs)^(-d/2) exp(-e ζ/(2s)) s^N) • L (β ζ N)`, the first three generator powers
satisfy `s^(4j) |L^j (R ζ s)|² ≤ A s^8`, uniformly for `ζ` in a compact set and
`0 < s ≤ 1`, provided `e ≥ 0` there, `d ≤ 4` and `6 ≤ N`. -/
theorem exists_near_bound_iterate_gaussianColumn_heatResidual_parameterDeg
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβN : ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 N z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
        K x (σ x)
    let R := fun (ζ : Q) (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e ζ q / (2 * s))) •
        ((e ζ q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • β ζ k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β ζ k q) -
        L (bundleGaussianPolynomial d (e ζ) (β ζ) N s) q
    (∀ z ∈ W, ∀ s : ℝ, 0 < s → R z.1 s z.2 =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
        L (β z.1 N) z.2) →
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M, (ζ, q) ∈ K₁ → ∀ j ≤ 2,
      s ^ (4 * j) * metricExteriorInnerAt g q ((L^[j]) (R ζ s) q) ((L^[j]) (R ζ s) q) ≤
        A * s ^ 8 := by
  intro L R hres
  exact near_param_DGaussianColumnResidualBoundParameter g hQ₀ he hβN hKQ hKQ₀ he0 hW hK₁ hK₁W hd hN hres

/-- **Far bound.** With `R ζ s` the heat residual of the Gaussian column as in
`exists_near_bound_iterate_gaussianColumn_heatResidual_parameterDeg`: on a closed set `K₂` of
parameter–point pairs on which the energy has a positive gap `e ≥ c₀ > 0`, the first three
generator powers satisfy `|L^j (R ζ s)|² ≤ A s^4`, uniformly for `ζ` in a compact set and
`0 < s ≤ 1`, provided `d ≤ 4`. -/
theorem exists_far_bound_iterate_gaussianColumn_heatResidual_parameterDeg
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    {K₂ : Set (Q × M)} (hK₂ : IsClosed K₂) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
        K x (σ x)
    let R := fun (ζ : Q) (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e ζ q / (2 * s))) •
        ((e ζ q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • β ζ k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β ζ k q) -
        L (bundleGaussianPolynomial d (e ζ) (β ζ) N s) q
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M, (ζ, q) ∈ K₂ → ∀ j ≤ 2,
      metricExteriorInnerAt g q ((L^[j]) (R ζ s) q) ((L^[j]) (R ζ s) q) ≤ A * s ^ 4 := by
  intro L R
  exact far_param_DGaussianColumnResidualBoundParameter g hQ₀ he hβ hKQ hKQ₀ hK₂ hc₀ hgap hd

/-- **Generator powers of the residual over a compact parameter family.** Let
`R ζ s = P' ζ s - L (P ζ s)` be the heat residual of the Gaussian column
`P ζ s = bundleGaussianPolynomial d (e ζ) (β ζ) N s`, with energy and coefficients jointly
smooth over an open set `Q₀` of parameters, `e ≥ 0` over a compact `KQ ⊆ Q₀`, `d ≤ 4` and
`6 ≤ N`. If the parameter–point pairs over `KQ` are covered by a closed set `K₁` inside an
open set `W` on which `R ζ s` is the single Gaussian source
`-((4πs)^(-d/2) exp(-e ζ/(2s)) s^N) • L (β ζ N)`, and a closed set `K₂` on which
`e ≥ c₀ > 0`, then `|R ζ s|² ≤ A s⁴`, `|L (R ζ s)|² ≤ A s⁴` and `|L (L (R ζ s))|² ≤ A`,
uniformly in `ζ ∈ KQ`, the point and `0 < s ≤ 1`. -/
theorem exists_bound_iterate_gaussianColumn_heatResidual_parameterDeg
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
        K x (σ x)
    let R := fun (ζ : Q) (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e ζ q / (2 * s))) •
        ((e ζ q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • β ζ k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β ζ k q) -
        L (bundleGaussianPolynomial d (e ζ) (β ζ) N s) q
    (∀ z ∈ W, ∀ s : ℝ, 0 < s → R z.1 s z.2 =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
        L (β z.1 N) z.2) →
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (R ζ s q) (R ζ s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q (L (R ζ s) q) (L (R ζ s) q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q (L (L (R ζ s)) q) (L (L (R ζ s)) q) ≤ A := by
  intro L R hres
  exact iterate_param_DGaussianColumnResidualBoundParameter g hQ₀ he hβ hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap hd hN hres

/-- **Uniform residual bounds over a compact parameter family.** In the situation of
`exists_bound_iterate_gaussianColumn_heatResidual_parameterDeg`, for every real shift `c₁` the
residual `R ζ s` satisfies `|R ζ s|² ≤ A s⁴` and `|(c₁ - L)² (R ζ s)|² ≤ A`, uniformly in
the parameter `ζ ∈ KQ`, the point and `0 < s ≤ 1`. -/
theorem exists_bound_gaussianColumn_heatResidual_parameterDeg
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N) (c₁ : ℝ) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
        K x (σ x)
    let R := fun (ζ : Q) (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e ζ q / (2 * s))) •
        ((e ζ q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • β ζ k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β ζ k q) -
        L (bundleGaussianPolynomial d (e ζ) (β ζ) N s) q
    let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      c₁ • σ x - L σ x
    (∀ z ∈ W, ∀ s : ℝ, 0 < s → R z.1 s z.2 =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
        L (β z.1 N) z.2) →
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (R ζ s q) (R ζ s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q ((Λ₀^[2]) (R ζ s) q) ((Λ₀^[2]) (R ζ s) q) ≤ A := by
  intro L R Λ₀ hres
  exact shifted_param_DGaussianColumnResidualBoundParameter g hQ₀ he hβ hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap hd hN hres c₁


private theorem near_rate_param
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβN : ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 N z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    {d : ℝ} (hd : d ≤ 4) (hN : 2 ≤ N)
    (hres : ∀ z ∈ W, ∀ s : ℝ, 0 < s →
      rawResidual_DGaussianColumnResidualBoundParameter K g d (e z.1) (β z.1) N s z.2 =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (β z.1 N) z.2 -
            K z.2 (β z.1 N z.2))) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M, (ζ, q) ∈ K₁ → ∀ j ≤ 2,
      s ^ (4 * j) * metricExteriorInnerAt g q
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[j])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[j])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q) ≤ A * s ^ (2 * (N - 2)) := by
  have hρQ := contMDiffOn_iterate_rawBundleConnLap_sub_partial (IP := IQ) g
    ((LeviCivita g).alternating m) inferInstance K
    K.contMDiff (hQ₀.prod isOpen_univ)
    (σ := fun ζ => β ζ N) hβN 1
  have hρ : ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × Q) × M => (⟨z.2, heatGen_DGaussianColumnResidualBoundParameter K g (β z.1.2 N) z.2⟩ :
        TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ)))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
    pullback_section_DGaussianColumnResidualBoundParameter (b := fun ζ => heatGen_DGaussianColumnResidualBoundParameter K g (β ζ N)) hρQ
  let U : Set ((ℝ × Q) × M) := (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) ∩
    (fun z : (ℝ × Q) × M => (z.1.2, z.2)) ⁻¹' W
  have hU : IsOpen U := ((isOpen_univ.prod hQ₀).prod isOpen_univ).inter
    (hW.preimage (contMDiff_dropTime_DGaussianColumnResidualBoundParameter (IQ := IQ) (I := I)).continuous)
  let C : Set ((ℝ × Q) × M) := ((Icc (0 : ℝ) 1 ×ˢ KQ) ×ˢ (univ : Set M)) ∩
    (fun z : (ℝ × Q) × M => (z.1.2, z.2)) ⁻¹' K₁
  have hC : IsCompact C := ((isCompact_Icc.prod hKQ).prod isCompact_univ).inter_right
    (hK₁.preimage (contMDiff_dropTime_DGaussianColumnResidualBoundParameter (IQ := IQ) (I := I)).continuous)
  have hCU : C ⊆ U := fun z hz =>
    ⟨⟨⟨mem_univ _, hKQ₀ hz.1.1.2⟩, mem_univ _⟩, hK₁W hz.2⟩
  obtain ⟨A, hA, hb⟩ := exists_compact_bound_iterate_gaussian_source_rate g hU
    (e := fun p : ℝ × Q => e p.2) (τ := Prod.fst)
    ((pullback_energy_DGaussianColumnResidualBoundParameter he).mono inter_subset_left) contMDiff_fst
    (ρ := fun p : ℝ × Q => heatGen_DGaussianColumnResidualBoundParameter K g (β p.2 N)) (hρ.mono inter_subset_left) hC hCU
    (fun z hz => he0 z.1.2 hz.1.1.2 z.2) hd hN 2
    (fun p : ℝ × Q => rawResidual_DGaussianColumnResidualBoundParameter K g d (e p.2) (β p.2) N p.1)
    (fun z hz hpos => hres (z.1.2, z.2) hz.2 z.1.1 hpos)
  refine ⟨A, hA, fun ζ hζ s hs q hq j hj => ?_⟩
  exact hb ((s, ζ), q) ⟨⟨⟨⟨hs.1.le, hs.2⟩, hζ⟩, mem_univ _⟩, hq⟩ hs j hj

private theorem far_rate_param
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    {K₂ : Set (Q × M)} (hK₂ : IsClosed K₂) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4) (rate : ℕ) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M, (ζ, q) ∈ K₂ → ∀ j ≤ 2,
      metricExteriorInnerAt g q
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[j])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[j])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q) ≤ A * s ^ rate := by
  let C : Set ((ℝ × Q) × M) := ((Icc (0 : ℝ) 1 ×ˢ KQ) ×ˢ (univ : Set M)) ∩
    (fun z : (ℝ × Q) × M => (z.1.2, z.2)) ⁻¹' K₂
  have hC : IsCompact C := ((isCompact_Icc.prod hKQ).prod isCompact_univ).inter_right
    (hK₂.preimage (contMDiff_dropTime_DGaussianColumnResidualBoundParameter (IQ := IQ) (I := I)).continuous)
  have hCU : C ⊆ ((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M) := fun z hz =>
    ⟨⟨mem_univ _, hKQ₀ hz.1.1.2⟩, mem_univ _⟩
  obtain ⟨A, hA, hb⟩ :=
    exists_compact_bound_iterate_gaussian_residual_offDiagonal g
    ((isOpen_univ.prod hQ₀).prod isOpen_univ)
    (e := fun p : ℝ × Q => e p.2) (τ := Prod.fst) (pullback_energy_DGaussianColumnResidualBoundParameter he) contMDiff_fst
    (σ₁ := fun p x => ∑ k ∈ Finset.range (N + 1), p.1 ^ k • β p.2 k x)
    (σ₂ := fun p x => (e p.2 x / 2 - d / 2 * p.1) •
        (∑ k ∈ Finset.range (N + 1), p.1 ^ k • β p.2 k x) +
      p.1 ^ 2 • ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * p.1 ^ (k - 1)) • β p.2 k x)
    (smooth_timePolynomial_DGaussianColumnResidualBoundParameter hβ (fun k s => s ^ k) (fun k => contDiff_id.pow k))
    (smooth_farDerivSection_DGaussianColumnResidualBoundParameter he hβ d) hC hCU hc₀
    (fun z hz => hgap (z.1.2, z.2) hz.2 hz.1.1.2) hd 2 rate
    (fun p : ℝ × Q => rawResidual_DGaussianColumnResidualBoundParameter K g d (e p.2) (β p.2) N p.1)
    (fun z _ hpos => rawResidual_eq_far_DGaussianColumnResidualBoundParameter g d (e z.1.2) (β z.1.2) N hpos z.2)
  refine ⟨A, hA, fun ζ hζ s hs q hq j hj => ?_⟩
  exact hb ((s, ζ), q) ⟨⟨⟨⟨hs.1.le, hs.2⟩, hζ⟩, mem_univ _⟩, hq⟩ hs j hj

private theorem iterate_rate_param
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (q : ℕ) (hN : q + 6 ≤ N)
    (hres : ∀ z ∈ W, ∀ s : ℝ, 0 < s →
      rawResidual_DGaussianColumnResidualBoundParameter K g d (e z.1) (β z.1) N s z.2 =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (β z.1 N) z.2 -
            K z.2 (β z.1 N z.2))) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ x : M,
      metricExteriorInnerAt g x (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s x)
        (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s x) ≤ A * s ^ (2 * q + 4) ∧
      metricExteriorInnerAt g x
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[1])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) x)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[1])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) x) ≤ A * s ^ (2 * q + 4) ∧
      metricExteriorInnerAt g x
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[2])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) x)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
          K x (σ x))^[2])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) x) ≤ A * s ^ (2 * q) := by
  obtain ⟨A₁, hA₁, h₁⟩ := near_rate_param g hQ₀ he
    (hβ N le_rfl) hKQ hKQ₀ he0 hW hK₁ hK₁W hd (by omega : 2 ≤ N) hres
  obtain ⟨A₂, hA₂, h₂⟩ := far_rate_param g hQ₀ he hβ
    hKQ hKQ₀ hK₂ hc₀ hgap hd (2 * q + 4)
  refine ⟨A₁ + A₂, add_nonneg hA₁ hA₂, fun ζ hζ s hs x => ?_⟩
  have hs0 : 0 ≤ s := hs.1.le
  have hs4 : (0 : ℝ) ≤ s ^ 4 := pow_nonneg hs.1.le 4
  have hsq : (0 : ℝ) ≤ s ^ (2 * q) := pow_nonneg hs.1.le _
  have hs41 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have hp : s ^ (2 * (N - 2)) ≤ s ^ (8 + 2 * q) :=
    pow_le_pow_of_le_one hs.1.le hs.2 (by omega)
  rcases hcover (⟨hζ, mem_univ x⟩ : (ζ, x) ∈ KQ ×ˢ (univ : Set M)) with hx | hx
  · have hn (j : ℕ) (hj : j ≤ 2) := (h₁ ζ hζ s hs x hx j hj).trans
      (mul_le_mul_of_nonneg_left hp hA₁)
    have hre : A₁ * s ^ (8 + 2 * q) = (A₁ * s ^ (2 * q)) * s ^ 8 := by ring
    simp only [hre] at hn
    obtain ⟨n0, n1, n2⟩ := near_split_DGaussianColumnResidualBoundParameter hs.1 hs.2
      (mul_nonneg hA₁ hsq) (hn 0 (by norm_num)) (hn 1 (by norm_num)) (hn 2 le_rfl)
    have hp4 : (A₁ * s ^ (2 * q)) * s ^ 4 = A₁ * s ^ (2 * q + 4) := by ring
    rw [hp4] at n0 n1
    exact ⟨n0.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) (by positivity)),
      n1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) (by positivity)),
      n2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hA₂) hsq)⟩
  · have f0 := h₂ ζ hζ s hs x hx 0 (by norm_num)
    have f1 := h₂ ζ hζ s hs x hx 1 (by norm_num)
    have f2 := h₂ ζ hζ s hs x hx 2 le_rfl
    have hpow : s ^ (2 * q + 4) ≤ s ^ (2 * q) := by
      rw [pow_add]
      exact mul_le_of_le_one_right hsq hs41
    exact ⟨f0.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁) (by positivity)),
      f1.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁) (by positivity)),
      f2.trans ((mul_le_mul_of_nonneg_left hpow hA₂).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA₁) hsq))⟩

private theorem shifted_rate_param
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (p : ℕ) (hN : p + 6 ≤ N)
    (hres : ∀ z ∈ W, ∀ s : ℝ, 0 < s →
      rawResidual_DGaussianColumnResidualBoundParameter K g d (e z.1) (β z.1) N s z.2 =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating m) (β z.1 N) z.2 -
            K z.2 (β z.1 N z.2)))
    (c₁ : ℝ) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s q)
        (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s q) ≤ A * s ^ (2 * p + 4) ∧
      metricExteriorInnerAt g q
        (((fun σ y => c₁ • σ y - (rawBundleConnLap g ((LeviCivita g).alternating m) σ y -
          K y (σ y)))^[2])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q)
        (((fun σ y => c₁ • σ y - (rawBundleConnLap g ((LeviCivita g).alternating m) σ y -
          K y (σ y)))^[2])
            (rawResidual_DGaussianColumnResidualBoundParameter K g d (e ζ) (β ζ) N s) q) ≤ A * s ^ (2 * p) := by
  obtain ⟨A, hA, h⟩ := iterate_rate_param g hQ₀ he hβ
    hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap hd p hN hres
  have hfac : (1 : ℝ) ≤ 4 * c₁ ^ 4 + 8 * c₁ ^ 2 + 4 := by
    nlinarith [sq_nonneg c₁, sq_nonneg (c₁ ^ 2)]
  refine ⟨A * (4 * c₁ ^ 4 + 8 * c₁ ^ 2 + 4), mul_nonneg hA (by positivity),
    fun ζ hζ s hs q => ?_⟩
  obtain ⟨n0, n1, n2⟩ := h ζ hζ s hs q
  have hs0 : 0 ≤ s := hs.1.le
  have hs41 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have hAA : A ≤ A * (4 * c₁ ^ 4 + 8 * c₁ ^ 2 + 4) := le_mul_of_one_le_right hA hfac
  have hpow : A * s ^ (2 * p + 4) ≤ A * s ^ (2 * p) := by
    rw [pow_add, ← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) hs41
  have hR := smoothOn_rawResidual_DGaussianColumnResidualBoundParameter (K := K) g d
    (slice_energy_DGaussianColumnResidualBoundParameter he (hKQ₀ hζ))
    (fun k hk => slice_section_DGaussianColumnResidualBoundParameter
      (IQ := IQ) (b := fun ζ => β ζ k) (hβ k hk) (hKQ₀ hζ)) s (N := N)
  refine ⟨n0.trans (mul_le_mul_of_nonneg_right hAA (by positivity)), ?_⟩
  exact (shifted_sq_bound_DGaussianColumnResidualBoundParameter g hR c₁ q
    (n0.trans hpow) (n1.trans hpow) n2).trans_eq (by ring)

/-- Increasing the Gaussian expansion order gives arbitrarily high powers of time in
both the residual and its shifted second generator image, uniformly over compact parameters. -/
theorem exists_bound_gaussianColumn_heatResidual_parameter_rate
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin m]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (p : ℕ) (hN : p + 6 ≤ N) (c₁ : ℝ) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating m) σ x -
        K x (σ x)
    let R := fun (ζ : Q) (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e ζ q / (2 * s))) •
        ((e ζ q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • β ζ k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β ζ k q) -
        L (bundleGaussianPolynomial d (e ζ) (β ζ) N s) q
    let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ) (x : M) =>
      c₁ • σ x - L σ x
    (∀ z ∈ W, ∀ s : ℝ, 0 < s → R z.1 s z.2 =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
        L (β z.1 N) z.2) →
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (R ζ s q) (R ζ s q) ≤ A * s ^ (2 * p + 4) ∧
      metricExteriorInnerAt g q ((Λ₀^[2]) (R ζ s) q) ((Λ₀^[2]) (R ζ s) q) ≤ A * s ^ (2 * p) := by
  intro L R Λ₀ hres
  exact shifted_rate_param g hQ₀ he hβ hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap hd p hN hres c₁

end ParameterFamily

end PortDegGaussianColumnResidualBoundParameter

end IndexTheory
