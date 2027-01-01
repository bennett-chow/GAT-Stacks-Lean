import IndexTheory.Connection.GaussianConnectionIteration
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Compact-family Gaussian bounds in the original bundle norm

The existing Gaussian conjugation preserves joint smoothness even at zero
time. Compactness therefore bounds each prescribed finite set of iterates in
the original continuously varying fiber norm. The estimate retains the actual
Gaussian factor and does not replace the original connection or potential.

Actual spinor chart/frame/cutoff families, the Dirac-square comparison and the
residual identities remain separate producers. The two-form-specific compact
estimates are not imported as if they applied to spinors.
-/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [T2Space P]

/-- One compact-family constant controls the original norm of every rescaled
Gaussian generator iterate up to any fixed order. The time parameter may tend
to zero inside the compact family; the same Gaussian factor is retained. -/
theorem exists_compact_gaussian_bound_iterate_bundleOperator
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ) {σ : P → ∀ x, V x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace F V)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U) (r : ℕ) :
    let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ≠ 0 → ∀ j ≤ r,
      ‖τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2‖ ≤
          A * Real.exp (-e z.1 z.2 / (2 * τ z.1)) := by
  classical
  let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
  let B := fun p => gaussianConjugatedConnLap g cov K (e p) (τ p)
  let a := fun j p => ((B p)^[j]) (σ p)
  have ha (j : ℕ) : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, a j z.1 z.2⟩ : TotalSpace F V)) U :=
    contMDiffOn_iterate_gaussianConjugatedConnLap_partial g cov K hK hU he hτ hσ j
  have hn (j : ℕ) : ContinuousOn (fun z : P × M => ‖a j z.1 z.2‖) C := by
    have hi := ((ha j).inner_bundle (ha j)).continuousOn.sqrt
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using hi.mono hCU
  choose D hD using fun j : Fin (r + 1) => hC.exists_bound_of_continuousOn (hn j)
  refine ⟨∑ j, max (D j) 0, Finset.sum_nonneg (fun j _ => le_max_right _ _), ?_⟩
  intro z hz ht j hj
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hb : ‖a j z.1 z.2‖ ≤ ∑ j, max (D j) 0 := by
    have h : ‖a j z.1 z.2‖ ≤ D i := by simpa only [norm_norm] using hD i z hz
    exact h.trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun k _ => le_max_right (D k) 0) (Finset.mem_univ i)))
  let S : Set M := {x | (z.1, x) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
  have heS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) S :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hsS : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => (⟨x, σ z.1 x⟩ : TotalSpace F V)) S :=
    hσ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hid := gaussianConjugatedConnLap_iterate_eq g cov K hK hS heS hsS ht j (hCU hz)
  change τ z.1 ^ (2 * j) • ((L^[j])
    (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2 =
      Real.exp (-e z.1 z.2 / (2 * τ z.1)) • a j z.1 z.2 at hid
  change ‖τ z.1 ^ (2 * j) • ((L^[j])
    (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2‖ ≤ _
  rw [hid, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- For a nonnegative phase and positive time, the same compact-family bound
is uniform down to time zero after the explicit rescaling. -/
theorem exists_compact_bound_iterate_bundleOperator_gaussian
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ x, V x →L[ℝ] V x)
    (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
      (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ) {σ : P → ∀ x, V x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace F V)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (he0 : ∀ z ∈ C, 0 ≤ e z.1 z.2) (r : ℕ) :
    let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
    ∃ A ≥ 0, ∀ z ∈ C, 0 < τ z.1 → ∀ j ≤ r,
      ‖τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2‖ ≤ A := by
  obtain ⟨A, hA, hb⟩ := exists_compact_gaussian_bound_iterate_bundleOperator
    g cov K hK hU he hτ hσ hC hCU r
  refine ⟨A, hA, ?_⟩
  intro z hz ht j hj
  have hle : Real.exp (-e z.1 z.2 / (2 * τ z.1)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (he0 z hz)) (by positivity))
  exact (hb z hz ht.ne' j hj).trans (mul_le_of_le_one_right hA hle)

end IndexTheory.SpinCIndex
