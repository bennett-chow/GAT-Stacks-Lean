import IndexTheory.Analysis.GaussianColumnResidualBound

/-! # Uniform residual bounds for Gaussian columns over a compact parameter family

For a parameter manifold `Q`, an energy `e : Q → M → ℝ` and raw two-form coefficient
sections `β : Q → ℕ → ∀ x, _`, the heat residual of the Gaussian column is
`R ζ s = P' ζ s - L (P ζ s)`, where `P ζ s = bundleGaussianPolynomial d (e ζ) (β ζ) N s`,
`P'` is its explicit fibrewise time derivative and `L σ = rawBundleConnLap σ - K σ` is the
pointwise two-form heat generator. The time–parameter manifold is `ℝ × Q`.

* `exists_near_bound_iterate_gaussianColumn_heatResidual_parameter`: where the residual is
  the single last source term, `s^(4j) |L^j R|² ≤ A s^8` for `j ≤ 2`.
* `exists_far_bound_iterate_gaussianColumn_heatResidual_parameter`: where the energy has a
  positive gap, `|L^j R|² ≤ A s^4` for `j ≤ 2`.
* `exists_bound_iterate_gaussianColumn_heatResidual_parameter`: both regions combined.
* `exists_bound_gaussianColumn_heatResidual_parameter`: `|R|² ≤ A s^4` and
  `|(c₁ - L)² R|² ≤ A`, uniformly over a compact set of parameters, `0 < s ≤ 1` and all
  points.

The analytic input is the pair of compact-family estimates of
`IndexTheory.Analysis.GaussianColumnResidualBound`. The private lemmas on iterates of the
generator, the fibre norm and the two scalar splittings repeat private lemmas of that
module. -/
noncomputable section
open Bundle CovariantDerivative Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-! ### Iterates of a connection Laplacian with potential on an open set -/
section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private theorem iterate_smoothOn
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

private theorem iterate_congr_on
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
    iterate_smoothOn g cov hc K hK hU hσ j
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

private theorem iterate_add_on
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
    iterate_smoothOn g cov hc K hK hU hσ j
  have ht (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) τ)) U :=
    iterate_smoothOn g cov hc K hK hU hτ j
  have hst (j : ℕ) : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞ (T% ((L^[j]) (σ + τ))) U :=
    iterate_smoothOn g cov hc K hK hU (hσ.add_section hτ) j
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

private theorem iterate_eq_smul_sub_of_eqOn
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
    iterate_congr_on g cov hc K hK hU (hσ'.add_section hτ') (fun y hy => by
      rw [hr y hy]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, neg_one_smul,
        sub_eq_add_neg]) j hq
  have hadd : ((L^[j]) (a • σ + (-1 : ℝ) • τ)) q =
      ((L^[j]) (a • σ)) q + ((L^[j]) ((-1 : ℝ) • τ)) q :=
    iterate_add_on g cov hc K hK hU hσ' hτ' j hq
  have h1 : ((L^[j]) (a • σ)) q = a • ((L^[j]) σ) q :=
    iterate_rawBundleConnLap_sub_const_smul g cov hc K hK hU hσ a j hq
  have h2 : ((L^[j]) ((-1 : ℝ) • τ)) q = (-1 : ℝ) • ((L^[j]) τ) q :=
    iterate_rawBundleConnLap_sub_const_smul g cov hc K hK hU hτ (-1) j hq
  change ((L^[j]) r) q = a • ((L^[j]) σ) q - ((L^[j]) τ) q
  rw [← hcongr, hadd, h1, h2, neg_one_smul ℝ, sub_eq_add_neg]

end General

/-! ### The two-form heat generator -/

local notation "SmoothOn(" σ ", " U ")" =>
  ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
    (fun x => (TotalSpace.mk x (σ x) : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U

/-- The pointwise heat generator on raw two-form sections. -/
private abbrev heatGen (g : SmoothRiemannianMetric I M)
    (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) :
    TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
  rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
    metricTwoFormCurvaturePotential g x (σ x)

private theorem heatGen_iterate_smoothOn (g : SmoothRiemannianMetric I M) {U : Set M}
    (hU : IsOpen U) {σ : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : SmoothOn(σ, U)) (j : ℕ) : SmoothOn(((heatGen g)^[j]) σ, U) :=
  iterate_smoothOn g ((LeviCivita g).alternating 2) inferInstance
    (metricTwoFormCurvaturePotential g) (metricTwoFormCurvaturePotential g).contMDiff hU hσ j

private theorem heatGen_iterate_eq_smul_sub_of_eqOn (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {σ τ r : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : SmoothOn(σ, U)) (hτ : SmoothOn(τ, U)) (a : ℝ)
    (hr : ∀ y ∈ U, r y = a • σ y - τ y) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((heatGen g)^[j]) r q = a • ((heatGen g)^[j]) σ q - ((heatGen g)^[j]) τ q :=
  iterate_eq_smul_sub_of_eqOn g ((LeviCivita g).alternating 2) inferInstance
    (metricTwoFormCurvaturePotential g) (metricTwoFormCurvaturePotential g).contMDiff
    hU hσ hτ a hr j hq

/-! ### Fibre norm algebra and scalar estimates -/

omit [T2Space M] [I.Boundaryless] in
private theorem inner_smul_self {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M) (r : ℝ)
    (α : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt g x (r • α) (r • α) = r ^ 2 * metricExteriorInnerAt g x α α := by
  rw [metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm g x α (r • α),
    metricExteriorInnerAt_smul_left]
  ring

omit [T2Space M] [I.Boundaryless] in
private theorem inner_sub_self_le {k : ℕ} (g : SmoothRiemannianMetric I M) (x : M)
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

private theorem near_split {s A n₀ n₁ n₂ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (hA : 0 ≤ A)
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

private theorem shift_arith {c A n₀ n₁ n₂ x y T : ℝ} (h0 : n₀ ≤ A) (h1 : n₁ ≤ A)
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
private def rawResidual (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M) :
    TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
      ((e q / (2 * s ^ 2) - d / (2 * s)) • (∑ k ∈ Finset.range (N + 1), s ^ k • a k q) +
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • a k q) -
    (rawBundleConnLap g ((LeviCivita g).alternating 2) (bundleGaussianPolynomial d e a N s) q -
      metricTwoFormCurvaturePotential g q (bundleGaussianPolynomial d e a N s q))

private theorem smul_rearrange {V : Type*} [AddCommGroup V] [Module ℝ V] (G X A B t : ℝ)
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
private theorem rawResidual_eq_far (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ)
    (a : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) {s : ℝ} (hs : 0 < s)
    (q : M) :
    rawResidual g d e a N s q =
      ((4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹) •
          (Real.exp (-e q / (2 * s)) •
            ((e q / 2 - d / 2 * s) • (∑ k ∈ Finset.range (N + 1), s ^ k • a k q) +
              s ^ 2 • ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • a k q)) -
        heatGen g (fun x => (4 * Real.pi * s) ^ (-d / 2) •
          (Real.exp (-e x / (2 * s)) • ∑ k ∈ Finset.range (N + 1), s ^ k • a k x)) q := by
  have hfun : bundleGaussianPolynomial d e a N s = fun x => (4 * Real.pi * s) ^ (-d / 2) •
      (Real.exp (-e x / (2 * s)) • ∑ k ∈ Finset.range (N + 1), s ^ k • a k x) := by
    funext x
    exact mul_smul _ _ _
  have hA : e q / (2 * s ^ 2) - d / (2 * s) = (s ^ 2)⁻¹ * (e q / 2 - d / 2 * s) := by
    field_simp
  have h1 := smul_rearrange ((4 * Real.pi * s) ^ (-d / 2)) (Real.exp (-e q / (2 * s)))
    (e q / (2 * s ^ 2) - d / (2 * s)) (e q / 2 - d / 2 * s) (s ^ 2)
    (∑ k ∈ Finset.range (N + 1), s ^ k • a k q)
    (∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • a k q) (pow_ne_zero 2 hs.ne') hA
  have h2 : heatGen g (bundleGaussianPolynomial d e a N s) q =
      heatGen g (fun x => (4 * Real.pi * s) ^ (-d / 2) •
        (Real.exp (-e x / (2 * s)) • ∑ k ∈ Finset.range (N + 1), s ^ k • a k x)) q := by
    rw [hfun]
  exact congrArg₂ (· - ·) h1 h2

/-- For smooth data the raw residual is a smooth section. -/
private theorem smoothOn_rawResidual (g : SmoothRiemannianMetric I M) (d : ℝ) {e : M → ℝ}
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e univ)
    {a : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (ha : ∀ k ≤ N, SmoothOn(a k, univ)) (s : ℝ) :
    SmoothOn(rawResidual g d e a N s, univ) := by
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
  have hLP : SmoothOn(heatGen g (bundleGaussianPolynomial d e a N s), univ) :=
    heatGen_iterate_smoothOn g isOpen_univ hP 1
  have hP' := hw.smul_section ((hq.smul_section (hsum (fun k => s ^ k))).add_section
    (hsum (fun k => (k : ℝ) * s ^ (k - 1))))
  exact hP'.sub_section hLP

/-- The shifted square of the generator on a smooth section is controlled by the first
three generator powers. -/
private theorem shifted_sq_bound (g : SmoothRiemannianMetric I M)
    {R : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hR : SmoothOn(R, univ)) (c : ℝ)
    {A : ℝ} (q : M)
    (h0 : metricExteriorInnerAt g q (R q) (R q) ≤ A)
    (h1 : metricExteriorInnerAt g q (heatGen g R q) (heatGen g R q) ≤ A)
    (h2 : metricExteriorInnerAt g q (heatGen g (heatGen g R) q)
      (heatGen g (heatGen g R) q) ≤ A) :
    metricExteriorInnerAt g q
        (((fun σ y => c • σ y - (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y)))^[2]) R q)
        (((fun σ y => c • σ y - (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y)))^[2]) R q) ≤
      A * (4 * c ^ 4 + 8 * c ^ 2 + 4) := by
  have hLR : SmoothOn(heatGen g R, univ) := heatGen_iterate_smoothOn g isOpen_univ hR 1
  have hL : heatGen g (fun y => c • R y - heatGen g R y) q =
      c • heatGen g R q - heatGen g (heatGen g R) q :=
    heatGen_iterate_eq_smul_sub_of_eqOn g isOpen_univ hR hLR c
      (r := fun y => c • R y - heatGen g R y) (fun _ _ => rfl) 1 (mem_univ q)
  have hΛ : ((fun σ y => c • σ y - (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
        metricTwoFormCurvaturePotential g y (σ y)))^[2]) R q =
      c • (c • R q - heatGen g R q) - heatGen g (fun y => c • R y - heatGen g R y) q := rfl
  rw [hΛ, hL]
  have hx := inner_sub_self_le g q (c • R q) (heatGen g R q)
  have hy := inner_sub_self_le g q (c • heatGen g R q) (heatGen g (heatGen g R) q)
  have hT := inner_sub_self_le g q (c • (c • R q - heatGen g R q))
    (c • heatGen g R q - heatGen g (heatGen g R) q)
  rw [inner_smul_self] at hx hy hT
  exact shift_arith h0 h1 h2 hx hy hT

/-! ### Compact parameter families -/
section ParameterFamily
variable {EQ : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  {HQ : Type*} [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} [IQ.Boundaryless]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace HQ Q] [IsManifold IQ ∞ Q] [T2Space Q]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
/-- Forgetting the time variable of the time–parameter manifold is smooth. -/
private theorem contMDiff_dropTime :
    ContMDiff ((𝓘(ℝ, ℝ).prod IQ).prod I) (IQ.prod I) ∞
      (fun z : (ℝ × Q) × M => (z.1.2, z.2)) :=
  (contMDiff_snd.comp contMDiff_fst).prodMk contMDiff_snd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
private theorem contMDiff_timeFun {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) :
    ContMDiff ((𝓘(ℝ, ℝ).prod IQ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : (ℝ × Q) × M => c z.1.1) :=
  hc.contMDiff.comp (contMDiff_fst.comp contMDiff_fst)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
private theorem pullback_energy {Q₀ : Set Q} {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun p : ℝ × Q => e p.2))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
  he.comp contMDiff_dropTime.contMDiffOn (fun _ hz => ⟨hz.1.2, mem_univ _⟩)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
private theorem pullback_section {Q₀ : Set Q}
    {b : Q → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hb : ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, b z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M))) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × Q) × M => (⟨z.2, b z.1.2 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
  hb.comp contMDiff_dropTime.contMDiffOn (fun _ hz => ⟨hz.1.2, mem_univ _⟩)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
private theorem slice_energy {Q₀ : Set Q} {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {ζ : Q} (hζ : ζ ∈ Q₀) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e ζ) univ :=
  he.comp ((contMDiffOn_const (c := ζ)).prodMk contMDiffOn_id)
    (fun x _ => ⟨hζ, mem_univ x⟩)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
private theorem slice_section {Q₀ : Set Q}
    {b : Q → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hb : ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, b z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {ζ : Q} (hζ : ζ ∈ Q₀) : SmoothOn(b ζ, univ) :=
  hb.comp ((contMDiffOn_const (c := ζ)).prodMk contMDiffOn_id)
    (fun x _ => ⟨hζ, mem_univ x⟩)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
/-- A time-polynomial combination of jointly smooth coefficient families is jointly smooth
on the time–parameter manifold. -/
private theorem smooth_timePolynomial {Q₀ : Set Q}
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    (c : ℕ → ℝ → ℝ) (hc : ∀ k, ContDiff ℝ ∞ (c k)) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × Q) × M =>
        (⟨z.2, ∑ k ∈ Finset.range (N + 1), c k z.1.1 • β z.1.2 k z.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
  ContMDiffOn.sum_bundle (b := fun z : (ℝ × Q) × M => z.2)
    (V := fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (u := fun k (z : (ℝ × Q) × M) => c k z.1.1 • β z.1.2 k z.2) contMDiffOn_snd
    (Finset.range (N + 1))
    (fun k hk => ContMDiffOn.smul_bundle (b := fun z : (ℝ × Q) × M => z.2)
      (V := fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      (f := fun z : (ℝ × Q) × M => c k z.1.1) (s := fun z : (ℝ × Q) × M => β z.1.2 k z.2)
      (contMDiff_timeFun (IQ := IQ) (I := I) (M := M) (hc k)).contMDiffOn
      (pullback_section (IQ := IQ) (b := fun ζ => β ζ k)
        (hβ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))))

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless]
  [FiniteDimensional ℝ EQ] [IQ.Boundaryless] [IsManifold IQ ∞ Q] [T2Space Q] in
/-- The second far-region section is jointly smooth on the time–parameter manifold. -/
private theorem smooth_farDerivSection {Q₀ : Set Q} {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M))) (d : ℝ) :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × Q) × M => (⟨z.2,
        (e z.1.2 z.2 / 2 - d / 2 * z.1.1) •
            (∑ k ∈ Finset.range (N + 1), z.1.1 ^ k • β z.1.2 k z.2) +
          z.1.1 ^ 2 •
            ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * z.1.1 ^ (k - 1)) • β z.1.2 k z.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) := by
  have hscal : ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (ℝ × Q) × M => e z.1.2 z.2 / 2 - d / 2 * z.1.1)
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
    ((pullback_energy he).div_const 2).sub
      (contMDiff_timeFun (IQ := IQ) (I := I) (M := M)
        (contDiff_const.mul contDiff_id)).contMDiffOn
  exact (hscal.smul_bundle
    (smooth_timePolynomial hβ (fun k s => s ^ k) (fun k => contDiff_id.pow k))).add_bundle
    ((contMDiff_timeFun (IQ := IQ) (I := I) (M := M) (contDiff_id.pow 2)).contMDiffOn.smul_bundle
      (smooth_timePolynomial hβ (fun k s => (k : ℝ) * s ^ (k - 1))
        (fun k => contDiff_const.mul (contDiff_id.pow (k - 1)))))

variable [CompactSpace M]

/-- The near bound for the raw residual over a compact set of parameters. -/
private theorem near_param
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (hβN : ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 N z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N)
    (hres : ∀ z ∈ W, ∀ s : ℝ, 0 < s →
      rawResidual g d (e z.1) (β z.1) N s z.2 =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (β z.1 N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (β z.1 N z.2))) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M, (ζ, q) ∈ K₁ → ∀ j ≤ 2,
      s ^ (4 * j) * metricExteriorInnerAt g q
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x))^[j])
            (rawResidual g d (e ζ) (β ζ) N s) q)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x))^[j])
            (rawResidual g d (e ζ) (β ζ) N s) q) ≤ A * s ^ 8 := by
  have hρQ := contMDiffOn_iterate_rawBundleConnLap_sub_partial (IP := IQ) g
    ((LeviCivita g).alternating 2) inferInstance (metricTwoFormCurvaturePotential g)
    (metricTwoFormCurvaturePotential g).contMDiff (hQ₀.prod isOpen_univ)
    (σ := fun ζ => β ζ N) hβN 1
  have hρ : ContMDiffOn ((𝓘(ℝ, ℝ).prod IQ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (ℝ × Q) × M => (⟨z.2, heatGen g (β z.1.2 N) z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) :=
    pullback_section (b := fun ζ => heatGen g (β ζ N)) hρQ
  let U : Set ((ℝ × Q) × M) := (((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M)) ∩
    (fun z : (ℝ × Q) × M => (z.1.2, z.2)) ⁻¹' W
  have hU : IsOpen U := ((isOpen_univ.prod hQ₀).prod isOpen_univ).inter
    (hW.preimage (contMDiff_dropTime (IQ := IQ) (I := I)).continuous)
  let C : Set ((ℝ × Q) × M) := ((Icc (0 : ℝ) 1 ×ˢ KQ) ×ˢ (univ : Set M)) ∩
    (fun z : (ℝ × Q) × M => (z.1.2, z.2)) ⁻¹' K₁
  have hC : IsCompact C := ((isCompact_Icc.prod hKQ).prod isCompact_univ).inter_right
    (hK₁.preimage (contMDiff_dropTime (IQ := IQ) (I := I)).continuous)
  have hCU : C ⊆ U := fun z hz =>
    ⟨⟨⟨mem_univ _, hKQ₀ hz.1.1.2⟩, mem_univ _⟩, hK₁W hz.2⟩
  obtain ⟨A, hA, hb⟩ := exists_compact_bound_iterate_twoFormHeatOperator_gaussian_source g hU
    (e := fun p : ℝ × Q => e p.2) (τ := Prod.fst)
    ((pullback_energy he).mono inter_subset_left) contMDiff_fst
    (ρ := fun p : ℝ × Q => heatGen g (β p.2 N)) (hρ.mono inter_subset_left) hC hCU
    (fun z hz => he0 z.1.2 hz.1.1.2 z.2) hd hN
    (fun p : ℝ × Q => rawResidual g d (e p.2) (β p.2) N p.1)
    (fun z hz hpos => hres (z.1.2, z.2) hz.2 z.1.1 hpos)
  refine ⟨A, hA, fun ζ hζ s hs q hq j hj => ?_⟩
  exact hb ((s, ζ), q) ⟨⟨⟨⟨hs.1.le, hs.2⟩, hζ⟩, mem_univ _⟩, hq⟩ hs j hj

/-- The far bound for the raw residual over a compact set of parameters. -/
private theorem far_param
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    {K₂ : Set (Q × M)} (hK₂ : IsClosed K₂) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M, (ζ, q) ∈ K₂ → ∀ j ≤ 2,
      metricExteriorInnerAt g q
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x))^[j])
            (rawResidual g d (e ζ) (β ζ) N s) q)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x))^[j])
            (rawResidual g d (e ζ) (β ζ) N s) q) ≤ A * s ^ 4 := by
  let C : Set ((ℝ × Q) × M) := ((Icc (0 : ℝ) 1 ×ˢ KQ) ×ˢ (univ : Set M)) ∩
    (fun z : (ℝ × Q) × M => (z.1.2, z.2)) ⁻¹' K₂
  have hC : IsCompact C := ((isCompact_Icc.prod hKQ).prod isCompact_univ).inter_right
    (hK₂.preimage (contMDiff_dropTime (IQ := IQ) (I := I)).continuous)
  have hCU : C ⊆ ((univ : Set ℝ) ×ˢ Q₀) ×ˢ (univ : Set M) := fun z hz =>
    ⟨⟨mem_univ _, hKQ₀ hz.1.1.2⟩, mem_univ _⟩
  obtain ⟨A, hA, hb⟩ :=
    exists_compact_bound_iterate_twoFormHeatOperator_gaussian_column_offDiagonal g
    ((isOpen_univ.prod hQ₀).prod isOpen_univ)
    (e := fun p : ℝ × Q => e p.2) (τ := Prod.fst) (pullback_energy he) contMDiff_fst
    (σ₁ := fun p x => ∑ k ∈ Finset.range (N + 1), p.1 ^ k • β p.2 k x)
    (σ₂ := fun p x => (e p.2 x / 2 - d / 2 * p.1) •
        (∑ k ∈ Finset.range (N + 1), p.1 ^ k • β p.2 k x) +
      p.1 ^ 2 • ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * p.1 ^ (k - 1)) • β p.2 k x)
    (smooth_timePolynomial hβ (fun k s => s ^ k) (fun k => contDiff_id.pow k))
    (smooth_farDerivSection he hβ d) hC hCU hc₀
    (fun z hz => hgap (z.1.2, z.2) hz.2 hz.1.1.2) hd
    (fun p : ℝ × Q => rawResidual g d (e p.2) (β p.2) N p.1)
    (fun z _ hpos => rawResidual_eq_far g d (e z.1.2) (β z.1.2) N hpos z.2)
  refine ⟨A, hA, fun ζ hζ s hs q hq j hj => ?_⟩
  exact hb ((s, ζ), q) ⟨⟨⟨⟨hs.1.le, hs.2⟩, hζ⟩, mem_univ _⟩, hq⟩ hs j hj

/-- The first three generator powers of the raw residual over a compact set of parameters. -/
private theorem iterate_param
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N)
    (hres : ∀ z ∈ W, ∀ s : ℝ, 0 < s →
      rawResidual g d (e z.1) (β z.1) N s z.2 =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (β z.1 N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (β z.1 N z.2))) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (rawResidual g d (e ζ) (β ζ) N s q)
        (rawResidual g d (e ζ) (β ζ) N s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x))^[1])
            (rawResidual g d (e ζ) (β ζ) N s) q)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x))^[1])
            (rawResidual g d (e ζ) (β ζ) N s) q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x))^[2])
            (rawResidual g d (e ζ) (β ζ) N s) q)
        (((fun σ x => rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x))^[2])
            (rawResidual g d (e ζ) (β ζ) N s) q) ≤ A := by
  obtain ⟨A₁, hA₁, h₁⟩ := near_param g hQ₀ he
    (hβ N le_rfl) hKQ hKQ₀ he0 hW hK₁ hK₁W hd hN hres
  obtain ⟨A₂, hA₂, h₂⟩ := far_param g hQ₀ he hβ
    hKQ hKQ₀ hK₂ hc₀ hgap hd
  refine ⟨A₁ + A₂, add_nonneg hA₁ hA₂, fun ζ hζ s hs q => ?_⟩
  have hs4 : (0 : ℝ) ≤ s ^ 4 := pow_nonneg hs.1.le 4
  have hs41 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  rcases hcover (⟨hζ, mem_univ q⟩ : (ζ, q) ∈ KQ ×ˢ (univ : Set M)) with hq | hq
  · obtain ⟨n0, n1, n2⟩ := near_split hs.1 hs.2 hA₁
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
private theorem shifted_param
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N)
    (hres : ∀ z ∈ W, ∀ s : ℝ, 0 < s →
      rawResidual g d (e z.1) (β z.1) N s z.2 =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (β z.1 N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (β z.1 N z.2)))
    (c₁ : ℝ) :
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (rawResidual g d (e ζ) (β ζ) N s q)
        (rawResidual g d (e ζ) (β ζ) N s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q
        (((fun σ y => c₁ • σ y - (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y)))^[2])
            (rawResidual g d (e ζ) (β ζ) N s) q)
        (((fun σ y => c₁ • σ y - (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
          metricTwoFormCurvaturePotential g y (σ y)))^[2])
            (rawResidual g d (e ζ) (β ζ) N s) q) ≤ A := by
  obtain ⟨A, hA, h⟩ := iterate_param g hQ₀ he hβ
    hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap hd hN hres
  have hfac : (1 : ℝ) ≤ 4 * c₁ ^ 4 + 8 * c₁ ^ 2 + 4 := by
    nlinarith [sq_nonneg c₁, sq_nonneg (c₁ ^ 2)]
  refine ⟨A * (4 * c₁ ^ 4 + 8 * c₁ ^ 2 + 4), mul_nonneg hA (by positivity),
    fun ζ hζ s hs q => ?_⟩
  obtain ⟨n0, n1, n2⟩ := h ζ hζ s hs q
  have hs4 : (0 : ℝ) ≤ s ^ 4 := pow_nonneg hs.1.le 4
  have hs41 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have hAA : A ≤ A * (4 * c₁ ^ 4 + 8 * c₁ ^ 2 + 4) := le_mul_of_one_le_right hA hfac
  have hR := smoothOn_rawResidual g d (slice_energy he (hKQ₀ hζ))
    (fun k hk => slice_section (IQ := IQ) (b := fun ζ => β ζ k) (hβ k hk) (hKQ₀ hζ)) s
    (N := N)
  exact ⟨n0.trans (mul_le_mul_of_nonneg_right hAA hs4),
    shifted_sq_bound g hR c₁ q (n0.trans (mul_le_of_le_one_right hA hs41))
      (n1.trans (mul_le_of_le_one_right hA hs41)) n2⟩

/-- **Near bound.** Let `R ζ s = P' ζ s - L (P ζ s)` be the heat residual of the Gaussian
column `P ζ s = bundleGaussianPolynomial d (e ζ) (β ζ) N s` with its explicit time
derivative `P' ζ s`, for parameters `ζ` in a manifold `Q`. On a closed set `K₁` of
parameter–point pairs inside an open set `W` on which `R ζ s` is the single Gaussian
source `-((4πs)^(-d/2) exp(-e ζ/(2s)) s^N) • L (β ζ N)`, the first three generator powers
satisfy `s^(4j) |L^j (R ζ s)|² ≤ A s^8`, uniformly for `ζ` in a compact set and
`0 < s ≤ 1`, provided `e ≥ 0` there, `d ≤ 4` and `6 ≤ N`. -/
theorem exists_near_bound_iterate_gaussianColumn_heatResidual_parameter
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (hβN : ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 N z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
        metricTwoFormCurvaturePotential g x (σ x)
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
  exact near_param g hQ₀ he hβN hKQ hKQ₀ he0 hW hK₁ hK₁W hd hN hres

/-- **Far bound.** With `R ζ s` the heat residual of the Gaussian column as in
`exists_near_bound_iterate_gaussianColumn_heatResidual_parameter`: on a closed set `K₂` of
parameter–point pairs on which the energy has a positive gap `e ≥ c₀ > 0`, the first three
generator powers satisfy `|L^j (R ζ s)|² ≤ A s^4`, uniformly for `ζ` in a compact set and
`0 < s ≤ 1`, provided `d ≤ 4`. -/
theorem exists_far_bound_iterate_gaussianColumn_heatResidual_parameter
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    {K₂ : Set (Q × M)} (hK₂ : IsClosed K₂) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
        metricTwoFormCurvaturePotential g x (σ x)
    let R := fun (ζ : Q) (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e ζ q / (2 * s))) •
        ((e ζ q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • β ζ k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β ζ k q) -
        L (bundleGaussianPolynomial d (e ζ) (β ζ) N s) q
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M, (ζ, q) ∈ K₂ → ∀ j ≤ 2,
      metricExteriorInnerAt g q ((L^[j]) (R ζ s) q) ((L^[j]) (R ζ s) q) ≤ A * s ^ 4 := by
  intro L R
  exact far_param g hQ₀ he hβ hKQ hKQ₀ hK₂ hc₀ hgap hd

/-- **Generator powers of the residual over a compact parameter family.** Let
`R ζ s = P' ζ s - L (P ζ s)` be the heat residual of the Gaussian column
`P ζ s = bundleGaussianPolynomial d (e ζ) (β ζ) N s`, with energy and coefficients jointly
smooth over an open set `Q₀` of parameters, `e ≥ 0` over a compact `KQ ⊆ Q₀`, `d ≤ 4` and
`6 ≤ N`. If the parameter–point pairs over `KQ` are covered by a closed set `K₁` inside an
open set `W` on which `R ζ s` is the single Gaussian source
`-((4πs)^(-d/2) exp(-e ζ/(2s)) s^N) • L (β ζ N)`, and a closed set `K₂` on which
`e ≥ c₀ > 0`, then `|R ζ s|² ≤ A s⁴`, `|L (R ζ s)|² ≤ A s⁴` and `|L (L (R ζ s))|² ≤ A`,
uniformly in `ζ ∈ KQ`, the point and `0 < s ≤ 1`. -/
theorem exists_bound_iterate_gaussianColumn_heatResidual_parameter
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
        metricTwoFormCurvaturePotential g x (σ x)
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
  exact iterate_param g hQ₀ he hβ hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap hd hN hres

/-- **Uniform residual bounds over a compact parameter family.** In the situation of
`exists_bound_iterate_gaussianColumn_heatResidual_parameter`, for every real shift `c₁` the
residual `R ζ s` satisfies `|R ζ s|² ≤ A s⁴` and `|(c₁ - L)² (R ζ s)|² ≤ A`, uniformly in
the parameter `ζ ∈ KQ`, the point and `0 < s ≤ 1`. -/
theorem exists_bound_gaussianColumn_heatResidual_parameter
    (g : SmoothRiemannianMetric I M) {Q₀ : Set Q} (hQ₀ : IsOpen Q₀) {e : Q → M → ℝ}
    (he : ContMDiffOn (IQ.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)))
    {β : Q → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {N : ℕ}
    (hβ : ∀ j ≤ N, ContMDiffOn (IQ.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : Q × M => (⟨z.2, β z.1 j z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (Q₀ ×ˢ (univ : Set M)))
    {KQ : Set Q} (hKQ : IsCompact KQ) (hKQ₀ : KQ ⊆ Q₀)
    (he0 : ∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q)
    {W K₁ K₂ : Set (Q × M)} (hW : IsOpen W) (hK₁ : IsClosed K₁) (hK₁W : K₁ ⊆ W)
    (hK₂ : IsClosed K₂) (hcover : KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hgap : ∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2)
    {d : ℝ} (hd : d ≤ 4) (hN : 6 ≤ N) (c₁ : ℝ) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
        metricTwoFormCurvaturePotential g x (σ x)
    let R := fun (ζ : Q) (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e ζ q / (2 * s))) •
        ((e ζ q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • β ζ k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β ζ k q) -
        L (bundleGaussianPolynomial d (e ζ) (β ζ) N s) q
    let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      c₁ • σ x - L σ x
    (∀ z ∈ W, ∀ s : ℝ, 0 < s → R z.1 s z.2 =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) •
        L (β z.1 N) z.2) →
    ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (R ζ s q) (R ζ s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q ((Λ₀^[2]) (R ζ s) q) ((Λ₀^[2]) (R ζ s) q) ≤ A := by
  intro L R Λ₀ hres
  exact shifted_param g hQ₀ he hβ hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap hd hN hres c₁

/-- The instance hypotheses on the parameter manifold are satisfied by the product
`M × (E [⋀^Fin 2]→L[ℝ] ℝ)` of centres and input covectors. -/
example (g : SmoothRiemannianMetric I M) : True := by
  have _h := @exists_bound_gaussianColumn_heatResidual_parameter E _ _ _ H _ I M _ _ _ _ _
    (E × (E [⋀^Fin 2]→L[ℝ] ℝ)) _ _ _ (ModelProd H (E [⋀^Fin 2]→L[ℝ] ℝ)) _
    (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) _ (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) _ _ _ _ _ g
  trivial

end ParameterFamily

end IndexTheory
