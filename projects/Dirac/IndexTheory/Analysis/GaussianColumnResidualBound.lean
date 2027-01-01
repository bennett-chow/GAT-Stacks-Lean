import IndexTheory.Analysis.TwoFormGaussianOffDiagonal
import IndexTheory.Analysis.BundleGaussianPolynomial
import IndexTheory.Connection.ConnectionPotentialLaplacianLinearity

/-! # Uniform small-time bounds for the heat residual of a global Gaussian column

For a global nonnegative phase `e`, global smooth two-form coefficients `b k` and
`s > 0`, the Gaussian column is `P s = bundleGaussianPolynomial d e b N s` and its
fibrewise time derivative is the explicit section `P' s`. With the pointwise heat
generator `L σ = rawBundleConnLap σ - K σ` the heat residual is `R s = P' s - L (P s)`.

* `exists_compact_bound_iterate_twoFormHeatOperator_gaussian_source` (the `K₁`
  estimate): on a compact parameter family where the residual is a single Gaussian
  source `-(4πτ)^(-d/2) exp(-e/(2τ)) τ^N • ρ`, one has
  `τ^(4j) |L^j R|² ≤ A τ^8` for `j ≤ 2`.
* `exists_compact_bound_iterate_twoFormHeatOperator_gaussian_column_offDiagonal` (the
  `K₂` estimate): on a compact parameter family with a positive phase gap,
  `|L^j R|² ≤ A τ^4` for `j ≤ 2`.
* `exists_bound_iterate_gaussianColumn_heatResidual`: the three pointwise bounds
  `|R s|² ≤ A s⁴`, `|L (R s)|² ≤ A s⁴`, `|L (L (R s))|² ≤ A` for `0 < s ≤ 1`.
* `exists_bound_gaussianColumn_heatResidual_of_sections` and
  `exists_bound_gaussianColumn_heatResidual`: `|R s|² ≤ A s⁴` and
  `|(c₀ - L)² (R s)|² ≤ A` for every real shift `c₀`.
-/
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

private theorem iterate_eq_smul_of_eqOn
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
    iterate_congr_on g cov hc K hK hU hσ' (fun y hy => (hr y hy).symm) j hq
  have h1 : ((L^[j]) (a • σ)) q = a • ((L^[j]) σ) q :=
    iterate_rawBundleConnLap_sub_const_smul g cov hc K hK hU hσ a j hq
  exact hcongr.symm.trans h1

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

local notation "Smooth(" σ ")" =>
  ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
    (fun x => (TotalSpace.mk x (σ x) : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))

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

private theorem heatGen_iterate_eq_smul_of_eqOn (g : SmoothRiemannianMetric I M) {U : Set M}
    (hU : IsOpen U) {σ r : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : SmoothOn(σ, U)) (a : ℝ) (hr : ∀ y ∈ U, r y = a • σ y) (j : ℕ) {q : M}
    (hq : q ∈ U) : ((heatGen g)^[j]) r q = a • ((heatGen g)^[j]) σ q :=
  iterate_eq_smul_of_eqOn g ((LeviCivita g).alternating 2) inferInstance
    (metricTwoFormCurvaturePotential g) (metricTwoFormCurvaturePotential g).contMDiff
    hU hσ a hr j hq

private theorem heatGen_iterate_eq_smul_sub_of_eqOn (g : SmoothRiemannianMetric I M)
    {U : Set M} (hU : IsOpen U) {σ τ r : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : SmoothOn(σ, U)) (hτ : SmoothOn(τ, U)) (a : ℝ)
    (hr : ∀ y ∈ U, r y = a • σ y - τ y) (j : ℕ) {q : M} (hq : q ∈ U) :
    ((heatGen g)^[j]) r q = a • ((heatGen g)^[j]) σ q - ((heatGen g)^[j]) τ q :=
  iterate_eq_smul_sub_of_eqOn g ((LeviCivita g).alternating 2) inferInstance
    (metricTwoFormCurvaturePotential g) (metricTwoFormCurvaturePotential g).contMDiff
    hU hσ hτ a hr j hq

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem smoothOn_gaussian_smul {U : Set M} {e : M → ℝ}
    (he : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ e U) (s : ℝ)
    {σ : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hσ : SmoothOn(σ, U)) :
    SmoothOn(fun x => Real.exp (-e x / (2 * s)) • σ x, U) :=
  (Real.contDiff_exp.contMDiff.comp_contMDiffOn (he.neg.div_const (2 * s))).smul_section hσ

/-! ### Fibre norm algebra -/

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

/-! ### Scalar estimates -/

private theorem gaussPref_sq_mul_le {d s : ℝ} (hd : d ≤ 4) (hs0 : 0 < s) (hs1 : s ≤ 1) :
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

private theorem near_arith {s G C A X : ℝ} {N j : ℕ} (hs0 : 0 < s) (hs1 : s ≤ 1)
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

private theorem far_arith {s G C A₁ A₂ X₁ X₂ : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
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

/-! ### The two estimates on compact parameter families -/
section Parameter
variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [T2Space P]

private theorem near_bound (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {ρ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hρ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, ρ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (he0 : ∀ z ∈ C, 0 ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    (R : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hR : ∀ z ∈ U, 0 < τ z.1 → R z.1 z.2 =
      (-((4 * Real.pi * τ z.1) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * τ z.1))) *
        τ z.1 ^ N) • ρ z.1 z.2) :
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc (0 : ℝ) 1 → ∀ j ≤ 2,
      τ z.1 ^ (4 * j) * metricExteriorInnerAt g z.2 (((heatGen g)^[j]) (R z.1) z.2)
        (((heatGen g)^[j]) (R z.1) z.2) ≤ A * τ z.1 ^ 8 := by
  obtain ⟨A, hA, hb⟩ := exists_compact_bound_iterate_twoFormHeatOperator_gaussian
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
  let u : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
    fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • ρ z.1 x
  have hu : SmoothOn(u, S) := smoothOn_gaussian_smul heS (τ z.1) hρS
  have hbz : metricExteriorInnerAt g z.2 (τ z.1 ^ (2 * j) • ((heatGen g)^[j]) u z.2)
      (τ z.1 ^ (2 * j) • ((heatGen g)^[j]) u z.2) ≤ A := hb z hz ht.1 j hj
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
  have h1 : ((heatGen g)^[j]) (R z.1) z.2 =
      (-((4 * Real.pi * τ z.1) ^ (-d / 2)) * τ z.1 ^ N) • ((heatGen g)^[j]) u z.2 :=
    heatGen_iterate_eq_smul_of_eqOn g hS hu _ hRu j hzS
  rw [h1, inner_smul_self]
  rw [inner_smul_self] at hbz
  exact near_arith ht.1 ht.2 hN (gaussPref_sq_mul_le hd ht.1 ht.2) hA hbz

private theorem far_bound (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ₁ σ₂ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ₁ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ₁ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    (hσ₂ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ₂ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    {c : ℝ} (hc : 0 < c) (hec : ∀ z ∈ C, c ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4)
    (R : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hR : ∀ z ∈ U, 0 < τ z.1 → R z.1 z.2 =
      ((4 * Real.pi * τ z.1) ^ (-d / 2) * (τ z.1 ^ 2)⁻¹) •
          (Real.exp (-e z.1 z.2 / (2 * τ z.1)) • σ₂ z.1 z.2) -
        heatGen g (fun x => (4 * Real.pi * τ z.1) ^ (-d / 2) •
          (Real.exp (-e z.1 x / (2 * τ z.1)) • σ₁ z.1 x)) z.2) :
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc (0 : ℝ) 1 → ∀ j ≤ 2,
      metricExteriorInnerAt g z.2 (((heatGen g)^[j]) (R z.1) z.2)
        (((heatGen g)^[j]) (R z.1) z.2) ≤ A * τ z.1 ^ 4 := by
  obtain ⟨A₁, hA₁, hb₁⟩ :=
    exists_compact_bound_iterate_twoFormHeatOperator_gaussian_offDiagonal
      g hU he hτ hσ₁ hC hCU hc hec 3 0 ((12 : ℕ) : ℝ) 1
  obtain ⟨A₂, hA₂, hb₂⟩ :=
    exists_compact_bound_iterate_twoFormHeatOperator_gaussian_offDiagonal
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
  let u₁ : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
    fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ₁ z.1 x
  let u₂ : ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ :=
    fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ₂ z.1 x
  have hu₁ : SmoothOn(u₁, S) := smoothOn_gaussian_smul heS (τ z.1) hσ₁S
  have hu₂ : SmoothOn(u₂, S) := smoothOn_gaussian_smul heS (τ z.1) hσ₂S
  have h₁ : τ z.1 ^ (0 : ℝ) * metricExteriorInnerAt g z.2 (((heatGen g)^[j + 1]) u₁ z.2)
      (((heatGen g)^[j + 1]) u₁ z.2) ≤ A₁ * τ z.1 ^ ((12 : ℕ) : ℝ) :=
    hb₁ z hz ht (j + 1) (by omega)
  have h₂ : τ z.1 ^ (0 : ℝ) * metricExteriorInnerAt g z.2 (((heatGen g)^[j]) u₂ z.2)
      (((heatGen g)^[j]) u₂ z.2) ≤ A₂ * τ z.1 ^ ((12 : ℕ) : ℝ) :=
    hb₂ z hz ht j hj
  rw [Real.rpow_zero, one_mul, Real.rpow_natCast] at h₁ h₂
  have hGu : SmoothOn((4 * Real.pi * τ z.1) ^ (-d / 2) • u₁, S) :=
    (contMDiffOn_const (c := (4 * Real.pi * τ z.1) ^ (-d / 2))).smul_section hu₁
  have hLu : SmoothOn(heatGen g ((4 * Real.pi * τ z.1) ^ (-d / 2) • u₁), S) :=
    heatGen_iterate_smoothOn g hS hGu 1
  have hLj : ((heatGen g)^[j]) (heatGen g ((4 * Real.pi * τ z.1) ^ (-d / 2) • u₁)) z.2 =
      (4 * Real.pi * τ z.1) ^ (-d / 2) • ((heatGen g)^[j + 1]) u₁ z.2 :=
    heatGen_iterate_eq_smul_of_eqOn g hS hu₁ ((4 * Real.pi * τ z.1) ^ (-d / 2))
      (r := (4 * Real.pi * τ z.1) ^ (-d / 2) • u₁) (fun _ _ => rfl) (j + 1) hzS
  have hid : ((heatGen g)^[j]) (R z.1) z.2 =
      ((4 * Real.pi * τ z.1) ^ (-d / 2) * (τ z.1 ^ 2)⁻¹) • ((heatGen g)^[j]) u₂ z.2 -
        (4 * Real.pi * τ z.1) ^ (-d / 2) • ((heatGen g)^[j + 1]) u₁ z.2 := by
    rw [← hLj]
    exact heatGen_iterate_eq_smul_sub_of_eqOn g hS hu₂ hLu _
      (fun y hy => hR (z.1, y) hy ht.1) j hzS
  rw [hid]
  refine (inner_sub_self_le g z.2 _ _).trans ?_
  rw [inner_smul_self, inner_smul_self]
  exact far_arith ht.1 ht.2 (gaussPref_sq_mul_le hd ht.1 ht.2) hC0 hA₁ hA₂ h₁ h₂

/-- **The near estimate (`K₁`).** On a compact parameter family `C` inside an open
domain `U` on which the section `R` is the single Gaussian source
`-((4πτ)^(-d/2) exp(-e/(2τ)) τ^N) • ρ` with a jointly smooth `ρ` and a nonnegative
phase, the first three powers of the two-form heat generator satisfy
`τ^(4j) |L^j R|² ≤ A τ^8` for `0 < τ ≤ 1`, provided `d ≤ 4` and `6 ≤ N`. The only
analytic input is the compact-family Gaussian bound. -/
theorem exists_compact_bound_iterate_twoFormHeatOperator_gaussian_source
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {ρ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hρ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, ρ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (he0 : ∀ z ∈ C, 0 ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    (R : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hR : ∀ z ∈ U, 0 < τ z.1 → R z.1 z.2 =
      (-((4 * Real.pi * τ z.1) ^ (-d / 2) * Real.exp (-e z.1 z.2 / (2 * τ z.1))) *
        τ z.1 ^ N) • ρ z.1 z.2) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
        metricTwoFormCurvaturePotential g x (σ x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc (0 : ℝ) 1 → ∀ j ≤ 2,
      τ z.1 ^ (4 * j) * metricExteriorInnerAt g z.2 ((L^[j]) (R z.1) z.2)
        ((L^[j]) (R z.1) z.2) ≤ A * τ z.1 ^ 8 :=
  near_bound g hU he hτ hρ hC hCU he0 hd hN R hR

/-- **The far estimate (`K₂`).** On a compact parameter family `C` with a positive
phase gap, inside an open domain `U` on which the section `R` is the residual
`(4πτ)^(-d/2) τ^(-2) exp(-e/(2τ)) • σ₂ - L ((4πτ)^(-d/2) exp(-e/(2τ)) • σ₁)` of two
jointly smooth families, the first three powers of the two-form heat generator satisfy
`|L^j R|² ≤ A τ^4` for `0 < τ ≤ 1`, provided `d ≤ 4`. The only analytic input is the
compact-family off-diagonal Gaussian bound. -/
theorem exists_compact_bound_iterate_twoFormHeatOperator_gaussian_column_offDiagonal
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ₁ σ₂ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ₁ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ₁ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    (hσ₂ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ₂ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    {c : ℝ} (hc : 0 < c) (hec : ∀ z ∈ C, c ≤ e z.1 z.2) {d : ℝ} (hd : d ≤ 4)
    (R : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
        metricTwoFormCurvaturePotential g x (σ x)
    (∀ z ∈ U, 0 < τ z.1 → R z.1 z.2 =
      ((4 * Real.pi * τ z.1) ^ (-d / 2) * (τ z.1 ^ 2)⁻¹) •
          (Real.exp (-e z.1 z.2 / (2 * τ z.1)) • σ₂ z.1 z.2) -
        L (fun x => (4 * Real.pi * τ z.1) ^ (-d / 2) •
          (Real.exp (-e z.1 x / (2 * τ z.1)) • σ₁ z.1 x)) z.2) →
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc (0 : ℝ) 1 → ∀ j ≤ 2,
      metricExteriorInnerAt g z.2 ((L^[j]) (R z.1) z.2) ((L^[j]) (R z.1) z.2) ≤
        A * τ z.1 ^ 4 := by
  intro L hR
  exact far_bound g hU he hτ hσ₁ hσ₂ hC hCU hc hec hd R hR

end Parameter

/-! ### The Gaussian column over the time parameter -/

/-- The polynomial part of the column. -/
private def colPolyOne (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ)
    (s : ℝ) (y : M) : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ k ∈ Finset.range (N + 1), s ^ k • b k y

/-- The polynomial part of `s²` times the time derivative of the column. -/
private def colPolyTwo (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ)
    (s : ℝ) (y : M) : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ :=
  ∑ k ∈ Finset.range (N + 1),
    ((e y / 2 - d / 2 * s) * s ^ k + s ^ 2 * ((k : ℝ) * s ^ (k - 1))) • b k y

/-- The fibrewise time derivative of the column. -/
private def colDeriv (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ)
    (s : ℝ) (q : M) : TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
    ((e q / (2 * s ^ 2) - d / (2 * s)) • (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
      ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q)

/-- The heat residual of the column. -/
private def colResidual (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ)
    (s : ℝ) (q : M) : TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  colDeriv d e b N s q - heatGen g (bundleGaussianPolynomial d e b N s) q

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem bundleGaussianPolynomial_eq_smul (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) :
    bundleGaussianPolynomial d e b N s = fun x =>
      (4 * Real.pi * s) ^ (-d / 2) • (Real.exp (-e x / (2 * s)) • colPolyOne b N s x) := by
  funext y
  change ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e y / (2 * s))) •
      (∑ k ∈ Finset.range (N + 1), s ^ k • b k y) = _
  exact mul_smul _ _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem colPolyTwo_eq (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) {s : ℝ} (hs : s ≠ 0)
    (q : M) :
    colPolyTwo d e b N s q = s ^ 2 • ((e q / (2 * s ^ 2) - d / (2 * s)) •
      (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
        ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) := by
  unfold colPolyTwo
  rw [Finset.smul_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_smul, ← add_smul, smul_smul]
  congr 1
  field_simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
private theorem colDeriv_eq (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) {s : ℝ} (hs : s ≠ 0)
    (q : M) :
    colDeriv d e b N s q = ((4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹) •
      (Real.exp (-e q / (2 * s)) • colPolyTwo d e b N s q) := by
  have hinv : (s ^ 2)⁻¹ * s ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hs)
  rw [colPolyTwo_eq d e b N hs q, smul_smul, smul_smul]
  unfold colDeriv
  congr 1
  calc (4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))
      = (4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s)) * ((s ^ 2)⁻¹ * s ^ 2) := by
        rw [hinv, mul_one]
    _ = (4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹ * Real.exp (-e q / (2 * s)) * s ^ 2 := by
        ring

omit [I.Boundaryless] in
private theorem colResidual_eq (g : SmoothRiemannianMetric I M) (d : ℝ) (e : M → ℝ)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) {s : ℝ} (hs : 0 < s)
    (q : M) :
    colResidual g d e b N s q =
      ((4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹) •
          (Real.exp (-e q / (2 * s)) • colPolyTwo d e b N s q) -
        heatGen g (fun x => (4 * Real.pi * s) ^ (-d / 2) •
          (Real.exp (-e x / (2 * s)) • colPolyOne b N s x)) q := by
  unfold colResidual
  rw [colDeriv_eq d e b N hs.ne' q, bundleGaussianPolynomial_eq_smul d e b N s]

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem jointSmooth_sum_smul
    {b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hb : ∀ k, Smooth(b k))
    (S : Finset ℕ) {c : ℕ → ℝ × M → ℝ}
    (hc : ∀ k, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (c k)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, ∑ k ∈ S, c k z • b k z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      univ :=
  (ContMDiff.sum_bundle contMDiff_snd S (fun k _ =>
    (hc k).smul_bundle ((hb k).comp contMDiff_snd))).contMDiffOn

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem smoothOn_colPolyOne
    {b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hb : ∀ k, Smooth(b k))
    (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, colPolyOne b N z.1 z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      univ :=
  jointSmooth_sum_smul hb (Finset.range (N + 1)) (c := fun k z => z.1 ^ k)
    (fun k => contMDiff_fst.pow k)

omit [FiniteDimensional ℝ E] [T2Space M] [I.Boundaryless] in
private theorem smoothOn_colPolyTwo (d : ℝ) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    {b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hb : ∀ k, Smooth(b k))
    (N : ℕ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, colPolyTwo d e b N z.1 z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      univ :=
  jointSmooth_sum_smul hb (Finset.range (N + 1))
    (c := fun k z => (e z.2 / 2 - d / 2 * z.1) * z.1 ^ k +
      z.1 ^ 2 * ((k : ℝ) * z.1 ^ (k - 1)))
    (fun k => ((((he.comp contMDiff_snd).div_const 2).sub
      (contMDiff_const.mul contMDiff_fst)).mul (contMDiff_fst.pow k)).add
        ((contMDiff_fst.pow 2).mul (contMDiff_const.mul (contMDiff_fst.pow (k - 1)))))

private theorem colResidual_smoothOn (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
    {b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hb : ∀ k, Smooth(b k))
    (d : ℝ) (N : ℕ) {s : ℝ} (hs : 0 < s) : SmoothOn(colResidual g d e b N s, univ) := by
  have h1 : SmoothOn(colPolyOne b N s, univ) :=
    (smoothOn_colPolyOne hb N).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => mem_univ _)
  have h2 : SmoothOn(colPolyTwo d e b N s, univ) :=
    (smoothOn_colPolyTwo d he hb N).comp (contMDiffOn_const.prodMk contMDiffOn_id)
      (fun _ _ => mem_univ _)
  have hu₁ : SmoothOn(fun x => Real.exp (-e x / (2 * s)) • colPolyOne b N s x, univ) :=
    smoothOn_gaussian_smul he.contMDiffOn s h1
  have hu₂ : SmoothOn(fun x => Real.exp (-e x / (2 * s)) • colPolyTwo d e b N s x, univ) :=
    smoothOn_gaussian_smul he.contMDiffOn s h2
  have hGu : SmoothOn(fun x => (4 * Real.pi * s) ^ (-d / 2) •
      (Real.exp (-e x / (2 * s)) • colPolyOne b N s x), univ) :=
    (contMDiffOn_const (c := (4 * Real.pi * s) ^ (-d / 2))).smul_section hu₁
  have hL : SmoothOn(heatGen g (fun x => (4 * Real.pi * s) ^ (-d / 2) •
      (Real.exp (-e x / (2 * s)) • colPolyOne b N s x)), univ) :=
    heatGen_iterate_smoothOn g isOpen_univ hGu 1
  have hau : SmoothOn(fun x => ((4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹) •
      (Real.exp (-e x / (2 * s)) • colPolyTwo d e b N s x), univ) :=
    (contMDiffOn_const (c := (4 * Real.pi * s) ^ (-d / 2) * (s ^ 2)⁻¹)).smul_section hu₂
  refine (hau.sub_section hL).congr (fun y _ => ?_)
  exact congrArg (fun v => (TotalSpace.mk y v : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
    (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (colResidual_eq g d e b N hs y)

private theorem core_bound (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ q, 0 ≤ e q)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (hb : ∀ k, Smooth(b k))
    {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    {W K₁ K₂ : Set M} (hW : IsOpen W) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁W : K₁ ⊆ W) (hcover : K₁ ∪ K₂ = univ) {c : ℝ} (hc : 0 < c)
    (hec : ∀ q ∈ K₂, c ≤ e q)
    (hres : ∀ q ∈ W, ∀ s : ℝ, 0 < s → colResidual g d e b N s q =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        heatGen g (b N) q) :
    ∃ A ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (colResidual g d e b N s q)
        (colResidual g d e b N s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q (heatGen g (colResidual g d e b N s) q)
        (heatGen g (colResidual g d e b N s) q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q (heatGen g (heatGen g (colResidual g d e b N s)) q)
        (heatGen g (heatGen g (colResidual g d e b N s)) q) ≤ A := by
  have he' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun (_ : ℝ) (x : M) => e x)) univ :=
    (he.comp contMDiff_snd).contMDiffOn
  have hρ : Smooth(heatGen g (b N)) :=
    contMDiffOn_univ.mp (heatGen_iterate_smoothOn g isOpen_univ (hb N).contMDiffOn 1)
  have hρ' : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, heatGen g (b N) z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (univ ×ˢ W) :=
    (hρ.comp contMDiff_snd).contMDiffOn
  obtain ⟨A₁, hA₁, h₁⟩ := near_bound (IP := 𝓘(ℝ, ℝ)) g (isOpen_univ.prod hW)
    (e := fun _ x => e x) (τ := fun s => s) (he'.mono (subset_univ _)) contMDiff_id
    (ρ := fun _ => heatGen g (b N)) hρ' (C := Icc (0 : ℝ) 1 ×ˢ K₁)
    (isCompact_Icc.prod hK₁) (prod_mono (subset_univ _) hK₁W) (fun z _ => he0 z.2) hd hN
    (colResidual g d e b N) (fun z hz ht => hres z.2 hz.2 z.1 ht)
  obtain ⟨A₂, hA₂, h₂⟩ := far_bound (IP := 𝓘(ℝ, ℝ)) g isOpen_univ
    (e := fun _ x => e x) (τ := fun s => s) he' contMDiff_id
    (smoothOn_colPolyOne hb N) (smoothOn_colPolyTwo d he hb N)
    (C := Icc (0 : ℝ) 1 ×ˢ K₂) (isCompact_Icc.prod hK₂) (subset_univ _) hc
    (fun z hz => hec z.2 hz.2) hd (colResidual g d e b N)
    (fun z _ ht => colResidual_eq g d e b N ht z.2)
  refine ⟨A₁ + A₂, add_nonneg hA₁ hA₂, ?_⟩
  intro s hs q
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have hp4 : (0 : ℝ) ≤ s ^ 4 := by positivity
  have hq : q ∈ K₁ ∪ K₂ := by rw [hcover]; exact mem_univ q
  rcases hq with hq | hq
  · have hz : ((s, q) : ℝ × M) ∈ Icc (0 : ℝ) 1 ×ˢ K₁ := ⟨⟨hs.1.le, hs.2⟩, hq⟩
    obtain ⟨a0, a1, a2⟩ := near_split hs.1 hs.2 hA₁ (h₁ (s, q) hz hs 0 (by norm_num))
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

private theorem shifted_bound (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ q, 0 ≤ e q)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (hb : ∀ k, Smooth(b k))
    {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    {W K₁ K₂ : Set M} (hW : IsOpen W) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁W : K₁ ⊆ W) (hcover : K₁ ∪ K₂ = univ) {c : ℝ} (hc : 0 < c)
    (hec : ∀ q ∈ K₂, c ≤ e q) (c₀ : ℝ)
    (hres : ∀ q ∈ W, ∀ s : ℝ, 0 < s → colResidual g d e b N s q =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        heatGen g (b N) q) :
    ∃ A ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (colResidual g d e b N s q)
        (colResidual g d e b N s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q
        (((fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          c₀ • σ x - heatGen g σ x)^[2]) (colResidual g d e b N s) q)
        (((fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          c₀ • σ x - heatGen g σ x)^[2]) (colResidual g d e b N s) q) ≤ A := by
  obtain ⟨A, hA, h⟩ := core_bound g he he0 b hb hd hN hW hK₁ hK₂ hK₁W hcover hc hec hres
  have hfac : (1 : ℝ) ≤ 4 * c₀ ^ 4 + 8 * c₀ ^ 2 + 4 := by
    nlinarith [sq_nonneg c₀, sq_nonneg (c₀ ^ 2)]
  refine ⟨A * (4 * c₀ ^ 4 + 8 * c₀ ^ 2 + 4), mul_nonneg hA (by positivity), ?_⟩
  intro s hs q
  obtain ⟨h0, h1, h2⟩ := h s hs q
  have hs4 : s ^ 4 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have hr : SmoothOn(colResidual g d e b N s, univ) :=
    colResidual_smoothOn g he hb d N hs.1
  have hLr : SmoothOn(heatGen g (colResidual g d e b N s), univ) :=
    heatGen_iterate_smoothOn g isOpen_univ hr 1
  set r := colResidual g d e b N s with hrdef
  refine ⟨h0.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA hfac)
    (by positivity)), ?_⟩
  have hL : heatGen g (fun x => c₀ • r x - heatGen g r x) q =
      c₀ • heatGen g r q - heatGen g (heatGen g r) q :=
    heatGen_iterate_eq_smul_sub_of_eqOn g isOpen_univ hr hLr c₀ (fun _ _ => rfl) 1
      (mem_univ q)
  have hexp : ((fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      c₀ • σ x - heatGen g σ x)^[2]) r q =
      c₀ • (c₀ • r q - heatGen g r q) - (c₀ • heatGen g r q - heatGen g (heatGen g r) q) := by
    rw [← hL]
    rfl
  rw [hexp]
  have hT := inner_sub_self_le g q (c₀ • (c₀ • r q - heatGen g r q))
    (c₀ • heatGen g r q - heatGen g (heatGen g r) q)
  have hx := inner_sub_self_le g q (c₀ • r q) (heatGen g r q)
  have hy := inner_sub_self_le g q (c₀ • heatGen g r q) (heatGen g (heatGen g r) q)
  rw [inner_smul_self] at hT hx hy
  exact shift_arith (h0.trans (mul_le_of_le_one_right hA hs4))
    (h1.trans (mul_le_of_le_one_right hA hs4)) h2 hx hy hT

/-- **Pointwise bounds for the heat residual and its first two generator powers.**
Let `e ≥ 0` be a global smooth phase, `b k` global smooth two-form sections,
`d ≤ 4` and `6 ≤ N`. Let `R s = P' s - L (P s)` be the heat residual of the Gaussian
column `P s = bundleGaussianPolynomial d e b N s` with its explicit time derivative
`P' s`. If `R s` is the single Gaussian source `-((4πs)^(-d/2) exp(-e/(2s)) s^N) • L (b N)`
on an open set `W ⊇ K₁`, and `e ≥ c > 0` on `K₂`, where the compact sets `K₁`, `K₂`
cover the manifold, then `|R s|² ≤ A s⁴`, `|L (R s)|² ≤ A s⁴` and `|L (L (R s))|² ≤ A`
uniformly for `0 < s ≤ 1`. -/
theorem exists_bound_iterate_gaussianColumn_heatResidual
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ q, 0 ≤ e q)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hb : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, b k x⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))))
    {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    {W K₁ K₂ : Set M} (hW : IsOpen W) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁W : K₁ ⊆ W) (hcover : K₁ ∪ K₂ = univ) {c : ℝ} (hc : 0 < c)
    (hec : ∀ q ∈ K₂, c ≤ e q) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
        metricTwoFormCurvaturePotential g x (σ x)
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
  exact core_bound g he he0 b hb hd hN hW hK₁ hK₂ hK₁W hcover hc hec hres

/-- **Pointwise bounds for the heat residual of a Gaussian column of sections.**
In the situation of `exists_bound_iterate_gaussianColumn_heatResidual`, for every real
shift `c₀` the residual `R s` satisfies `|R s|² ≤ A s⁴` and
`|(c₀ - L)² (R s)|² ≤ A` uniformly for `0 < s ≤ 1`. -/
theorem exists_bound_gaussianColumn_heatResidual_of_sections
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ q, 0 ≤ e q)
    (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
    (hb : ∀ k, ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, b k x⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))))
    {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    {W K₁ K₂ : Set M} (hW : IsOpen W) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁W : K₁ ⊆ W) (hcover : K₁ ∪ K₂ = univ) {c : ℝ} (hc : 0 < c)
    (hec : ∀ q ∈ K₂, c ≤ e q) (c₀ : ℝ) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
        metricTwoFormCurvaturePotential g x (σ x)
    let R := fun (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
        ((e q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) -
        L (bundleGaussianPolynomial d e b N s) q
    let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      c₀ • σ x - L σ x
    (∀ q ∈ W, ∀ s : ℝ, 0 < s → R s q =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        L (b N) q) →
    ∃ A ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (R s q) (R s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q ((Λ₀^[2]) (R s) q) ((Λ₀^[2]) (R s) q) ≤ A := by
  intro L R Λ₀ hres
  exact shifted_bound g he he0 b hb hd hN hW hK₁ hK₂ hK₁W hcover hc hec c₀ hres

/-- **Pointwise bounds for the heat residual of a Gaussian column of two-forms.**
Let `e ≥ 0` be a global smooth phase, `β k` global smooth two-forms, `d ≤ 4` and
`6 ≤ N`. Let `R s = P' s - L (P s)` be the heat residual of the Gaussian column
`P s = bundleGaussianPolynomial d e β N s` with its explicit time derivative `P' s`.
If `R s` is the single Gaussian source `-((4πs)^(-d/2) exp(-e/(2s)) s^N) • L (β N)` on
an open set `W ⊇ K₁`, and `e ≥ c > 0` on `K₂`, where the compact sets `K₁`, `K₂` cover
the manifold, then for every real shift `c₀` one has `|R s|² ≤ A s⁴` and
`|(c₀ - L)² (R s)|² ≤ A` uniformly for `0 < s ≤ 1`. -/
theorem exists_bound_gaussianColumn_heatResidual
    (g : SmoothRiemannianMetric I M) {e : M → ℝ}
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ q, 0 ≤ e q)
    (β : ℕ → DifferentialForm I M 2)
    {d : ℝ} (hd : d ≤ 4) {N : ℕ} (hN : 6 ≤ N)
    {W K₁ K₂ : Set M} (hW : IsOpen W) (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hK₁W : K₁ ⊆ W) (hcover : K₁ ∪ K₂ = univ) {c : ℝ} (hc : 0 < c)
    (hec : ∀ q ∈ K₂, c ≤ e q) (c₀ : ℝ) :
    let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
        metricTwoFormCurvaturePotential g x (σ x)
    let b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := fun k x => β k x
    let R := fun (s : ℝ) (q : M) =>
      ((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) •
        ((e q / (2 * s ^ 2) - d / (2 * s)) •
            (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
          ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) -
        L (bundleGaussianPolynomial d e b N s) q
    let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
      c₀ • σ x - L σ x
    (∀ q ∈ W, ∀ s : ℝ, 0 < s → R s q =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-e q / (2 * s))) * s ^ N) •
        L (b N) q) →
    ∃ A ≥ 0, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
      metricExteriorInnerAt g q (R s q) (R s q) ≤ A * s ^ 4 ∧
      metricExteriorInnerAt g q ((Λ₀^[2]) (R s) q) ((Λ₀^[2]) (R s) q) ≤ A := by
  intro L b R Λ₀ hres
  exact shifted_bound g he he0 b (fun k => (β k).contMDiff) hd hN hW hK₁ hK₂ hK₁W hcover
    hc hec c₀ hres

end IndexTheory
