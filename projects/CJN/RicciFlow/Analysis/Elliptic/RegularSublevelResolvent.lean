/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Sobolev.RegularSublevelDirichletRestriction
import RicciFlow.Analysis.InnerProductSpace.VariationalCauchy
import RicciFlow.Topology.Manifold.RegularSublevelExhaustion
import RicciFlow.Analysis.Elliptic.DirichletResolventPositivity
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Dirichlet resolvent limits along regular exhaustions

The actual Dirichlet resolvent is transported to ambient L² by zero extension
and its adjoint. Exact compatibility of the completed H¹ extensions gives an
energy increment estimate for nested domains. It implies strong L² convergence
and, by compact cofinality, independence from the chosen regular exhaustion.
The resulting canonical operator is a positive contraction.

This constructs an L² resolvent limit. Heat evolution and a pointwise kernel
require further analytic construction.
-/

noncomputable section
open Manifold Set Function TopologicalSpace Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
open DifferentialGeometry.Topology.Morse
variable {m : ℕ} {H : Type} [TopologicalSpace H] {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] (I : ModelWithCorners ℝ (MorseModel (m + 1)) H)
  [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
variable (f : M → ℝ) (a : ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
  (hreg : ∀ x : M, f x = a → ¬ IsCriticalPointAt I f x)
local notation "J" => modelWithCornersEuclideanHalfSpace (m + 1)


open _root_.MeasureTheory
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Laplacian.WithBoundary
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace (SublevelSpace f a) := borel (SublevelSpace f a)
private local instance : BorelSpace (SublevelSpace f a) := ⟨rfl⟩

/-- The actual domain resolvent, with ambient forcing restricted by the zero-extension adjoint. -/
def sublevelAmbientResolvent [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (τ : ℝ) (hτ : 0 < τ) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) := by
  letI := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  letI := manifoldSublevelEuclidean_isManifold I f a hf hreg
  letI : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := (sublevelL2ZeroExtend I f a hf hreg g).toContinuousLinearMap
  exact E.comp ((weightedResolventDirichletL2 (sublevelMetric I g f a hf hreg) τ hτ).comp E.adjoint)

/-- The domain resolvent transported to ambient L² is a contraction. -/
theorem sublevelAmbientResolvent_norm_le [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (τ : ℝ) (hτ : 0 < τ) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ‖sublevelAmbientResolvent I f a hf hreg g hD τ hτ F‖ ≤ ‖F‖ := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let R := weightedResolventDirichletL2 (sublevelMetric I g f a hf hreg) τ hτ
  change ‖E (R (E.toContinuousLinearMap.adjoint F))‖ ≤ ‖F‖
  rw [E.norm_map]
  have hE : ‖E.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simp only [LinearIsometry.coe_toContinuousLinearMap, E.norm_map, one_mul, le_refl]
  have hEA : ‖E.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hE
  exact (norm_weightedResolventDirichletL2_apply_le _ τ hτ _).trans
    ((E.toContinuousLinearMap.adjoint.le_opNorm F).trans
      ((mul_le_mul_of_nonneg_right hEA (norm_nonneg F)).trans_eq (one_mul ‖F‖)))

/-- Nested regular domains satisfy the variational energy increment estimate in ambient L². -/
theorem sublevelAmbientResolvent_comparison [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (k : M → ℝ) (b : ℝ) (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k)
    (hregk : ∀ x : M, k x = b → ¬ IsCriticalPointAt I k x)
    (hK : IsCompact (sublevel k b)) (hsub : sublevel f a ⊆ {x | k x < b})
    (τ : ℝ) (hτ : 0 < τ) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    let v₁ := sublevelAmbientResolvent I f a hf hreg g hD τ hτ F
    let v₂ := sublevelAmbientResolvent I k b hk hregk g hK τ hτ F
    ‖v₂ - v₁‖ ^ 2 ≤ inner ℝ (v₂ - v₁) F := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let := manifoldSublevelEuclideanChartedSpace I k b hk hregk
  let := manifoldSublevelEuclidean_isManifold I k b hk hregk
  let : CompactSpace (SublevelSpace k b) := isCompact_iff_compactSpace.mp hK
  let g₁ := sublevelMetric I g f a hf hreg
  let g₂ := sublevelMetric I g k b hk hregk
  let E₁ := sublevelL2ZeroExtend I f a hf hreg g
  let E₂ := sublevelL2ZeroExtend I k b hk hregk g
  let A₁ := H1ComplDirichletToLp g₁
  let A₂ := H1ComplDirichletToLp g₂
  let T := sublevelDirichletH1Extension I f a hf hreg g hD k b hk hregk hK hsub
  let u₁ := weightedResolventDirichlet g₁ τ hτ (E₁.toContinuousLinearMap.adjoint F)
  let u₂ := weightedResolventDirichlet g₂ τ hτ (E₂.toContinuousLinearMap.adjoint F)
  have hcompat := sublevelDirichletH1Extension_L2_compat I f a hf hreg g hD
    k b hk hregk hK hsub
  change ∀ w, E₂ (A₂ (T w)) = E₁ (A₁ w) at hcompat
  have hB (u v : H1ComplDirichlet g₁) :
      dirichletResolventBilin g₂ τ (T u) (T v) = dirichletResolventBilin g₁ τ u v := by
    rw [dirichletResolventBilin_apply, dirichletResolventBilin_apply, T.inner_map_map]
    rw [sublevelDirichletH1Extension_L2_inner I f a hf hreg g hD k b hk hregk hK hsub u v]
  have h₁ : dirichletResolventBilin g₁ τ u₁ u₁ = inner ℝ (E₁ (A₁ u₁)) F := by
    exact (weightedResolventDirichlet_bilin_eq g₁ τ hτ _ u₁).trans
      (E₁.toContinuousLinearMap.adjoint_inner_right (A₁ u₁) F)
  have h₂ : dirichletResolventBilin g₂ τ u₂ u₂ = inner ℝ (E₂ (A₂ u₂)) F := by
    exact (weightedResolventDirichlet_bilin_eq g₂ τ hτ _ u₂).trans
      (E₂.toContinuousLinearMap.adjoint_inner_right (A₂ u₂) F)
  have hcross : dirichletResolventBilin g₂ τ u₂ (T u₁) = inner ℝ (E₁ (A₁ u₁)) F := by
    rw [weightedResolventDirichlet_bilin_eq]
    rw [E₂.toContinuousLinearMap.adjoint_inner_right]
    change inner ℝ (E₂ (A₂ (T u₁))) F = inner ℝ (E₁ (A₁ u₁)) F
    rw [hcompat]
  have hsym : dirichletResolventBilin g₂ τ (T u₁) u₂ =
      dirichletResolventBilin g₂ τ u₂ (T u₁) := by
    simp only [dirichletResolventBilin_apply]
    rw [real_inner_comm (T u₁) u₂, real_inner_comm (A₂ (T u₁)) (A₂ u₂)]
  have herr : E₂ (A₂ (u₂ - T u₁)) = E₂ (A₂ u₂) - E₁ (A₁ u₁) := by
    rw [map_sub, map_sub, hcompat]
  have hn := norm_H1ComplDirichletToLp_sq_le_dirichletResolventBilin g₂ hτ.le (u₂ - T u₁)
  rw [← E₂.norm_map, herr] at hn
  simp only [map_sub, sub_apply] at hn
  rw [hsym, hcross, hB, h₁, h₂] at hn
  change ‖E₂ (A₂ u₂) - E₁ (A₁ u₁)‖ ^ 2 ≤ inner ℝ (E₂ (A₂ u₂) - E₁ (A₁ u₁)) F
  rw [inner_sub_left]
  linarith


private theorem sublevelAmbientResolvent_tendsto [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (fs : ℕ → M → ℝ) (as : ℕ → ℝ)
    (hfs : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fs n))
    (hregs : ∀ n (x : M), fs n x = as n → ¬ IsCriticalPointAt I (fs n) x)
    (hDs : ∀ n, IsCompact (sublevel (fs n) (as n)))
    (hnest : ∀ n, sublevel (fs n) (as n) ⊆ {x | fs (n + 1) x < as (n + 1)})
    (τ : ℝ) (hτ : 0 < τ) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ∃ U : Lp ℝ 2 (riemannianVolumeMeasure I M g),
      Tendsto (fun n => sublevelAmbientResolvent I (fs n) (as n)
        (hfs n) (hregs n) g (hDs n) τ hτ F) atTop (𝓝 U) := by
  let u := fun n => sublevelAmbientResolvent I (fs n) (as n)
    (hfs n) (hregs n) g (hDs n) τ hτ F
  have hsub (n j : ℕ) (h : n < j) : sublevel (fs n) (as n) ⊆ {x | fs j x < as j} := by
    have h' : n + 1 ≤ j := h
    clear h
    induction j, h' using Nat.le_induction with
    | base => exact hnest n
    | succ j hj ih => exact fun x hx => hnest j (show fs j x ≤ as j from (ih hx).le)
  have hc : CauchySeq u := by
    apply InnerProductSpace.cauchySeq_of_energy_increments u F ‖F‖
    · intro n
      exact sublevelAmbientResolvent_norm_le I (fs n) (as n) (hfs n) (hregs n)
        g (hDs n) τ hτ F
    · intro n j hnj
      rcases eq_or_lt_of_le hnj with rfl | hnj
      · simp
      · exact sublevelAmbientResolvent_comparison I (fs n) (as n) (hfs n) (hregs n)
          g (hDs n) (fs j) (as j) (hfs j) (hregs j) (hDs j) (hsub n j hnj) τ hτ F
  exact cauchySeq_tendsto_of_complete hc


private theorem exists_sublevelAmbientResolventLimit [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (fs : ℕ → M → ℝ) (as : ℕ → ℝ)
    (hfs : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fs n))
    (hregs : ∀ n (x : M), fs n x = as n → ¬ IsCriticalPointAt I (fs n) x)
    (hDs : ∀ n, IsCompact (sublevel (fs n) (as n)))
    (hnest : ∀ n, sublevel (fs n) (as n) ⊆ {x | fs (n + 1) x < as (n + 1)})
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ R : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g), ‖R‖ ≤ 1 ∧
      ∀ F, Tendsto (fun n => sublevelAmbientResolvent I (fs n) (as n)
        (hfs n) (hregs n) g (hDs n) τ hτ F) atTop (𝓝 (R F)) := by
  let Rs := fun n => sublevelAmbientResolvent I (fs n) (as n)
    (hfs n) (hregs n) g (hDs n) τ hτ
  have hRbound (n : ℕ) : ‖Rs n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro F
    simpa only [one_mul] using sublevelAmbientResolvent_norm_le I (fs n) (as n)
      (hfs n) (hregs n) g (hDs n) τ hτ F
  choose R hR using sublevelAmbientResolvent_tendsto I g fs as hfs hregs hDs hnest τ hτ
  have hbounded : Bornology.IsBounded (Set.range Rs) := by
    apply isBounded_iff_forall_norm_le.mpr
    exact ⟨1, fun A hA => by obtain ⟨n, rfl⟩ := hA; exact hRbound n⟩
  let T := ContinuousLinearMap.ofTendstoOfBoundedRange R Rs (tendsto_pi_nhds.mpr hR) hbounded
  refine ⟨T, ?_, hR⟩
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  change ‖R F‖ ≤ 1 * ‖F‖
  simpa only [one_mul] using le_of_tendsto (hR F).norm
    (Filter.Eventually.of_forall fun n => sublevelAmbientResolvent_norm_le I
      (fs n) (as n) (hfs n) (hregs n) g (hDs n) τ hτ F)


private theorem sublevelAmbientResolvent_limit_comparison [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (fs : ℕ → M → ℝ) (as : ℕ → ℝ)
    (hfs : ∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fs n))
    (hregs : ∀ n (x : M), fs n x = as n → ¬ IsCriticalPointAt I (fs n) x)
    (hDs : ∀ n, IsCompact (sublevel (fs n) (as n)))
    (hnest : ∀ n, sublevel (fs n) (as n) ⊆ {x | fs (n + 1) x < as (n + 1)})
    (hcover : ∀ x : M, ∃ n, fs n x < as n)
    (τ : ℝ) (hτ : 0 < τ) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ∀ᶠ n in atTop,
      let v₁ := sublevelAmbientResolvent I f a hf hreg g hD τ hτ F
      let v₂ := sublevelAmbientResolvent I (fs n) (as n)
        (hfs n) (hregs n) g (hDs n) τ hτ F
      ‖v₂ - v₁‖ ^ 2 ≤ inner ℝ (v₂ - v₁) F := by
  have hmono : Monotone (fun n => {x : M | fs n x < as n}) := by
    apply monotone_nat_of_le_succ
    intro n x hx
    exact hnest n (show fs n x ≤ as n from hx.le)
  obtain ⟨N, hN⟩ := hD.elim_directed_cover (fun n => {x : M | fs n x < as n})
    (fun n => isOpen_lt (hfs n).continuous continuous_const)
    (fun x _ => by obtain ⟨n, hn⟩ := hcover x; exact mem_iUnion.mpr ⟨n, hn⟩)
    hmono.directed_le
  apply eventually_atTop.mpr
  refine ⟨N, fun n hn => ?_⟩
  exact sublevelAmbientResolvent_comparison I f a hf hreg g hD (fs n) (as n)
    (hfs n) (hregs n) (hDs n) (hN.trans (hmono hn)) τ hτ F


private theorem regularExhaustionResolvent_limit_unique [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (D K : RegularSublevelExhaustion (M := M) I)
    (τ : ℝ) (hτ : 0 < τ) (F U V : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hU : Tendsto (fun n => sublevelAmbientResolvent I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) τ hτ F) atTop (𝓝 U))
    (hV : Tendsto (fun n => sublevelAmbientResolvent I (K.function n) (K.level n)
      (K.smooth n) (K.regular n) g (K.compact n) τ hτ F) atTop (𝓝 V)) : U = V := by
  apply InnerProductSpace.eq_of_cofinal_energy_comparison hU hV
  · intro n
    exact sublevelAmbientResolvent_limit_comparison I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) K.function K.level K.smooth K.regular K.compact
      K.nested K.exhaustive τ hτ F
  · intro n
    exact sublevelAmbientResolvent_limit_comparison I (K.function n) (K.level n)
      (K.smooth n) (K.regular n) g (K.compact n) D.function D.level D.smooth D.regular D.compact
      D.nested D.exhaustive τ hτ F

/-- Every regular exhaustion gives the same bounded strong L² resolvent limit. -/
theorem exists_unique_regularExhaustionResolvent [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (τ : ℝ) (hτ : 0 < τ) :
    ∃! R : Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g), ‖R‖ ≤ 1 ∧
      ∀ (D : RegularSublevelExhaustion (M := M) I) F,
        Tendsto (fun n => sublevelAmbientResolvent I (D.function n) (D.level n)
          (D.smooth n) (D.regular n) g (D.compact n) τ hτ F) atTop (𝓝 (R F)) := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  obtain ⟨R, hRn, hR⟩ := exists_sublevelAmbientResolventLimit I g D.function D.level
    D.smooth D.regular D.compact D.nested τ hτ
  have hconv (K : RegularSublevelExhaustion (M := M) I) F :
      Tendsto (fun n => sublevelAmbientResolvent I (K.function n) (K.level n)
        (K.smooth n) (K.regular n) g (K.compact n) τ hτ F) atTop (𝓝 (R F)) := by
    obtain ⟨U, hU⟩ := sublevelAmbientResolvent_tendsto I g K.function K.level
      K.smooth K.regular K.compact K.nested τ hτ F
    rw [regularExhaustionResolvent_limit_unique I g K D τ hτ F U (R F) hU (hR F)] at hU
    exact hU
  refine ⟨R, ⟨hRn, hconv⟩, ?_⟩
  intro S hS
  apply ContinuousLinearMap.ext
  intro F
  exact tendsto_nhds_unique (hS.2 D F) (hR F)


/-- The unique strong L² limit of the actual Dirichlet resolvents over regular exhaustions. -/
def regularExhaustionResolvent [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (τ : ℝ) (hτ : 0 < τ) :
    Lp ℝ 2 (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (exists_unique_regularExhaustionResolvent I g τ hτ).choose

/-- The exhaustion resolvent has operator norm at most one. -/
theorem regularExhaustionResolvent_norm_le [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (τ : ℝ) (hτ : 0 < τ) :
    ‖regularExhaustionResolvent I g τ hτ‖ ≤ 1 :=
  (exists_unique_regularExhaustionResolvent I g τ hτ).choose_spec.1.1

/-- Every regular exhaustion converges strongly to the canonical resolvent limit. -/
theorem tendsto_regularExhaustionResolvent [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (D : RegularSublevelExhaustion (M := M) I)
    (τ : ℝ) (hτ : 0 < τ) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    Tendsto (fun n => sublevelAmbientResolvent I (D.function n) (D.level n)
      (D.smooth n) (D.regular n) g (D.compact n) τ hτ F) atTop
      (𝓝 (regularExhaustionResolvent I g τ hτ F)) :=
  (exists_unique_regularExhaustionResolvent I g τ hτ).choose_spec.1.2 D F

/-- Each domain resolvent, transported to ambient L², preserves nonnegativity. -/
theorem sublevelAmbientResolvent_nonneg [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (hD : IsCompact (sublevel f a))
    (τ : ℝ) (hτ : 0 < τ) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ F x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ sublevelAmbientResolvent I f a hf hreg g hD τ hτ F x := by
  let := manifoldSublevelEuclideanChartedSpace I f a hf hreg
  let := manifoldSublevelEuclidean_isManifold I f a hf hreg
  let : CompactSpace (SublevelSpace f a) := isCompact_iff_compactSpace.mp hD
  let E := sublevelL2ZeroExtend I f a hf hreg g
  let gD := sublevelMetric I g f a hf hreg
  change ∀ᵐ x ∂riemannianVolumeMeasure I M g,
    0 ≤ E (weightedResolventDirichletL2 gD τ hτ (E.toContinuousLinearMap.adjoint F)) x
  exact sublevelL2ZeroExtend_nonneg I f a hf hreg g _
    (weightedResolventDirichletL2_nonneg gD τ hτ _
      (sublevelL2ZeroExtend_adjoint_nonneg I f a hf hreg g F hF))

/-- The canonical exhaustion resolvent preserves almost-everywhere nonnegativity. -/
theorem regularExhaustionResolvent_nonneg [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M) (τ : ℝ) (hτ : 0 < τ)
    (F : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hF : ∀ᵐ x ∂riemannianVolumeMeasure I M g, 0 ≤ F x) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      0 ≤ regularExhaustionResolvent I g τ hτ F x := by
  obtain ⟨D⟩ := nonempty_regularSublevelExhaustion (M := M) I
  apply (Lp.coeFn_nonneg _).mpr
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    (tendsto_regularExhaustionResolvent I g D τ hτ F)
  intro n
  exact (Lp.coeFn_nonneg _).mp
    (sublevelAmbientResolvent_nonneg I (D.function n) (D.level n) (D.smooth n)
      (D.regular n) g (D.compact n) τ hτ F hF)

end DifferentialGeometry.Analysis.Laplacian.WithBoundary.Dirichlet
