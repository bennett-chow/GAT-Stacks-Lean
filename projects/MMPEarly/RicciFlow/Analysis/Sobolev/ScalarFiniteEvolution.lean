/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMetricFamilyForms
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite scalar physical variational evolution

An injective finite trial in the native scalar H¹ space has a positive physical
mass operator. Its inverse and the physical energy determine a continuous finite
evolution operator and a local solution of the actual variational equation.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function Metric
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace NNReal
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

private lemma continuous_bilin_finite {P W : Type*} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : P → W →L[ℝ] W →L[ℝ] ℝ)
    (h : ∀ u v, Continuous (fun t => B t u v)) : Continuous B :=
  continuous_clm_apply.mpr fun u => continuous_clm_apply.mpr (h u)

private lemma uniform_positive_bilin {P W : Type*} [TopologicalSpace P] [CompactSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (B : P → W →L[ℝ] W →L[ℝ] ℝ) (hB : Continuous B)
    (hp : ∀ t u, u ≠ 0 → 0 < B t u u) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t u, κ * ‖u‖ ^ 2 ≤ B t u u := by
  have hc : IsCompact ((univ : Set P) ×ˢ sphere (0 : W) 1) :=
    isCompact_univ.prod (isCompact_sphere _ _)
  have hf : Continuous (fun p : P × W => B p.1 p.2 p.2) := by fun_prop
  obtain ⟨κ, hκ, hk⟩ := hc.exists_forall_le' hf.continuousOn (a := 0) (by
    intro p hp'
    apply hp
    have hn : ‖p.2‖ = 1 := by simpa using hp'.2
    intro hz
    simp [hz] at hn)
  refine ⟨κ, hκ, fun t u => ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hs : ‖u‖⁻¹ • u ∈ sphere (0 : W) 1 := by simp [norm_smul, hn]
  have h := hk (t, ‖u‖⁻¹ • u) ⟨mem_univ _, hs⟩
  have he : ‖u‖ ^ 2 * B t (‖u‖⁻¹ • u) (‖u‖⁻¹ • u) = B t u u := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg ‖u‖)]

private lemma continuous_equiv_inverse {P W : Type*} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (Q : P → W ≃L[ℝ] W) (hQ : Continuous (fun t => (Q t).toContinuousLinearMap)) :
    Continuous (fun t => (Q t).symm.toContinuousLinearMap) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have h := (NormedRing.inverse_continuousAt (Q t).toUnit).comp
    (f := fun s : P => (Q s).toContinuousLinearMap) hQ.continuousAt
  have he (s : P) : Ring.inverse (Q s).toContinuousLinearMap =
      (Q s).symm.toContinuousLinearMap := Ring.inverse_unit (Q s).toUnit
  simpa only [Function.comp_def, he] using h

private lemma linear_local_solution {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] (B : ℝ → W →L[ℝ] W) (hB : Continuous B)
    {N : ℝ} (hN : 0 ≤ N) (hbound : ∀ t, ‖B t‖ ≤ N)
    (t₀ : ℝ) (u₀ : W) {d : ℝ} (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ d ∧ ∃ U : ℝ → W,
      U t₀ = u₀ ∧ ContinuousOn U (Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
        HasDerivWithinAt U (-(B t) (U t)) (Icc (t₀ - δ) (t₀ + δ)) t) ∧
      (∀ V : ℝ → W, V t₀ = u₀ → ContinuousOn V (Icc (t₀ - δ) (t₀ + δ)) →
        (∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
          HasDerivWithinAt V (-(B t) (V t)) (Icc (t₀ - δ) (t₀ + δ)) t) →
        EqOn V U (Icc (t₀ - δ) (t₀ + δ))) := by
  let L : ℝ≥0 := ⟨N * (‖u₀‖ + 1), by positivity⟩
  let δ := min d ((L : ℝ) + 1)⁻¹
  have hδ : 0 < δ := lt_min hd (inv_pos.mpr (by positivity))
  have hδL : (L : ℝ) * δ ≤ 1 := by
    have h := min_le_right d ((L : ℝ) + 1)⁻¹
    have hh : (L : ℝ) + 1 > 0 := by positivity
    have hinv := (le_div_iff₀ hh).mp (show δ ≤ 1 / ((L : ℝ) + 1) by simpa only [one_div] using h)
    nlinarith
  have hlip (t : ℝ) : LipschitzWith ⟨N, hN⟩ (fun x => -(B t) x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm]
    change ‖(-B t) x - (-B t) y‖ ≤ _
    rw [← map_sub]
    calc
      ‖(-B t) (x - y)‖ ≤ ‖-B t‖ * ‖x - y‖ := (-B t).le_opNorm _
      _ ≤ N * dist x y := by
        rw [norm_neg, dist_eq_norm]
        exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _)
  have hpic : IsPicardLindelof (fun t x => -(B t) x)
      (⟨t₀, by constructor <;> linarith⟩ : Icc (t₀ - δ) (t₀ + δ)) u₀ 1 0 L ⟨N, hN⟩ := by
    constructor
    · intro t ht
      exact (hlip t).lipschitzOnWith
    · intro x hx
      exact (hB.neg.clm_apply continuous_const).continuousOn
    · intro t ht x hx
      have hx' : ‖x‖ ≤ ‖u₀‖ + 1 := by
        have hh : ‖x - u₀‖ ≤ 1 := by
          simpa only [mem_closedBall, dist_eq_norm, NNReal.coe_one] using hx
        have hm := norm_add_le (x - u₀) u₀
        rw [sub_add_cancel] at hm
        linarith
      calc
        ‖(-B t) x‖ ≤ ‖-B t‖ * ‖x‖ := (-B t).le_opNorm x
        _ ≤ N * (‖u₀‖ + 1) := by
          rw [norm_neg]
          exact mul_le_mul (hbound t) hx' (norm_nonneg _) hN
    · simpa using hδL
  obtain ⟨U, hU, hdU⟩ := hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hcU : ContinuousOn U (Icc (t₀ - δ) (t₀ + δ)) :=
    fun t ht => (hdU t ht).continuousWithinAt
  refine ⟨δ, hδ, min_le_left _ _, U, hU, hcU, hdU, ?_⟩
  intro V hV hcV hdV
  apply ODE_solution_unique_of_mem_Icc (s := fun _ => univ)
    (fun t ht => (hlip t).lipschitzOnWith)
    (show t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) by constructor <;> linarith) hcV
    (fun t ht => (hdV t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun _ _ => mem_univ _) hcU
    (fun t ht => (hdU t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    (fun _ _ => mem_univ _) (hV.trans hU.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
/-- Physical scalar integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Riesz operator of the actual physical mass on a finite native trial. -/
def scalarFiniteMassMap (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (t : K) : W →L[ℝ] W :=
  InnerProductSpace.continuousLinearMapOfBilin
    ((scalarMetricFamilyMass g₀ g hb t).bilinearComp J J)

/-- The finite mass operator represents the original transported physical mass. -/
theorem scalarFiniteMassMap_pair (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (t : K) (u v : W) :
    ⟪scalarFiniteMassMap g₀ g hb J t u, v⟫_ℝ =
      scalarMetricFamilyMass g₀ g hb t (J u) (J v) := by
  simp [scalarFiniteMassMap]

omit [FiniteDimensional ℝ W] in
private lemma mass_positive (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J)
    (t : K) {u : W} (hu : u ≠ 0) :
    0 < scalarMetricFamilyMass g₀ g hb t (J u) (J u) := by
  change 0 < ⟪scalarH1ToL2 (g t.val)
    (scalarH1MetricEquiv g₀ (g t.val) (hb t.val t.property) (J u)), _⟫_ℝ
  apply real_inner_self_pos.mpr
  intro h
  have h' := (scalarH1ToL2_injective (g t.val)) (h.trans (map_zero _).symm)
  have h'' := (scalarH1MetricEquiv g₀ (g t.val) (hb t.val t.property)).injective
    (h'.trans (map_zero _).symm)
  exact hu (hJ (h''.trans (map_zero _).symm))

private lemma mass_injective (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J) (t : K) :
    Injective (scalarFiniteMassMap g₀ g hb J t) := by
  apply (injective_iff_map_eq_zero (scalarFiniteMassMap g₀ g hb J t)).mpr
  intro u hu
  by_contra hn
  have hp := mass_positive g₀ g hb J hJ t hn
  rw [← scalarFiniteMassMap_pair g₀ g hb J t u u, hu, inner_zero_left] at hp
  exact (lt_irrefl 0 hp)

/-- The actual finite mass is invertible because the trial and scalar projection are injective. -/
def scalarFiniteMassEquiv (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J) (t : K) : W ≃L[ℝ] W :=
  (LinearEquiv.ofBijective (scalarFiniteMassMap g₀ g hb J t).toLinearMap
    ⟨mass_injective g₀ g hb J hJ t,
      LinearMap.injective_iff_surjective.mp
        (mass_injective g₀ g hb J hJ t)⟩).toContinuousLinearEquiv

/-- The physical energy Riesz operator followed by the actual finite mass inverse. -/
def scalarFiniteEvolution (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J) (t : K) : W →L[ℝ] W :=
  (scalarFiniteMassEquiv g₀ g hb J hJ t).symm.toContinuousLinearMap.comp
    (InnerProductSpace.continuousLinearMapOfBilin
      ((scalarMetricFamilyEnergy g₀ g hb t).bilinearComp J J))

/-- The evolution operator solves the actual finite physical mass equation. -/
theorem scalarFiniteEvolution_pair (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J) (t : K) (u v : W) :
    scalarMetricFamilyMass g₀ g hb t (J (scalarFiniteEvolution g₀ g hb J hJ t u)) (J v) =
      scalarMetricFamilyEnergy g₀ g hb t (J u) (J v) := by
  rw [← scalarFiniteMassMap_pair]
  change ⟪scalarFiniteMassEquiv g₀ g hb J hJ t
    ((scalarFiniteMassEquiv g₀ g hb J hJ t).symm _), v⟫_ℝ = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact InnerProductSpace.continuousLinearMapOfBilin_apply _ _ _

/-- The original physical equation uniquely determines the finite evolution operator. -/
theorem scalarFiniteEvolution_unique (g₀ : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) {K : Set ℝ} {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J)
    (A : K → W →L[ℝ] W)
    (hA : ∀ t u v, scalarMetricFamilyMass g₀ g hb t (J (A t u)) (J v) =
      scalarMetricFamilyEnergy g₀ g hb t (J u) (J v)) :
    A = scalarFiniteEvolution g₀ g hb J hJ := by
  funext t
  ext u
  apply mass_injective g₀ g hb J hJ t
  apply ext_inner_right ℝ
  intro v
  simpa only [scalarFiniteMassMap_pair] using
    (hA t u v).trans (scalarFiniteEvolution_pair g₀ g hb J hJ t u v).symm

/-- Finite trial restriction turns joint physical evaluation continuity into operator continuity. -/
theorem scalarFiniteEvolution_continuous (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {K : Set ℝ} (hKD : K ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J) :
    Continuous (fun t => (scalarFiniteMassEquiv g₀ g hb J hJ t).toContinuousLinearMap) ∧
    Continuous (fun t => (scalarFiniteMassEquiv g₀ g hb J hJ t).symm.toContinuousLinearMap) ∧
    Continuous (scalarFiniteEvolution g₀ g hb J hJ) := by
  obtain ⟨hm, he⟩ := scalarMetricFamilyForms_continuous g₀ hg hKD hb
  have hmass : Continuous (fun t => (scalarMetricFamilyMass g₀ g hb t).bilinearComp J J) := by
    apply continuous_bilin_finite
    intro u v
    exact hm.comp (f := fun t : K => (t, (J u, J v)))
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have henergy : Continuous (fun t => (scalarMetricFamilyEnergy g₀ g hb t).bilinearComp J J) := by
    apply continuous_bilin_finite
    intro u v
    exact he.comp (f := fun t : K => (t, (J u, J v)))
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hQ : Continuous (fun t => (scalarFiniteMassEquiv g₀ g hb J hJ t).toContinuousLinearMap) := by
    change Continuous (fun t =>
      ((InnerProductSpace.toDual ℝ W).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((scalarMetricFamilyMass g₀ g hb t).bilinearComp J J))
    exact continuous_const.clm_comp hmass
  have hInv := continuous_equiv_inverse (scalarFiniteMassEquiv g₀ g hb J hJ) hQ
  refine ⟨hQ, hInv, ?_⟩
  exact hInv.clm_comp (continuous_const.clm_comp henergy)

/-- Compact time and an injective finite trial produce coercivity and a uniform evolution bound. -/
theorem scalarFiniteEvolution_bounds (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {K : Set ℝ} (hK : IsCompact K)
    (hKD : K ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ K, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J) :
    ∃ κ N : ℝ, 0 < κ ∧ 0 ≤ N ∧
      (∀ t u, κ * ‖u‖ ^ 2 ≤ scalarMetricFamilyMass g₀ g hb t (J u) (J u)) ∧
      (∀ t, ‖scalarFiniteEvolution g₀ g hb J hJ t‖ ≤ N) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hm := (scalarMetricFamilyForms_continuous g₀ hg hKD hb).1
  have hmass : Continuous (fun t => (scalarMetricFamilyMass g₀ g hb t).bilinearComp J J) := by
    apply continuous_bilin_finite
    intro u v
    exact hm.comp (f := fun t : K => (t, (J u, J v)))
      (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  obtain ⟨κ, hk, hκ⟩ := uniform_positive_bilin _ hmass
    (fun t u hu => mass_positive g₀ g hb J hJ t hu)
  have hA := (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2
  obtain ⟨N, hN, hn⟩ := (isCompact_range hA).isBounded.exists_pos_norm_le
  exact ⟨κ, N, hk, hN.le, hκ, fun t => hn _ (mem_range_self t)⟩

/-- Local existence and uniqueness for the actual physical finite scalar variational equation. -/
theorem scalarFiniteEvolution_exists_unique (g₀ : SmoothRiemannianMetric I M)
    {g : ℝ → SmoothRiemannianMetric I M} {D : RealTimeInterval}
    (hg : MetricFamilySmoothOn D g) {lo hi : ℝ} (hlt : lo < hi)
    (hKD : Icc lo hi ⊆ D.regular) {C : ℝ}
    (hb : ∀ t ∈ Icc lo hi, MetricUniformEquivalentOn (univ : Set M) g₀ (g t) C)
    (J : W →L[ℝ] TensorH1Compl g₀ 0 0) (hJ : Injective J)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo lo hi) (u₀ : W) :
    let K := Icc lo hi
    let A := scalarFiniteEvolution g₀ g hb J hJ
    let m := fun (t : K) (u v : W) => scalarMetricFamilyMass g₀ g hb t (J u) (J v)
    let e := fun (t : K) (u v : W) => scalarMetricFamilyEnergy g₀ g hb t (J u) (J v)
    ∃ (δ : ℝ) (_hδ : 0 < δ) (hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ K) (U : ℝ → W),
      U t₀ = u₀ ∧ ContinuousOn U (Icc (t₀ - δ) (t₀ + δ)) ∧
      (∀ (t : ℝ) (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)),
        HasDerivWithinAt U (-(A ⟨t, hsub ht⟩) (U t))
          (Icc (t₀ - δ) (t₀ + δ)) t) ∧
      (∀ (t : ℝ) (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) (v : W),
        m ⟨t, hsub ht⟩ (-(A ⟨t, hsub ht⟩) (U t)) v + e ⟨t, hsub ht⟩ (U t) v = 0) ∧
      (∀ V : ℝ → W, V t₀ = u₀ → ContinuousOn V (Icc (t₀ - δ) (t₀ + δ)) →
        (∀ (t : ℝ) (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)),
          ∃ v' : W, HasDerivWithinAt V v' (Icc (t₀ - δ) (t₀ + δ)) t ∧
            ∀ w : W, m ⟨t, hsub ht⟩ v' w + e ⟨t, hsub ht⟩ (V t) w = 0) →
        EqOn V U (Icc (t₀ - δ) (t₀ + δ))) ∧
      (∀ O : Set M, (∀ w : W, J w ∈ scalarRelativeFormDomain g₀ O) →
        ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), J (U t) ∈ scalarRelativeFormDomain g₀ O) := by
  dsimp only
  let A := scalarFiniteEvolution g₀ g hb J hJ
  have hcA := (scalarFiniteEvolution_continuous g₀ hg hKD hb J hJ).2.2
  obtain ⟨κ, N, hk, hN, _, hn⟩ := scalarFiniteEvolution_bounds g₀ hg isCompact_Icc hKD hb J hJ
  let B := fun t : ℝ => A (projIcc lo hi hlt.le t)
  have hcB : Continuous B := hcA.comp continuous_projIcc
  have hnB : ∀ t, ‖B t‖ ≤ N := fun t => hn _
  have hd : 0 < min (t₀ - lo) (hi - t₀) := lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2)
  obtain ⟨δ, hδ, hδd, U, hU, hcU, hdU, huU⟩ := linear_local_solution B hcB hN hnB t₀ u₀ hd
  have hsub : Icc (t₀ - δ) (t₀ + δ) ⊆ Icc lo hi := by
    intro t ht
    have h1 := hδd.trans (min_le_left _ _)
    have h2 := hδd.trans (min_le_right _ _)
    constructor <;> linarith [ht.1, ht.2]
  have hB (t : ℝ) (ht : t ∈ Icc (t₀ - δ) (t₀ + δ)) : B t = A ⟨t, hsub ht⟩ := by
    dsimp [B]
    rw [projIcc_of_mem _ (hsub ht)]
  refine ⟨δ, hδ, hsub, U, hU, hcU, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simpa only [hB t ht] using hdU t ht
  · intro t ht v
    simp only [map_neg, neg_apply, scalarFiniteEvolution_pair, neg_add_cancel]
  · intro V hV hcV hdV
    apply huU V hV hcV
    intro t ht
    obtain ⟨v', hv', hp⟩ := hdV t ht
    have hv : v' = -(A ⟨t, hsub ht⟩) (V t) := by
      apply mass_injective g₀ g hb J hJ ⟨t, hsub ht⟩
      apply ext_inner_right ℝ
      intro w
      simp only [scalarFiniteMassMap_pair]
      calc
        scalarMetricFamilyMass g₀ g hb ⟨t, hsub ht⟩ (J v') (J w) =
            -scalarMetricFamilyEnergy g₀ g hb ⟨t, hsub ht⟩ (J (V t)) (J w) :=
          eq_neg_of_add_eq_zero_left (hp w)
        _ = scalarMetricFamilyMass g₀ g hb ⟨t, hsub ht⟩ (J (-(A ⟨t, hsub ht⟩) (V t)))
            (J w) := by simp only [map_neg, neg_apply, A, scalarFiniteEvolution_pair]
    simpa only [hv, hB t ht] using hv'
  · intro O hO t ht
    exact hO (U t)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
