/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1CountableCore
import RicciFlow.Analysis.Sobolev.ScalarFiniteEnergyBalance

/-!
# Compact Galerkin trial tuples on actual native finite spans

Finite-prefix supports and canonical inclusions are preserved without independence
of the supplied generators. A produced dense core gives eventual admissibility.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function
open scoped Manifold ContDiff Topology InnerProductSpace RealInnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- The native scalar integration uses Borel sets. -/
private local instance : MeasurableSpace M := borel M
/-- The scalar measurable structure is the Borel structure. -/
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] in
private lemma compactScalar_hasCompactSupport
    (f : compactlySupportedSmoothFunctions I M) : HasCompactSupport (f.val : M → ℝ) :=
  f.property

private def compactScalarLift (g : SmoothRiemannianMetric I M)
    (f : compactlySupportedSmoothFunctions I M) : TensorH1Compl g 0 0 :=
  smoothToTensorH1Compl g 0 0
    ⟨SmoothCcTensor.ofScalar g f.val f.val.contMDiff (compactScalar_hasCompactSupport f)⟩

private lemma scalarH1ToL2_compactScalarLift (g : SmoothRiemannianMetric I M)
    (f : compactlySupportedSmoothFunctions I M) :
    scalarH1ToL2 g (compactScalarLift g f) =
      (compactlySupportedSmoothFunctions_memLp g f.property).toLp f.val := by
  rw [compactScalarLift, scalarH1ToL2_smoothToTensorH1Compl]
  apply MemLp.toLp_congr
  exact Filter.Eventually.of_forall fun x =>
    congrFun (SmoothCcTensor.scalar0_ofScalar g f.val f.val.contMDiff
      (compactScalar_hasCompactSupport f)) x

private def compactScalarToH1 (g : SmoothRiemannianMetric I M) :
    compactlySupportedSmoothFunctions I M →ₗ[ℝ] TensorH1Compl g 0 0 where
  toFun := compactScalarLift g
  map_add' f h := by
    apply scalarH1ToL2_injective g
    rw [map_add, scalarH1ToL2_compactScalarLift, scalarH1ToL2_compactScalarLift,
      scalarH1ToL2_compactScalarLift]
    simpa only [Submodule.coe_add, ContMDiffMap.coe_add] using
      MemLp.toLp_add (compactlySupportedSmoothFunctions_memLp g f.property)
        (compactlySupportedSmoothFunctions_memLp g h.property)
  map_smul' c f := by
    apply scalarH1ToL2_injective g
    rw [map_smul, scalarH1ToL2_compactScalarLift, scalarH1ToL2_compactScalarLift]
    simpa only [Submodule.coe_smul, ContMDiffMap.coe_smul, RingHom.id_apply] using
      MemLp.toLp_const_smul c (compactlySupportedSmoothFunctions_memLp g f.property)


private lemma scalar_compactScalarToH1 (g : SmoothRiemannianMetric I M)
    (f : compactlySupportedSmoothFunctions I M) :
    scalarH1ToL2 g (compactScalarToH1 g f) =
      (compactlySupportedSmoothFunctions_memLp g f.property).toLp f.val :=
  scalarH1ToL2_compactScalarLift g f

private lemma compactScalar_raw_injective (g : SmoothRiemannianMetric I M)
    (f h : compactlySupportedSmoothFunctions I M)
    (he : compactScalarToH1 g f = compactScalarToH1 g h) :
    (f.val : M → ℝ) = (h.val : M → ℝ) := by
  let := riemannianVolumeMeasure_isOpenPosMeasure g
  have hclass := congrArg (scalarH1ToL2 g) he
  rw [scalar_compactScalarToH1, scalar_compactScalarToH1] at hclass
  have hf := (compactlySupportedSmoothFunctions_memLp (p := 2) g f.property).coeFn_toLp
  rw [hclass] at hf
  exact Measure.eq_of_ae_eq
    (hf.symm.trans (compactlySupportedSmoothFunctions_memLp (p := 2) g h.property).coeFn_toLp)
    f.val.contMDiff.continuous h.val.contMDiff.continuous

private lemma compactScalar_trial (g : SmoothRiemannianMetric I M)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hc : ∀ i, HasCompactSupport (φ i)) (w : W)
    (hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarCompactTrialFunction φ w))
    (hwc : HasCompactSupport (scalarCompactTrialFunction φ w)) :
    compactScalarToH1 g ⟨⟨scalarCompactTrialFunction φ w, hw⟩, hwc⟩ =
      scalarCompactTrialMap g φ hφ hc w := by
  apply scalarH1ToL2_injective g
  rw [scalar_compactScalarToH1]
  apply Lp.ext
  exact (compactlySupportedSmoothFunctions_memLp (p := 2)
    (f := ⟨scalarCompactTrialFunction φ w, hw⟩) g hwc).coeFn_toLp.trans
    (scalarCompactTrialMap_scalar g φ hφ hc w).symm

/-- Literal compact smooth orthonormal trial tuples realize every native finite
prefix span, preserving its support and canonical inclusion, even for redundant data. -/
theorem exists_scalarCompactPrefixTrials (g : SmoothRiemannianMetric I M)
    (v : ℕ → M → ℝ) (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i)) (n : ℕ) :
  let V := scalarH1CountableSpan g v hv hc n
  let K : Set M := ⋃ i : Fin n, tsupport (v i)
  ∃ (φ : Fin (Module.finrank ℝ V) → M → ℝ)
    (hφ : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i))
    (hφc : ∀ i, HasCompactSupport (φ i)),
    let J := scalarCompactTrialMap g φ hφ hφc
    J = V.subtypeL ∧ Function.Injective J ∧
    LinearMap.range J.toLinearMap = V ∧
    (∀ i, tsupport (φ i) ⊆ K) ∧
    (∀ w : V, tsupport (scalarCompactTrialFunction φ w) ⊆ K) ∧
    (∀ w : V, ∀ hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarCompactTrialFunction φ w),
      ∀ hwc : HasCompactSupport (scalarCompactTrialFunction φ w),
      smoothToTensorH1Compl g 0 0
        ⟨SmoothCcTensor.ofScalar g (scalarCompactTrialFunction φ w) hw hwc⟩ =
          (w : TensorH1Compl g 0 0)) := by
  classical
  intro V K
  let f : Fin n → compactlySupportedSmoothFunctions I M :=
    fun i => ⟨⟨v i, hv i⟩, hc i⟩
  let a := fun i : Fin n => compactScalarToH1 g (f i)
  let e := stdOrthonormalBasis ℝ V
  have hmem (i : Fin (Module.finrank ℝ V)) :
      (e i : TensorH1Compl g 0 0) ∈ Submodule.span ℝ (range a) := (e i).property
  choose c hc' using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hmem i)
  let fφ : Fin (Module.finrank ℝ V) → compactlySupportedSmoothFunctions I M :=
    fun i => ∑ j, c i j • f j
  let φ : Fin (Module.finrank ℝ V) → M → ℝ := fun i => (fφ i).val
  have hφ (i) : ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ i) := (fφ i).val.contMDiff
  have hφc (i) : HasCompactSupport (φ i) := (fφ i).property
  have hcore (i) : compactScalarToH1 g (fφ i) = (e i : TensorH1Compl g 0 0) := by
    simpa only [fφ, map_sum, map_smul] using hc' i
  have hJ : scalarCompactTrialMap g φ hφ hφc = V.subtypeL := by
    ext w
    simp only [scalarCompactTrialMap, sum_apply, ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply, Submodule.subtypeL_apply]
    change (∑ i, ⟪e i, w⟫_ℝ • compactScalarToH1 g (fφ i)) = (w : TensorH1Compl g 0 0)
    simp_rw [hcore]
    simpa using congrArg (fun z : V => (z : TensorH1Compl g 0 0)) (e.sum_repr' w)
  have hK : IsCompact K := isCompact_iUnion (fun i : Fin n => hc i)
  let ev : compactlySupportedSmoothFunctions I M →ₗ[ℝ] (M → ℝ) :=
    ContMDiffMap.coeFnLinearMap.comp (compactlySupportedSmoothFunctions I M).subtype
  have hsφ (i) : tsupport (φ i) ⊆ K := by
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    by_contra hn
    have hz (j : Fin n) : v j x = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hj => hn (mem_iUnion.mpr ⟨j, hj⟩))
    apply hx
    change ev (∑ j, c i j • f j) x = 0
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ j, c i j * v j x) = 0
    simp only [hz, mul_zero, Finset.sum_const_zero]
  refine ⟨φ, hφ, hφc, hJ, ?_, ?_, hsφ, ?_, ?_⟩
  · rw [hJ]
    exact Subtype.val_injective
  · rw [hJ]
    exact Submodule.range_subtype V
  · intro w
    apply closure_minimal ?_ hK.isClosed
    intro x hx
    by_contra hn
    have hz (i) : φ i x = 0 := image_eq_zero_of_notMem_tsupport (fun hi => hn (hsφ i hi))
    exact hx (by simp only [scalarCompactTrialFunction, hz, mul_zero, Finset.sum_const_zero])
  · intro w hw hwc
    exact (compactScalar_trial g φ hφ hφc w hw hwc).trans (congrArg (fun J => J w) hJ)


omit [SigmaCompactSpace M] in
private lemma trial_compact {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (φ : Fin (Module.finrank ℝ W) → M → ℝ)
    (hc : ∀ i, HasCompactSupport (φ i)) (w : W) :
    HasCompactSupport (scalarCompactTrialFunction φ w) := by
  obtain ⟨K, hK, hsub⟩ := scalarCompactTrialFunction_support φ hc
  exact hK.of_isClosed_subset isClosed_closure (hsub w)

/-- A produced dense compact scalar core has actual increasing Galerkin trial maps,
with canonical inclusions, prefix support, and eventual generator and finite-span admissibility. -/
theorem exists_dense_scalarGalerkinTrials (g : SmoothRiemannianMetric I M) :
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i))
    (hc : ∀ i, HasCompactSupport (v i)),
    let a := fun i => smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (v i) (hv i) (hc i)⟩ : SmoothCcTensorH1 g 0 0)
    let V := fun n => scalarH1CountableSpan g v hv hc n
    DenseRange a ∧ DenseRange (fun i => scalarH1ToL2 g (a i)) ∧
    ∃ (φ : ∀ n, Fin (Module.finrank ℝ (V n)) → M → ℝ)
      (hφ : ∀ n i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (φ n i))
      (hφc : ∀ n i, HasCompactSupport (φ n i)),
      let J := fun n => scalarCompactTrialMap g (φ n) (hφ n) (hφc n)
      (∀ n, J n = (V n).subtypeL) ∧
      (∀ n, Function.Injective (J n)) ∧
      (∀ n, LinearMap.range (J n).toLinearMap = V n) ∧
      Monotone (fun n => LinearMap.range (J n).toLinearMap) ∧
      Dense (⋃ n, Set.range (J n)) ∧
      Dense (scalarH1ToL2 g '' (⋃ n, Set.range (J n))) ∧
      (∀ n i, tsupport (φ n i) ⊆ ⋃ j : Fin n, tsupport (v j)) ∧
      (∀ n (w : V n), tsupport (scalarCompactTrialFunction (φ n) w) ⊆
        ⋃ j : Fin n, tsupport (v j)) ∧
      (∀ i n, i < n → ∃ w : V n, J n w = a i) ∧
      (∀ i, ∀ᶠ n in atTop, ∃ w : V n, J n w = a i) ∧
      (∀ N (w : V N), ∀ n, N ≤ n → ∃ z : V n,
        J n z = (w : TensorH1Compl g 0 0)) ∧
      (∀ N (w : V N), ∀ᶠ n in atTop, ∃ z : V n,
        J n z = (w : TensorH1Compl g 0 0)) ∧
      (∀ m n (hmn : m ≤ n) (w : V m),
        scalarCompactTrialFunction (φ n)
          (Submodule.inclusion (scalarH1CountableSpan_mono g v hv hc hmn) w) =
        scalarCompactTrialFunction (φ m) w) := by
  classical
  obtain ⟨_, v, hv, hc, hd, hdL, _, hmono, hdu, hdLu, _⟩ := exists_dense_scalarH1CountableCore g
  refine ⟨v, hv, hc, ?_⟩
  intro a V
  choose φ hφ hφc hprop using fun n => exists_scalarCompactPrefixTrials g v hv hc n
  refine ⟨hd, hdL, φ, hφ, hφc, ?_⟩
  intro J
  have hJ (n) : J n = (V n).subtypeL := (hprop n).1
  have hJi (n) : Injective (J n) := (hprop n).2.1
  have hr (n) : LinearMap.range (J n).toLinearMap = V n := (hprop n).2.2.1
  have hs (n) : range (J n) = (V n : Set (TensorH1Compl g 0 0)) := by
    rw [hJ]
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact w.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hgen (i n) (hin : i < n) : ∃ w : V n, J n w = a i := by
    have ha : a i ∈ V n := Submodule.subset_span ⟨⟨i, hin⟩, rfl⟩
    refine ⟨⟨a i, ha⟩, ?_⟩
    rw [hJ]
    rfl
  have hfinite (N : ℕ) (w : V N) (n : ℕ) (hN : N ≤ n) :
      ∃ z : V n, J n z = (w : TensorH1Compl g 0 0) := by
    refine ⟨Submodule.inclusion (hmono hN) w, ?_⟩
    rw [hJ]
    rfl
  refine ⟨hJ, hJi, hr, ?_, ?_, ?_, fun n => (hprop n).2.2.2.1,
    fun n => (hprop n).2.2.2.2.1, hgen, ?_, hfinite, ?_, ?_⟩
  · simp only [hr]
    exact hmono
  · simp only [hs]
    exact hdu
  · simp only [hs]
    exact hdLu
  · intro i
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    exact hgen i n (Nat.lt_of_succ_le hn)
  · intro N w
    filter_upwards [eventually_ge_atTop N] with n hn
    exact hfinite N w n hn
  · intro m n hmn w
    let z := Submodule.inclusion (scalarH1CountableSpan_mono g v hv hc hmn) w
    have hw : ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarCompactTrialFunction (φ m) w) :=
      ContMDiff.sum fun i _ => contMDiff_const.mul (hφ m i)
    have hz : ContMDiff I 𝓘(ℝ, ℝ) ∞ (scalarCompactTrialFunction (φ n) z) :=
      ContMDiff.sum fun i _ => contMDiff_const.mul (hφ n i)
    apply compactScalar_raw_injective g
      ⟨⟨scalarCompactTrialFunction (φ n) z, hz⟩, trial_compact (φ n) (hφc n) z⟩
      ⟨⟨scalarCompactTrialFunction (φ m) w, hw⟩, trial_compact (φ m) (hφc m) w⟩
    rw [compactScalar_trial, compactScalar_trial]
    change J n z = J m w
    rw [hJ, hJ]
    rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
