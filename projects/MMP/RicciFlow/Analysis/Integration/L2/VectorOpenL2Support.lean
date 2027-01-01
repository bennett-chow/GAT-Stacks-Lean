/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.VectorOpenExtension
import RicciFlow.Analysis.Sobolev.VectorPhysicalNormMultiplier
import RicciFlow.Analysis.Sobolev.VectorRelativeForm
import Mathlib.Geometry.Manifold.PartitionOfUnity
import RicciFlow.Analysis.Integration.L2.ScalarOpenExtension
import DifferentialGeometry.Geometry.VectorField.OpenExtension

/-! # Actual native vector L2 zero-extension range and physical support -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.TensorMetric
open DifferentialGeometry.Geometry.VectorField
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2.VectorPhysicalNorm

private lemma compact_cutoff {K : Set M} (hK : IsCompact K)
    (U : TopologicalSpace.Opens M) (hKU : K ⊆ U) :
    ∃ f : C^∞⟮I, M; ℝ⟯, HasCompactSupport f ∧ tsupport f ⊆ (U : Set M) ∧
      (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧ ∀ x ∈ K, f x = 1 := by
  obtain ⟨a, r, _ha, _hac, _has, _han, _hKa, _hr, hD, hKD, hDU, _⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_compact_regular_superlevel_between
      (I := I) hK U.isOpen hKU
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed I
    isOpen_interior.isClosed_compl hK.isClosed
    (Set.disjoint_left.mpr fun x hx hy => hx (hKD hy)) (n := (⊤ : ℕ∞))
  have hs : tsupport f ⊆ {x | r ≤ a x} := by
    apply closure_minimal _ hD.isClosed
    intro x hx
    by_contra hn
    exact hx (hf0 (fun hi => hn (interior_subset hi)))
  exact ⟨f, hD.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hDU, hf, hf1⟩

private lemma open_cutoffs (U : TopologicalSpace.Opens M) :
    ∃ f : ℕ → C^∞⟮I, M; ℝ⟯,
      (∀ n, HasCompactSupport (f n) ∧ tsupport (f n) ⊆ (U : Set M)) ∧
      (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ U, ∀ᶠ n in atTop, f n x = 1 := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let : LocallyCompactSpace U := Manifold.locallyCompact_of_finiteDimensional I
  let K := CompactExhaustion.choice U
  have hc (n : ℕ) := compact_cutoff (I := I)
    ((K.isCompact n).image continuous_subtype_val) U
    (by rintro _ ⟨x, _, rfl⟩; exact x.property)
  choose f hf hs hb he using hc
  refine ⟨f, fun n => ⟨hf n, hs n⟩, hb, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := K.exists_mem (⟨x, hx⟩ : U)
  filter_upwards [eventually_ge_atTop n] with m hm
  exact he m x ⟨⟨x, hx⟩, K.subset hm hn, rfl⟩

private def restrictCompact (U : TopologicalSpace.Opens M)
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hY : tsupport Y.val ⊆ (U : Set M)) :
    compactlySupportedSmoothTangentSections (I := I) (M := U) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  refine ⟨restrictOpenTangentSection U Y.val, ?_⟩
  have hc : IsCompact ((Subtype.val : U → M) ⁻¹' tsupport Y.val) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage'
      (compactlySupportedSmoothTangentSections_support Y)
      (by simpa only [Subtype.range_coe] using hY)
  apply HasCompactSupport.intro hc
  intro x hx
  change tangentSpaceModelContinuousLinearEquiv (I := I) x
    (restrictOpenTangentSection U Y.val x) = 0
  rw [restrictOpenTangentSection_apply,
    image_eq_zero_of_notMem_tsupport hx]
  rfl

omit [I.Boundaryless] in
private lemma extend_restrict (U : TopologicalSpace.Opens M)
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hY : tsupport Y.val ⊆ (U : Set M)) (x : M) :
    extendOpenTangentField U (restrictCompact U Y hY).val x = Y.val x := by
  classical
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  by_cases hx : x ∈ U
  · rw [show x = (↑(⟨x, hx⟩ : U) : M) from rfl,
      extendOpenTangentField_apply, mfderiv_subtype_val_apply]
    change restrictOpenTangentSection U Y.val ⟨x, hx⟩ = _
    exact restrictOpenTangentSection_apply U Y.val ⟨x, hx⟩
  · simp only [extendOpenTangentField, dite_eq_right hx]
    exact (image_eq_zero_of_notMem_tsupport (fun h => hx (hY h))).symm


omit [I.Boundaryless] in
private lemma core_in_range (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hL : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
        L (compactTangentTensorEquiv (g.restrictOpen U) X) =
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g))
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hY : tsupport Y.val ⊆ (U : Set M)) :
    (compactTangentTensorEquiv g Y : TensorL2 1 0 g) ∈ Set.range L := by
  let X := restrictCompact U Y hY
  obtain ⟨Z, hZ, he⟩ := hL X
  have hz : Z = Y := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    exact (hZ x).trans (extend_restrict U Y hY x)
  exact ⟨compactTangentTensorEquiv (g.restrictOpen U) X, by simpa only [hz] using he⟩

omit [I.Boundaryless] in
private lemma multiplier_in_range (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hL : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
        L (compactTangentTensorEquiv (g.restrictOpen U) X) =
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g))
    (φ : C^∞⟮I, M; ℝ⟯) (hs : tsupport φ ⊆ (U : Set M))
    (hb : ∀ x, |φ x| ≤ 1) (u : TensorL2 1 0 g) :
    vectorL2Mul g φ φ.contMDiff 1 zero_le_one hb u ∈ Set.range L := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  refine (denseRange_compactTangentTensorL2 g).induction_on u
    (L.isometry.isClosedEmbedding.isClosed_range.preimage
      (vectorL2Mul g φ φ.contMDiff 1 zero_le_one hb).continuous) ?_
  intro X
  rw [vectorL2Mul_core]
  apply core_in_range g U L hL
  exact (tsupport_smul_subset_left (φ : M → ℝ) (fun x => X.val x)).trans hs

omit [I.Boundaryless] in
private lemma norm_of_native_norm (g : SmoothRiemannianMetric I M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x)))) : ∀ u, ‖N u‖ = ‖u‖ := by
  obtain ⟨N₀, h₀, _⟩ := exists_unique_physical_vector_norm g
  have he : N = N₀ := by
    apply SmoothCcTensor.denseRange_toL2.equalizer hN.continuous h₀.1.continuous
    funext S
    exact Lp.ext ((hc S).trans (h₀.2.1 S).symm)
  rw [he]
  exact fun u => (h₀.2.2.1 u).1

omit [I.Boundaryless] in
private lemma multiplier_sub_one (g : SmoothRiemannianMetric I M)
    (φ : C^∞⟮I, M; ℝ⟯) (hb : ∀ x, |φ x| ≤ 1)
    (hb' : ∀ x, |φ x - 1| ≤ 1) (u : TensorL2 1 0 g) :
    vectorL2Mul g (fun x => φ x - 1) (φ.contMDiff.sub contMDiff_const)
      1 zero_le_one hb' u = vectorL2Mul g φ φ.contMDiff 1 zero_le_one hb u - u := by
  refine (denseRange_compactTangentTensorL2 g).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  rw [vectorL2Mul_core, vectorL2Mul_core]
  have he : compactTangentMul (fun x => φ x - 1)
      (φ.contMDiff.sub contMDiff_const) X = compactTangentMul φ φ.contMDiff X - X := by
    ext x
    change (φ x - 1) • X.val x = φ x • X.val x - X.val x
    rw [sub_smul, one_smul]
  rw [he, map_sub]
  exact map_sub (UniformSpace.Completion.toComplL :
    SmoothCcTensor g 1 0 →L[ℝ] TensorL2 1 0 g) _ _

private lemma scalar_norm_sq {A : Type*} [MeasurableSpace A] {μ : Measure A} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma scalar_cutoff_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (v : Lp ℝ 2 μ) (U : Set X)
    (hu : ∀ᵐ x ∂μ, x ∉ U → v x = 0)
    (f : ℕ → X → ℝ) (hm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hb : ∀ n x, f n x ∈ Icc (0 : ℝ) 1)
    (hf : ∀ x ∈ U, ∀ᶠ n in atTop, f n x = 1) :
    Tendsto (fun n => ∫ x, ((f n x - 1) * v x) ^ 2 ∂μ) atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (bound := fun x => (v x) ^ 2) (f := fun _ : X => (0 : ℝ))
    (F := fun n x => ((f n x - 1) * v x) ^ 2) ?_ ?_ ?_ ?_
  · simpa only [integral_zero] using h
  · intro n
    exact (((hm n).sub (aestronglyMeasurable_const (b := (1 : ℝ)))).mul
      (Lp.aestronglyMeasurable v)).pow 2
  · exact (Lp.memLp v).integrable_sq
  · intro n
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_pow]
    have hsq : (f n x - 1) ^ 2 ≤ 1 := by nlinarith [(hb n x).1, (hb n x).2]
    exact (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (one_mul _)
  · filter_upwards [hu] with x hx
    by_cases hxu : x ∈ U
    · apply tendsto_const_nhds.congr'
      filter_upwards [hf x hxu] with n hn
      simp only [hn, sub_self, zero_mul, zero_pow (by decide : 2 ≠ 0)]
    · simpa only [hx hxu, mul_zero, zero_pow (by decide : 2 ≠ 0)] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

omit [I.Boundaryless] in
private lemma supported_cutoff_limit (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M)
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (u : TensorL2 1 0 g)
    (hu : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ U → N u x = 0)
    (f : ℕ → C^∞⟮I, M; ℝ⟯) (hb : ∀ n x, f n x ∈ Icc (0 : ℝ) 1)
    (hf : ∀ x ∈ U, ∀ᶠ n in atTop, f n x = 1) :
    Tendsto (fun n => vectorL2Mul g (f n) (f n).contMDiff 1 zero_le_one
      (fun x => by rw [abs_of_nonneg (hb n x).1]; exact (hb n x).2) u) atTop (𝓝 u) := by
  let H (n : ℕ) := vectorL2Mul g (f n) (f n).contMDiff 1 zero_le_one
    (fun x => by rw [abs_of_nonneg (hb n x).1]; exact (hb n x).2)
  have hb' (n : ℕ) (x : M) : |f n x - 1| ≤ 1 := by
    apply abs_le.mpr
    constructor <;> linarith [(hb n x).1, (hb n x).2]
  have he (n : ℕ) : ‖H n u - u‖ ^ 2 =
      ∫ x, ((f n x - 1) * N u x) ^ 2 ∂riemannianVolumeMeasure I M g := by
    rw [← norm_of_native_norm g N hN hc (H n u - u), scalar_norm_sq]
    have hp := physical_vector_norm_mul g N hN hc (fun x => f n x - 1)
      ((f n).contMDiff.sub contMDiff_const) 1 zero_le_one (hb' n) u
    rw [multiplier_sub_one g (f n)
      (fun x => by rw [abs_of_nonneg (hb n x).1]; exact (hb n x).2) (hb' n) u] at hp
    apply integral_congr_ae
    filter_upwards [hp] with x hx
    rw [hx, mul_pow, mul_pow, sq_abs]
  have ht := scalar_cutoff_integral (riemannianVolumeMeasure I M g) (N u) (U : Set M)
    hu (fun n => f n) (fun n => (f n).contMDiff.continuous.aestronglyMeasurable) hb hf
  have hs : Tendsto (fun n => ‖H n u - u‖ ^ 2) atTop (𝓝 0) := by simpa only [he] using ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht' := Real.continuous_sqrt.continuousAt.tendsto.comp hs
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using ht'

private lemma extension_norm (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g)
    (hL : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
      ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
        (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
        L (compactTangentTensorEquiv (g.restrictOpen U) X) =
          (compactTangentTensorEquiv g Y : TensorL2 1 0 g))
    (N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hN : LipschitzWith 1 N)
    (hc : ∀ S : SmoothCcTensor g 1 0,
      N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
          (reconstructVectorField g S x))))
    (v : TensorL2 1 0 (g.restrictOpen U)) :
    ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ U → N (L v) x = 0 := by
  obtain ⟨J, hJ, _⟩ := exists_unique_native_vector_open_extension g U
  have he : L = J := by
    apply LinearIsometry.ext
    have he' : (L : TensorL2 1 0 (g.restrictOpen U) → TensorL2 1 0 g) = J := by
      apply (denseRange_compactTangentTensorL2 (g.restrictOpen U)).equalizer
        L.continuous J.continuous
      funext X
      obtain ⟨Y, hY, hLY⟩ := hL X
      obtain ⟨Z, hZ, hJZ⟩ := hJ.1 X
      have hyz : Y = Z := by
        apply Subtype.ext
        apply ContMDiffSection.ext
        intro x
        exact (hY x).trans (hZ x).symm
      exact hLY.trans ((congrArg (fun Y =>
        (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) hyz).trans hJZ.symm)
    exact fun v => congrFun he' v
  obtain ⟨NU, hNU, _⟩ := exists_unique_physical_vector_norm (g.restrictOpen U)
  rw [he, hJ.2 N NU hN hc hNU.1 hNU.2.1 v]
  exact scalarOpenL2Isometry_zero_off g U (NU v)

theorem vector_open_L2_range_iff_physical_support (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ (L : TensorL2 1 0 (g.restrictOpen U) →ₗᵢ[ℝ] TensorL2 1 0 g),
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := U),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := M),
          (∀ x : M, Y.val x = extendOpenTangentField U X.val x) ∧
          L (compactTangentTensorEquiv (g.restrictOpen U) X) =
            (compactTangentTensorEquiv g Y : TensorL2 1 0 g)) →
      ∀ N : TensorL2 1 0 g → Lp ℝ 2 (riemannianVolumeMeasure I M g),
        LipschitzWith 1 N →
        (∀ S : SmoothCcTensor g 1 0,
          N (S : TensorL2 1 0 g) =ᵐ[riemannianVolumeMeasure I M g]
            (fun x => Real.sqrt (g.inner x (reconstructVectorField g S x)
              (reconstructVectorField g S x)))) →
        ∀ u : TensorL2 1 0 g,
          (∃ v : TensorL2 1 0 (g.restrictOpen U), L v = u) ↔
            ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ U → N u x = 0 := by
  intro _σ L hL N hN hc u
  constructor
  · rintro ⟨v, rfl⟩
    exact extension_norm g U L hL N hN hc v
  · intro hu
    obtain ⟨f, hs, hb, hf⟩ := open_cutoffs (I := I) U
    change u ∈ Set.range L
    apply L.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
      (supported_cutoff_limit g U N hN hc u hu f hb hf)
    exact Eventually.of_forall fun n => multiplier_in_range g U L hL (f n) (hs n).2
      (fun x => by rw [abs_of_nonneg (hb n x).1]; exact (hb n x).2) u

end DifferentialGeometry.Integral.L2
