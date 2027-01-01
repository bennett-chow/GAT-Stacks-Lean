/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.NestedVectorTransport
import RicciFlow.Analysis.Sobolev.VectorOpenH1Extension
import RicciFlow.Analysis.Sobolev.VectorH1CovariantGraph

/-! # Native vector H1 transport between direct and nested open carriers -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

section CompletionLift
variable {A Y P Q : Type*}
variable [SeminormedAddCommGroup A] [NormedSpace ℝ A]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]

private lemma completion_lift
    (j : UniformSpace.Completion A →L[ℝ] P) (k : Y →L[ℝ] Q)
    (hk : Function.Injective k) (J : P →ₗᵢ[ℝ] Q)
    (hc : ∀ a : A, ∃ b : Y, k b = J (j a) ∧ ‖b‖ = ‖a‖) :
    ∃ L : UniformSpace.Completion A →ₗᵢ[ℝ] Y, ∀ u, k (L u) = J (j u) := by
  let f : A → Y := fun a => (hc a).choose
  have hf (a : A) : k (f a) = J (j a) := (hc a).choose_spec.1
  let T : A →ₗ[ℝ] Y :=
    { toFun := f
      map_add' := by
        intro a b
        apply hk
        rw [map_add, hf, hf, hf]
        simp only [UniformSpace.Completion.coe_add, map_add]
      map_smul' := by
        intro c a
        apply hk
        rw [map_smul, hf, hf]
        simp only [UniformSpace.Completion.coe_smul, map_smul, RingHom.id_apply] }
  let L₀ : A →ₗᵢ[ℝ] Y :=
    { toLinearMap := T
      norm_map' := fun a => (hc a).choose_spec.2 }
  refine ⟨L₀.fromCompletion, ?_⟩
  intro u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (k.continuous.comp L₀.fromCompletion.continuous)
      (J.continuous.comp j.continuous)) ?_
  intro a
  rw [LinearIsometry.fromCompletion_apply_coe]
  exact hf a
end CompletionLift

private lemma nested_h1_ambient_of_l2
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let gV := g.restrictOpen V
    let gW := (g.restrictOpen U).restrictOpen W
    let J := (exists_unique_native_nested_vector_transport g hVU).choose
    let EV := (exists_unique_native_vector_open_H1_extension g V).choose
    let EU := (exists_unique_native_vector_open_H1_extension g U).choose
    let EW := (exists_unique_native_vector_open_H1_extension (g.restrictOpen U) W).choose
    ∀ (a : TensorH1Compl gV 1 0) (b : TensorH1Compl gW 1 0),
      TensorH1ComplToTensorL2 gV 1 0 a = J (TensorH1ComplToTensorL2 gW 1 0 b) →
      EV a = EU (EW b) ∧ ‖a‖ = ‖b‖ := by
  intro _σU _σV W _σW gV gW J EV EU EW a b hab
  obtain ⟨LV, hLV, _⟩ := exists_unique_native_vector_open_extension g V
  obtain ⟨LU, hLU, _⟩ := exists_unique_native_vector_open_extension g U
  obtain ⟨LW, hLW, _⟩ := exists_unique_native_vector_open_extension (g.restrictOpen U) W
  have hEV := ((exists_unique_native_vector_open_H1_extension g V).choose_spec.1.2 LV hLV.1).1
  have hEU := ((exists_unique_native_vector_open_H1_extension g U).choose_spec.1.2 LU hLU.1).1
  have hEW := ((exists_unique_native_vector_open_H1_extension
    (g.restrictOpen U) W).choose_spec.1.2 LW hLW.1).1
  have hJ := (exists_unique_native_nested_vector_transport g hVU).choose_spec.1.2.2.1
    LV LU LW hLV.1 hLU.1 hLW.1
  have he : EV a = EU (EW b) := by
    apply vectorH1ToTensorL2_injective g
    calc
      TensorH1ComplToTensorL2 g 1 0 (EV a) = LV (TensorH1ComplToTensorL2 gV 1 0 a) := hEV a
      _ = LV (J (TensorH1ComplToTensorL2 gW 1 0 b)) := congrArg LV hab
      _ = LU (LW (TensorH1ComplToTensorL2 gW 1 0 b)) := hJ _
      _ = LU (TensorH1ComplToTensorL2 (g.restrictOpen U) 1 0 (EW b)) :=
        congrArg LU (hEW b).symm
      _ = TensorH1ComplToTensorL2 g 1 0 (EU (EW b)) := (hEU (EW b)).symm
  refine ⟨he, ?_⟩
  have hn := congrArg norm he
  simpa only [EV.norm_map, EU.norm_map, EW.norm_map] using hn

private lemma core_forward_lift
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let gV := g.restrictOpen V
    let gW := (g.restrictOpen U).restrictOpen W
    let J := (exists_unique_native_nested_vector_transport g hVU).choose
    ∀ a : SmoothCcTensorH1 gW 1 0, ∃ b : TensorH1Compl gV 1 0,
      TensorH1ComplToTensorL2 gV 1 0 b = J (TensorH1ComplToTensorL2 gW 1 0 a) ∧
      ‖b‖ = ‖a‖ := by
  intro _σU _σV W _σW gV gW J a
  obtain ⟨X, rfl⟩ := vectorCoreToTensorH1_compactTangent_surjective gW a
  obtain ⟨Y, _hY, hJY⟩ := (exists_unique_native_nested_vector_transport g hVU).choose_spec.1.1 X
  let b := smoothToTensorH1Compl gV 1 0 (vectorCoreToTensorH1 gV
    (compactlySupportedSmoothTangentSections I V).subtype
    compactlySupportedSmoothTangentSections_support Y)
  have hj : TensorH1ComplToTensorL2 gV 1 0 b =
      J (TensorH1ComplToTensorL2 gW 1 0
        (smoothToTensorH1Compl gW 1 0 (vectorCoreToTensorH1 gW
          (compactlySupportedSmoothTangentSections I W).subtype
          compactlySupportedSmoothTangentSections_support X))) := by
    dsimp only [b]
    erw [TensorH1ComplToTensorL2_vectorCoreToTensorH1,
      TensorH1ComplToTensorL2_vectorCoreToTensorH1]
    exact hJY.symm
  refine ⟨b, hj, ?_⟩
  exact (nested_h1_ambient_of_l2 g hVU b _ hj).2.trans (UniformSpace.Completion.norm_coe _)

private lemma core_inverse_lift
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let gV := g.restrictOpen V
    let gW := (g.restrictOpen U).restrictOpen W
    let J := (exists_unique_native_nested_vector_transport g hVU).choose
    ∀ a : SmoothCcTensorH1 gV 1 0, ∃ b : TensorH1Compl gW 1 0,
      TensorH1ComplToTensorL2 gW 1 0 b = J.symm (TensorH1ComplToTensorL2 gV 1 0 a) ∧
      ‖b‖ = ‖a‖ := by
  intro _σU _σV W _σW gV gW J a
  obtain ⟨X, rfl⟩ := vectorCoreToTensorH1_compactTangent_surjective gV a
  obtain ⟨Y, _hY, hJY⟩ :=
    (exists_unique_native_nested_vector_transport g hVU).choose_spec.1.2.1 X
  let b := smoothToTensorH1Compl gW 1 0 (vectorCoreToTensorH1 gW
    (compactlySupportedSmoothTangentSections I W).subtype
    compactlySupportedSmoothTangentSections_support Y)
  let a := smoothToTensorH1Compl gV 1 0 (vectorCoreToTensorH1 gV
    (compactlySupportedSmoothTangentSections I V).subtype
    compactlySupportedSmoothTangentSections_support X)
  have hj : TensorH1ComplToTensorL2 gW 1 0 b =
      J.symm (TensorH1ComplToTensorL2 gV 1 0 a) := by
    dsimp only [a, b]
    erw [TensorH1ComplToTensorL2_vectorCoreToTensorH1,
      TensorH1ComplToTensorL2_vectorCoreToTensorH1]
    exact hJY.symm
  refine ⟨b, hj, ?_⟩
  have hab : TensorH1ComplToTensorL2 gV 1 0 a = J (TensorH1ComplToTensorL2 gW 1 0 b) :=
    ((congrArg J hj).trans (J.apply_symm_apply _)).symm
  exact (nested_h1_ambient_of_l2 g hVU a b hab).2.symm.trans
    (UniformSpace.Completion.norm_coe _)


section EnergyTransport
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [T2Space N] [SigmaCompactSpace N]
private lemma energy_transport (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N)
    (K : TensorH1Compl h 1 0 ≃ₗᵢ[ℝ] TensorH1Compl g 1 0)
    (J : TensorL2 1 0 h ≃ₗᵢ[ℝ] TensorL2 1 0 g)
    (hK : ∀ a, TensorH1ComplToTensorL2 g 1 0 (K a) =
      J (TensorH1ComplToTensorL2 h 1 0 a))
    (u v : TensorH1Compl h 1 0) :
    ⟪tensorCovGradL2Compl g 1 0 (K u), tensorCovGradL2Compl g 1 0 (K v)⟫_ℝ =
      ⟪tensorCovGradL2Compl h 1 0 u, tensorCovGradL2Compl h 1 0 v⟫_ℝ := by
  have hn (a : TensorH1Compl h 1 0) :
      ‖tensorCovGradL2Compl g 1 0 (K a)‖ = ‖tensorCovGradL2Compl h 1 0 a‖ := by
    have hm := vectorH1_norm_sq_eq_mass_add_covGrad g (K a)
    have hu := vectorH1_norm_sq_eq_mass_add_covGrad h a
    rw [K.norm_map, hK, J.norm_map] at hm
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [hm, hu]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  simp only [← map_add, hn]
end EnergyTransport

def nativeNestedVectorH1TransportContract
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) : Prop :=
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I V.isOpen)
    let W := nestedOpen (U := U) (V := V)
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I W.isOpen)
    let F := flatNestedDiffeo (I := I) hVU
    let gV := g.restrictOpen V
    let gW := (g.restrictOpen U).restrictOpen W
    let J := (exists_unique_native_nested_vector_transport g hVU).choose
    let EV := (exists_unique_native_vector_open_H1_extension g V).choose
    let EU := (exists_unique_native_vector_open_H1_extension g U).choose
    let EW := (exists_unique_native_vector_open_H1_extension (g.restrictOpen U) W).choose
    let liftV := fun X : compactlySupportedSmoothTangentSections (I := I) (M := V) =>
      smoothToTensorH1Compl gV 1 0 (vectorCoreToTensorH1 gV
        (compactlySupportedSmoothTangentSections I V).subtype
        compactlySupportedSmoothTangentSections_support X)
    let liftW := fun X : compactlySupportedSmoothTangentSections (I := I) (M := W) =>
      smoothToTensorH1Compl gW 1 0 (vectorCoreToTensorH1 gW
        (compactlySupportedSmoothTangentSections I W).subtype
        compactlySupportedSmoothTangentSections_support X)
    ∃! K : TensorH1Compl gW 1 0 ≃ₗᵢ[ℝ] TensorH1Compl gV 1 0,
      (∀ u : TensorH1Compl gW 1 0,
        TensorH1ComplToTensorL2 gV 1 0 (K u) = J (TensorH1ComplToTensorL2 gW 1 0 u)) ∧
      (∀ u : TensorH1Compl gV 1 0,
        TensorH1ComplToTensorL2 gW 1 0 (K.symm u) =
          J.symm (TensorH1ComplToTensorL2 gV 1 0 u)) ∧
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := W),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := V),
          (∀ x : V, Y.val x = X.val (F x)) ∧ K (liftW X) = liftV Y) ∧
      (∀ X : compactlySupportedSmoothTangentSections (I := I) (M := V),
        ∃ Y : compactlySupportedSmoothTangentSections (I := I) (M := W),
          (∀ x : W, Y.val x = X.val (F.symm x)) ∧ K.symm (liftV X) = liftW Y) ∧
      (∀ u v : TensorH1Compl gW 1 0,
        ⟪tensorCovGradL2Compl gV 1 0 (K u), tensorCovGradL2Compl gV 1 0 (K v)⟫_ℝ =
          ⟪tensorCovGradL2Compl gW 1 0 u, tensorCovGradL2Compl gW 1 0 v⟫_ℝ) ∧
      (∀ u : TensorH1Compl gW 1 0, EV (K u) = EU (EW u))

/-- The actual nested vector L² identification lifts uniquely to native H¹,
preserving covariant energy and both routes of zero extension. -/
theorem exists_unique_native_nested_vector_H1_transport
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedVectorH1TransportContract g hVU := by
  unfold nativeNestedVectorH1TransportContract
  intro _σU _σV W _σW F gV gW J EV EU EW liftV liftW
  obtain ⟨L, hL⟩ := completion_lift (A := SmoothCcTensorH1 gW 1 0)
    (TensorH1ComplToTensorL2 gW 1 0) (TensorH1ComplToTensorL2 gV 1 0)
    (vectorH1ToTensorL2_injective gV) J.toLinearIsometry (core_forward_lift g hVU)
  obtain ⟨R, hR⟩ := completion_lift (A := SmoothCcTensorH1 gV 1 0)
    (TensorH1ComplToTensorL2 gV 1 0) (TensorH1ComplToTensorL2 gW 1 0)
    (vectorH1ToTensorL2_injective gW) J.symm.toLinearIsometry (core_inverse_lift g hVU)
  let K : TensorH1Compl gW 1 0 ≃ₗᵢ[ℝ] TensorH1Compl gV 1 0 :=
    { toLinearEquiv :=
        { toLinearMap := L.toLinearMap
          invFun := R
          left_inv := by
            intro u
            apply vectorH1ToTensorL2_injective gW
            change TensorH1ComplToTensorL2 gW 1 0 (R (L u)) = _
            rw [hR, hL]
            exact J.symm_apply_apply _
          right_inv := by
            intro u
            apply vectorH1ToTensorL2_injective gV
            change TensorH1ComplToTensorL2 gV 1 0 (L (R u)) = _
            rw [hL, hR]
            exact J.apply_symm_apply _ }
      norm_map' := L.norm_map }
  have hK : ∀ u, TensorH1ComplToTensorL2 gV 1 0 (K u) =
      J (TensorH1ComplToTensorL2 gW 1 0 u) := hL
  have hKi : ∀ u, TensorH1ComplToTensorL2 gW 1 0 (K.symm u) =
      J.symm (TensorH1ComplToTensorL2 gV 1 0 u) := hR
  refine ⟨K, ⟨hK, hKi, ?_, ?_, energy_transport gV gW K J hK, ?_⟩, ?_⟩
  · intro X
    obtain ⟨Y, hY, hJY⟩ :=
      (exists_unique_native_nested_vector_transport g hVU).choose_spec.1.1 X
    refine ⟨Y, hY, ?_⟩
    apply vectorH1ToTensorL2_injective gV
    rw [hK]
    dsimp only [liftV, liftW]
    erw [TensorH1ComplToTensorL2_vectorCoreToTensorH1,
      TensorH1ComplToTensorL2_vectorCoreToTensorH1]
    exact hJY
  · intro X
    obtain ⟨Y, hY, hJY⟩ :=
      (exists_unique_native_nested_vector_transport g hVU).choose_spec.1.2.1 X
    refine ⟨Y, hY, ?_⟩
    apply vectorH1ToTensorL2_injective gW
    rw [hKi]
    dsimp only [liftV, liftW]
    erw [TensorH1ComplToTensorL2_vectorCoreToTensorH1,
      TensorH1ComplToTensorL2_vectorCoreToTensorH1]
    exact hJY
  · intro u
    exact (nested_h1_ambient_of_l2 g hVU (K u) u (hK u)).1
  · intro K' hK'
    apply DFunLike.ext
    intro u
    apply vectorH1ToTensorL2_injective gV
    exact (hK'.1 u).trans (hK u).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
