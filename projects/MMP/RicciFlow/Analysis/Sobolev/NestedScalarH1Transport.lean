/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.L2.NestedScalarTransport
import RicciFlow.Analysis.Sobolev.OpenDomainCompletion
import RicciFlow.Analysis.Sobolev.ScalarRelativeWeakLaplacian

/-! # Native scalar H1 transport between direct and nested open carriers -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Tensor0SBundle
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

private lemma scalar_core_ae (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g f hf hfc⟩) =ᵐ[
      riemannianVolumeMeasure I M g] f := by
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  simpa only [SmoothCcTensor.scalar0_ofScalar] using
    (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g f hf hfc) 2).coeFn_toLp

section CoreTransport
variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
variable [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
private lemma core_l2_pullback (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N) (F : Diffeomorph I I M N ∞)
    (hF : MeasurePreserving F (riemannianVolumeMeasure I M g) (riemannianVolumeMeasure I N h))
    (L : Lp ℝ 2 (riemannianVolumeMeasure I N h) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hL : ∀ a, L a =ᵐ[riemannianVolumeMeasure I M g] fun x => a (F x))
    (f : N → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f) :
    scalarH1ToL2 g (smoothToTensorH1Compl g 0 0
        ⟨SmoothCcTensor.ofScalar g (f ∘ F) (hf.comp F.contMDiff)
          (hfc.comp_homeomorph F.toHomeomorph)⟩) =
      L (scalarH1ToL2 h (smoothToTensorH1Compl h 0 0 ⟨SmoothCcTensor.ofScalar h f hf hfc⟩)) := by
  apply Lp.ext
  exact (scalar_core_ae g (f ∘ F) _ _).trans
    ((hL _).trans (hF.quasiMeasurePreserving.ae_eq_comp (scalar_core_ae h f hf hfc))).symm

private lemma energy_transport (g : SmoothRiemannianMetric I M)
    (h : SmoothRiemannianMetric I N)
    (K : TensorH1Compl h 0 0 ≃ₗᵢ[ℝ] TensorH1Compl g 0 0)
    (L : Lp ℝ 2 (riemannianVolumeMeasure I N h) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hK : ∀ a, scalarH1ToL2 g (K a) = L (scalarH1ToL2 h a))
    (u v : TensorH1Compl h 0 0) :
    scalarMinimalEnergy g (K u) (K v) = scalarMinimalEnergy h u v := by
  change ⟪K u, K v⟫_ℝ - ⟪scalarH1ToL2 g (K u), scalarH1ToL2 g (K v)⟫_ℝ =
    ⟪u, v⟫_ℝ - ⟪scalarH1ToL2 h u, scalarH1ToL2 h v⟫_ℝ
  rw [K.inner_map_map, hK, hK, L.inner_map_map]
end CoreTransport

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
    let L := (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose
    let EV := scalarOpenH1Isometry g V
    let EU := scalarOpenH1Isometry g U
    let EW := scalarOpenH1Isometry (g.restrictOpen U) W
    ∀ (a : TensorH1Compl gV 0 0) (b : TensorH1Compl gW 0 0),
      scalarH1ToL2 gV a = L (scalarH1ToL2 gW b) →
      EV a = EU (EW b) ∧ ‖a‖ = ‖b‖ := by
  intro _σU _σV W _σW gV gW L EV EU EW a b hab
  have hE (U : TopologicalSpace.Opens M) :
      let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
      ∀ a, scalarH1ToL2 g (scalarOpenH1Isometry g U a) =
        scalarOpenL2Isometry g U (scalarH1ToL2 (g.restrictOpen U) a) :=
    scalarOpenH1Isometry_scalar g U
  have hW (b : TensorH1Compl gW 0 0) :
      scalarH1ToL2 (g.restrictOpen U) (EW b) =
        scalarOpenL2Isometry (g.restrictOpen U) W (scalarH1ToL2 gW b) :=
    scalarOpenH1Isometry_scalar (g.restrictOpen U) W b
  have hL := (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose_spec.1.2.2
  have he : EV a = EU (EW b) := by
    apply scalarH1ToL2_injective g
    calc
      scalarH1ToL2 g (EV a) = scalarOpenL2Isometry g V (scalarH1ToL2 gV a) := hE V a
      _ = scalarOpenL2Isometry g V (L (scalarH1ToL2 gW b)) := congrArg _ hab
      _ = scalarOpenL2Isometry g U
          (scalarOpenL2Isometry (g.restrictOpen U) W (scalarH1ToL2 gW b)) := hL _
      _ = scalarOpenL2Isometry g U (scalarH1ToL2 (g.restrictOpen U) (EW b)) :=
        congrArg _ (hW b).symm
      _ = scalarH1ToL2 g (EU (EW b)) := (hE U (EW b)).symm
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
    let L := (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose
    ∀ a : SmoothCcTensorH1 gW 0 0, ∃ b : TensorH1Compl gV 0 0,
      scalarH1ToL2 gV b = L (scalarH1ToL2 gW a) ∧ ‖b‖ = ‖a‖ := by
  intro _σU _σV W _σW gV gW L a
  let F := flatNestedDiffeo (I := I) hVU
  let f := TensorRSField.scalar0 a.toCcTensor.toSection
  have hf := TensorRSField.scalar0_smooth a.toCcTensor.toSection
  have hfc := SmoothCcTensor.scalar0_hasCompactSupport gW a.toCcTensor
  have ha : a = (⟨SmoothCcTensor.ofScalar gW f hf hfc⟩ : SmoothCcTensorH1 gW 0 0) :=
    SmoothCcTensorH1.eq_ofScalar_scalar0 gW a
  let b := smoothToTensorH1Compl gV 0 0
    (⟨SmoothCcTensor.ofScalar gV (f ∘ F) (hf.comp F.contMDiff)
      (hfc.comp_homeomorph F.toHomeomorph)⟩ : SmoothCcTensorH1 gV 0 0)
  have hj : scalarH1ToL2 gV b = L (scalarH1ToL2 gW a) := by
    rw [ha]
    exact core_l2_pullback gV gW F
      (exists_unique_native_nested_scalar_transport g hVU).2.1 L
      (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose_spec.1.1 f hf hfc
  refine ⟨b, hj, ?_⟩
  exact (nested_h1_ambient_of_l2 g hVU b a hj).2.trans (UniformSpace.Completion.norm_coe _)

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
    let L := (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose
    ∀ a : SmoothCcTensorH1 gV 0 0, ∃ b : TensorH1Compl gW 0 0,
      scalarH1ToL2 gW b = L.symm (scalarH1ToL2 gV a) ∧ ‖b‖ = ‖a‖ := by
  intro _σU _σV W _σW gV gW L a
  let F := flatNestedDiffeo (I := I) hVU
  let f := TensorRSField.scalar0 a.toCcTensor.toSection
  have hf := TensorRSField.scalar0_smooth a.toCcTensor.toSection
  have hfc := SmoothCcTensor.scalar0_hasCompactSupport gV a.toCcTensor
  have ha : a = (⟨SmoothCcTensor.ofScalar gV f hf hfc⟩ : SmoothCcTensorH1 gV 0 0) :=
    SmoothCcTensorH1.eq_ofScalar_scalar0 gV a
  let b := smoothToTensorH1Compl gW 0 0
    (⟨SmoothCcTensor.ofScalar gW (f ∘ F.symm) (hf.comp F.symm.contMDiff)
      (hfc.comp_homeomorph F.symm.toHomeomorph)⟩ : SmoothCcTensorH1 gW 0 0)
  have hj : scalarH1ToL2 gW b = L.symm (scalarH1ToL2 gV a) := by
    rw [ha]
    exact core_l2_pullback gW gV F.symm
      (exists_unique_native_nested_scalar_transport g hVU).2.2.1 L.symm
      (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose_spec.1.2.1 f hf hfc
  refine ⟨b, hj, ?_⟩
  have hab : scalarH1ToL2 gV a = L (scalarH1ToL2 gW b) :=
    ((congrArg L hj).trans (L.apply_symm_apply _)).symm
  exact (nested_h1_ambient_of_l2 g hVU a b hab).2.symm.trans
    (UniformSpace.Completion.norm_coe _)

def nativeNestedScalarH1TransportContract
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
    let L := (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose
    let EV := scalarOpenH1Isometry g V
    let EU := scalarOpenH1Isometry g U
    let EW := scalarOpenH1Isometry (g.restrictOpen U) W
    ∃! K : TensorH1Compl gW 0 0 ≃ₗᵢ[ℝ] TensorH1Compl gV 0 0,
      (∀ u : TensorH1Compl gW 0 0, scalarH1ToL2 gV (K u) = L (scalarH1ToL2 gW u)) ∧
      (∀ u : TensorH1Compl gV 0 0,
        scalarH1ToL2 gW (K.symm u) = L.symm (scalarH1ToL2 gV u)) ∧
      (∀ (f : W → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f),
        K (smoothToTensorH1Compl gW 0 0 ⟨SmoothCcTensor.ofScalar gW f hf hfc⟩) =
          smoothToTensorH1Compl gV 0 0
            ⟨SmoothCcTensor.ofScalar gV (f ∘ F) (hf.comp F.contMDiff)
              (hfc.comp_homeomorph F.toHomeomorph)⟩) ∧
      (∀ (f : V → ℝ) (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hfc : HasCompactSupport f),
        K.symm (smoothToTensorH1Compl gV 0 0 ⟨SmoothCcTensor.ofScalar gV f hf hfc⟩) =
          smoothToTensorH1Compl gW 0 0
            ⟨SmoothCcTensor.ofScalar gW (f ∘ F.symm) (hf.comp F.symm.contMDiff)
              (hfc.comp_homeomorph F.symm.toHomeomorph)⟩) ∧
      (∀ u v : TensorH1Compl gW 0 0,
        scalarMinimalEnergy gV (K u) (K v) = scalarMinimalEnergy gW u v) ∧
      (∀ u v : TensorH1Compl gW 0 0,
        Integrable (fun x => gV.inner x (scalarGlobalGradient gV (K u) x)
          (scalarGlobalGradient gV (K v) x)) (riemannianVolumeMeasure I V gV) ∧
        Integrable (fun x => gW.inner x (scalarGlobalGradient gW u x)
          (scalarGlobalGradient gW v x)) (riemannianVolumeMeasure I W gW) ∧
        (∫ x, gV.inner x (scalarGlobalGradient gV (K u) x)
          (scalarGlobalGradient gV (K v) x) ∂riemannianVolumeMeasure I V gV) =
        ∫ x, gW.inner x (scalarGlobalGradient gW u x)
          (scalarGlobalGradient gW v x) ∂riemannianVolumeMeasure I W gW) ∧
      (∀ u : TensorH1Compl gW 0 0, EV (K u) = EU (EW u))

/-- The actual nested scalar L² identification lifts uniquely to native H¹,
preserving physical gradient energy and both routes of zero extension. -/
theorem exists_unique_native_nested_scalar_H1_transport
    (g : SmoothRiemannianMetric I M) {U V : TopologicalSpace.Opens M} (hVU : V ≤ U) :
    nativeNestedScalarH1TransportContract g hVU := by
  unfold nativeNestedScalarH1TransportContract
  intro _σU _σV W _σW F gV gW L EV EU EW
  obtain ⟨P, hP⟩ := completion_lift (A := SmoothCcTensorH1 gW 0 0)
    (scalarH1ToL2 gW) (scalarH1ToL2 gV)
    (scalarH1ToL2_injective gV) L.toLinearIsometry (core_forward_lift g hVU)
  obtain ⟨R, hR⟩ := completion_lift (A := SmoothCcTensorH1 gV 0 0)
    (scalarH1ToL2 gV) (scalarH1ToL2 gW)
    (scalarH1ToL2_injective gW) L.symm.toLinearIsometry (core_inverse_lift g hVU)
  let K : TensorH1Compl gW 0 0 ≃ₗᵢ[ℝ] TensorH1Compl gV 0 0 :=
    { toLinearEquiv :=
        { toLinearMap := P.toLinearMap
          invFun := R
          left_inv := by
            intro u
            apply scalarH1ToL2_injective gW
            change scalarH1ToL2 gW (R (P u)) = _
            rw [hR, hP]
            exact L.symm_apply_apply _
          right_inv := by
            intro u
            apply scalarH1ToL2_injective gV
            change scalarH1ToL2 gV (P (R u)) = _
            rw [hP, hR]
            exact L.apply_symm_apply _ }
      norm_map' := P.norm_map }
  have hK : ∀ u, scalarH1ToL2 gV (K u) = L (scalarH1ToL2 gW u) := hP
  have hKi : ∀ u, scalarH1ToL2 gW (K.symm u) = L.symm (scalarH1ToL2 gV u) := hR
  have hE := energy_transport gV gW K L hK
  refine ⟨K, ⟨hK, hKi, ?_, ?_, hE, ?_, ?_⟩, ?_⟩
  · intro f hf hfc
    apply scalarH1ToL2_injective gV
    rw [hK]
    exact (core_l2_pullback gV gW F
      (exists_unique_native_nested_scalar_transport g hVU).2.1 L
      (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose_spec.1.1 f hf hfc).symm
  · intro f hf hfc
    apply scalarH1ToL2_injective gW
    rw [hKi]
    exact (core_l2_pullback gW gV F.symm
      (exists_unique_native_nested_scalar_transport g hVU).2.2.1 L.symm
      (exists_unique_native_nested_scalar_transport g hVU).2.2.2.choose_spec.1.2.1
      f hf hfc).symm
  · intro u v
    obtain ⟨hV, eV⟩ := scalarMinimalEnergy_eq_integral_globalGradient gV (K u) (K v)
    obtain ⟨hW, eW⟩ := scalarMinimalEnergy_eq_integral_globalGradient gW u v
    exact ⟨hV, hW, eV.symm.trans ((hE u v).trans eW)⟩
  · intro u
    exact (nested_h1_ambient_of_l2 g hVU (K u) u (hK u)).1
  · intro K' hK'
    apply DFunLike.ext
    intro u
    apply scalarH1ToL2_injective gV
    exact (hK'.1 u).trans (hK u).symm

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
