/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpWeak
import RicciFlow.Analysis.Sobolev.CanonicalTerminalPairing

/-! # One contractive forward operator on the full weighted Hilbert spaces -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- Assemble the full weighted operator from the local physical pairing and sharp bound. -/
def nativeForwardSharpExtensionContract (q g : SmoothRiemannianMetric I M)
    (k ρ : C^∞⟮I, M; ℝ⟯) : Prop :=
  let : ∀ V : AdjointCarrier M, SigmaCompactSpace V.val := fun V =>
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  ∀ w : Lp ℝ 2 (riemannianVolumeMeasure I M q),
    (w =ᵐ[riemannianVolumeMeasure I M q] (fun x => Real.sqrt (k x))) →
    let P := fun Z : Test => (exists_unique_native_weighted_source_map q Z.val
      Z.property.1 Z.property.2).choose w
    ∀ (B : Test → TensorL2 1 0 g) (W : Test → ∀ x : M, TangentSpace I x),
      (∀ V : AdjointCarrier M,
        let qV := q.restrictOpen V.val
        let gV := g.restrictOpen V.val
        let R := (exists_unique_native_vector_open_L2_restriction g V.val).choose
        let ψ := fun x : V.val => (Real.sqrt (ρ (x : M)))⁻¹
        ∀ Z : Test, ∃ u : TensorL2 1 0 qV,
          compactVectorRealization qV u (fun x : V.val => W Z x) ∧
          ∃ C : ℝ, ∃ hb : MetricUniformEquivalentOn (univ : Set V.val) qV gV C,
          ∃ A : ℝ, ∃ hA : 0 ≤ A,
          ∃ hs : ContMDiff I 𝓘(ℝ) ∞ ψ, ∃ ha : ∀ x, |ψ x| ≤ A,
            R (B Z) = vectorL2Mul gV ψ hs A hA ha (vectorL2MetricEquiv qV gV hb u)) →
      (∀ V : AdjointCarrier M,
        let gV := g.restrictOpen V.val
        let μ := riemannianVolumeMeasure I V.val gV
        ∀ β : Yuan.MovingSourceTrace.CovectorField I V.val, Pro.MovingMass.CovSmooth β →
          IsCompact (closure {x : V.val | β x ≠ 0}) →
          ∃ U : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
            (∀ x v, gV.inner x v (U.val x) = β x v) ∧
            ∃ Y : TensorL2 1 0 q,
              ‖Y‖ ^ 2 ≤ ∫ x : V.val, ρ x * gV.inner x (U.val x) (U.val x) ∂μ ∧
              ∀ Z : Test, ⟪P Z, Y⟫_ℝ =
                ∫ x : V.val, ρ x * β x ((ρ x)⁻¹ • W Z x) ∂μ) →
      ∃! F : TensorL2 1 0 g →L[ℝ] TensorL2 1 0 q,
        ‖F‖ ≤ 1 ∧ ∀ Z : Test, F.adjoint (P Z) = B Z

private lemma contractive_adjoint_from_core {V J A T : Type*} [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [CompleteSpace J]
    (j : A →ₗ[ℝ] V) (hd : DenseRange j) (P : T → J) (B : T → V)
    (hs : ∀ y z : J, (∀ t, ⟪P t, y⟫_ℝ = ⟪P t, z⟫_ℝ) → y = z)
    (ht : ∀ x : A, ∃ y : J, ‖y‖ ^ 2 ≤ ‖j x‖ ^ 2 ∧
      ∀ t, ⟪P t, y⟫_ℝ = ⟪B t, j x⟫_ℝ) :
    ∃! F : V →L[ℝ] J, ‖F‖ ≤ 1 ∧ ∀ t, F.adjoint (P t) = B t := by
  classical
  choose y hn he using ht
  let L : A →ₗ[ℝ] J :=
    { toFun := y
      map_add' := by
        intro x z
        apply hs
        intro t
        rw [he, map_add, inner_add_right, inner_add_right, he, he]
      map_smul' := by
        intro a x
        apply hs
        intro t
        rw [he, map_smul, inner_smul_right, inner_smul_right, he]
        rfl }
  have hb (x : A) : ‖L x‖ ≤ 1 * ‖j x‖ := by
    rw [one_mul]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hn x)
  let F := L.extendOfNorm j
  have hF (x : A) : F (j x) = y x :=
    LinearMap.extendOfNorm_eq (f := L) (e := j) hd ⟨1, hb⟩ x
  have hadj (t : T) : F.adjoint (P t) = B t := by
    apply ext_inner_right ℝ
    intro v
    refine hd.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left, hF, he]
  refine ⟨F, ⟨LinearMap.opNorm_extendOfNorm_le hd zero_le_one hb, hadj⟩, ?_⟩
  rintro G ⟨_, hG⟩
  apply ContinuousLinearMap.ext
  intro v
  apply hs
  intro t
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left,
    hG, hadj]

open private restrictCompact extend_restrict from
  RicciFlow.Analysis.Integration.L2.VectorOpenL2Support in
private lemma compact_from_carrier (g : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ∃ V : AdjointCarrier M,
      let : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      let J := (exists_unique_native_vector_open_extension g V.val).choose
      ∃ U : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
        J (compactVectorToL2 (g.restrictOpen V.val) U) = compactVectorToL2 g X := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let K := CompactExhaustion.choice M
  obtain ⟨n, hn⟩ :=
    K.exists_superset_of_isCompact (compactlySupportedSmoothTangentSections_support X)
  let V : TopologicalSpace.Opens M := ⟨interior (K (n + 1)), isOpen_interior⟩
  have hv : IsCompact (closure (V : Set M)) :=
    (K.isCompact _).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact _).isClosed)
  have hs : tsupport X.val ⊆ (V : Set M) := hn.trans (K.subset_interior_succ n)
  let U := restrictCompact V X hs
  obtain ⟨Y, hy, he⟩ := (exists_unique_native_vector_open_extension g V).choose_spec.1.1 U
  have heq : Y = X := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    exact (hy x).trans (extend_restrict V X hs x)
  rw [heq] at he
  exact ⟨⟨V, hv⟩, U, he⟩

omit [I.Boundaryless] in
private lemma inverse_weight_pair (q g : SmoothRiemannianMetric I M)
    (ρ : M → ℝ) (hp : ∀ x, 0 < ρ x)
    (W : ∀ x : M, TangentSpace I x) (u : TensorL2 1 0 q) (hW : compactVectorRealization q u W)
    {C : ℝ} (hb : MetricUniformEquivalentOn (univ : Set M) q g C)
    (A : ℝ) (ha : 0 ≤ A) (hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => (Real.sqrt (ρ x))⁻¹))
    (hu : ∀ x, |(Real.sqrt (ρ x))⁻¹| ≤ A)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    let ψ := fun x => (Real.sqrt (ρ x))⁻¹
    let L := vectorL2MetricEquiv q g hb
    let U := compactTangentMul ψ hs X
    ⟪vectorL2Mul g ψ hs A ha hu (L u), compactVectorToL2 g X⟫_ℝ =
      ∫ x, ρ x * g.inner x (U.val x) ((ρ x)⁻¹ • W x) ∂riemannianVolumeMeasure I M g := by
  intro ψ L U
  have hm : vectorL2Mul g ψ hs A ha hu (compactVectorToL2 g X) = compactVectorToL2 g U :=
    vectorL2Mul_core g ψ hs A ha hu X
  have ht : L (compactVectorToL2 q U) = compactVectorToL2 g U :=
    vectorL2MetricEquiv_tangent q g hb U
  rw [vectorL2Mul_pairing_symm, hm, ← ht]
  refine ((moving_compact_pairing q g hb u W hW U).2).trans ?_
  apply integral_congr_ae
  filter_upwards [] with x
  rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ (hp x).ne', g.symm]

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E] in
private lemma inverse_weight_mass (g : SmoothRiemannianMetric I M)
    (ρ : M → ℝ) (hp : ∀ x, 0 < ρ x)
    (hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => (Real.sqrt (ρ x))⁻¹))
    (X U : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hU : ∀ x v, g.inner x v (U.val x) =
      g.inner x ((compactTangentMul _ hs X).val x) v) (x : M) :
    ρ x * g.inner x (U.val x) (U.val x) = g.inner x (X.val x) (X.val x) := by
  rw [hU, hU]
  change ρ x * g.inner x ((Real.sqrt (ρ x))⁻¹ • X.val x)
    ((Real.sqrt (ρ x))⁻¹ • X.val x) = _
  simp only [map_smul, smul_apply, smul_eq_mul]
  rw [← mul_assoc (Real.sqrt (ρ x))⁻¹, ← sq, inv_pow, Real.sq_sqrt (hp x).le,
    mul_inv_cancel_left₀ (hp x).ne']

omit [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ E] in
private lemma compact_lowering (g : SmoothRiemannianMetric I M)
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    let β : Yuan.MovingSourceTrace.CovectorField I M := fun x => g.inner x (Y.val x)
    Pro.MovingMass.CovSmooth β ∧ IsCompact (closure {x : M | β x ≠ 0}) := by
  intro β
  refine ⟨g.contMDiff.clm_bundle_apply Y.val.contMDiff, ?_⟩
  apply (compactlySupportedSmoothTangentSections_support Y).of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx hz
  apply hx
  change g.inner x (Y.val x) = 0
  rw [hz]
  exact (g.inner x).map_zero

open private smooth_positive_sqrt from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalWeightedL2 in
/-- The weighted Hilbert adjoint of the forward contraction is the given canonical vector. -/
theorem native_forward_sharp_extension (q g : SmoothRiemannianMetric I M)
    (k ρ : C^∞⟮I, M; ℝ⟯) (hp : ∀ x, 0 < k x) (hr : ∀ x, 0 < ρ x) :
    nativeForwardSharpExtensionContract q g k ρ := by
  unfold nativeForwardSharpExtensionContract
  intro i Test w hw P B W hcoord hpair
  have hsep (y z : TensorL2 1 0 q) (he : ∀ t, ⟪P t, y⟫_ℝ = ⟪P t, z⟫_ℝ) : y = z :=
    (native_forward_sharp_weak q k hp w hw (fun _ => z) (‖z‖ ^ 2) z
      (Eventually.of_forall fun _ => le_rfl) (fun _ => tendsto_const_nhds)).2 y he
  refine contractive_adjoint_from_core (compactVectorToL2 g)
    (denseRange_compactTangentTensorL2 g) P B hsep ?_
  intro x
  obtain ⟨V, X, hX⟩ := compact_from_carrier g x
  let gV := g.restrictOpen V.val
  let qV := q.restrictOpen V.val
  let R := (exists_unique_native_vector_open_L2_restriction g V.val).choose
  let ψ := fun y : V.val => (Real.sqrt (ρ (y : M)))⁻¹
  have hs : ContMDiff I 𝓘(ℝ) ∞ ψ :=
    ((smooth_positive_sqrt ρ hr).inv₀ (fun y => (Real.sqrt_pos.mpr (hr y)).ne')).comp
      contMDiff_subtype_val
  let D := compactTangentMul ψ hs X
  let β := fun y : V.val => gV.inner y (D.val y)
  obtain ⟨hβ, hc⟩ := compact_lowering gV D
  obtain ⟨U, hU, Y, hY, he⟩ := hpair V β hβ hc
  refine ⟨Y, hY.trans_eq ?_, fun Z => ?_⟩
  · rw [← hX, LinearIsometry.norm_map, ← real_inner_self_eq_norm_sq]
    change _ = ⟪compactVectorToL2 gV X, compactVectorToL2 gV X⟫_ℝ
    rw [inner_compactVectorToL2]
    apply integral_congr_ae
    exact Eventually.of_forall (inverse_weight_mass gV (fun y => ρ y) (fun y => hr y) hs X U hU)
  · obtain ⟨u, hu, C, hb, A, ha, ht, hm, hR⟩ := hcoord V Z
    have hJ : ⟪R (B Z), compactVectorToL2 gV X⟫_ℝ = ⟪B Z, compactVectorToL2 g x⟫_ℝ :=
      ((exists_unique_native_vector_open_L2_restriction g V.val).choose_spec.1.2.2.1
        (B Z) (compactVectorToL2 gV X)).trans (congrArg (fun y => ⟪B Z, y⟫_ℝ) hX)
    refine (he Z).trans (Eq.trans ?_ hJ)
    change R (B Z) = _ at hR
    rw [hR]
    exact (inverse_weight_pair qV gV (fun y => ρ y) (fun y => hr y)
      (fun y : V.val => W Z y) u hu hb A ha ht hm X).symm
end DifferentialGeometry.PDE.RicciFlow
end
