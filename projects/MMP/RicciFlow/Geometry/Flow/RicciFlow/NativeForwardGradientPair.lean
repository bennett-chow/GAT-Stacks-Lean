/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpExtension
import RicciFlow.Analysis.Sobolev.VectorH1Divergence
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.IntegrationByParts

/-! # Compact differentials and the weighted divergence on the original manifold -/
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

open DifferentialGeometry.Integral.DivergenceTheorem

/-- The raised compact differential in the square-root weighted Hilbert realization. -/
def weightedGradientInput (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯)
    (hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.sqrt (ρ x)))
    (h : C^∞⟮I, M; ℝ⟯) (hh : HasCompactSupport h) : TensorL2 1 0 g :=
  compactVectorToL2 g (compactTangentMul _ hs ⟨gradG g h, hasCompactSupport_grad_g g h hh⟩)

/-- The weighted divergence of the adjoint is the ordinary divergence of its density
divided by the row density. -/
def rowAdjointDivergence (g : SmoothRiemannianMetric I M) (ρ : C^∞⟮I, M; ℝ⟯)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  (ρ x)⁻¹ * divergenceG g W x

/-- The global compact differential pairing in terms of the original density. -/
def nativeForwardGradientPairContract (q g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) : Prop :=
  let : ∀ V : AdjointCarrier M, SigmaCompactSpace V.val := fun V =>
    isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  ∀ (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : TensorL2 1 0 g),
    (∀ V : AdjointCarrier M,
      let qV := q.restrictOpen V.val
      let gV := g.restrictOpen V.val
      let R := (exists_unique_native_vector_open_L2_restriction g V.val).choose
      let ψ := fun x : V.val => (Real.sqrt (ρ (x : M)))⁻¹
      ∃ u : TensorL2 1 0 qV,
        compactVectorRealization qV u (fun x : V.val => W x) ∧
        ∃ C : ℝ, ∃ hb : MetricUniformEquivalentOn (univ : Set V.val) qV gV C,
        ∃ A : ℝ, ∃ hA : 0 ≤ A,
        ∃ hs : ContMDiff I 𝓘(ℝ) ∞ ψ, ∃ ha : ∀ x, |ψ x| ≤ A,
          R b = vectorL2Mul gV ψ hs A hA ha (vectorL2MetricEquiv qV gV hb u)) →
    let μ := riemannianVolumeMeasure I M g
    let d := rowAdjointDivergence g ρ W
    let X := fun x => (ρ x)⁻¹ • W x
    ∀ (hs : ContMDiff I 𝓘(ℝ) ∞ (fun x => Real.sqrt (ρ x)))
      (h : C^∞⟮I, M; ℝ⟯) (hh : HasCompactSupport h),
      let p := fun x => ρ x * g.inner x (X x) (gradFun g h x)
      let r := fun x => ρ x * h x * d x
      Integrable p μ ∧ Integrable r μ ∧
      ⟪b, weightedGradientInput g ρ hs h hh⟫_ℝ = ∫ x, p x ∂μ ∧
      (∫ x, p x ∂μ) = -(∫ x, r x ∂μ)

private lemma compact_scalar_green (g : SmoothRiemannianMetric I M)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (h : C^∞⟮I, M; ℝ⟯) (hh : HasCompactSupport h) :
    let μ := riemannianVolumeMeasure I M g
    let p := fun x => g.inner x (W x) (gradFun g h x)
    let r := fun x => h x * divergenceG g W x
    Integrable p μ ∧ Integrable r μ ∧ (∫ x, p x ∂μ) = -(∫ x, r x ∂μ) := by
  intro μ p r
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let Y := smoothSmul (h : M → ℝ) h.contMDiff W
  have hc : HasCompactSupport Y := by
    apply HasCompactSupport.of_support_subset_isCompact (hh : IsCompact (tsupport h))
    intro x hx
    by_contra hm
    have hz : h x = 0 := image_eq_zero_of_notMem_tsupport hm
    change h x • W x ≠ 0 at hx
    exact hx (by rw [hz, zero_smul])
  have hr : Integrable r μ :=
    Continuous.integrable_of_hasCompactSupport
      (h.contMDiff.continuous.mul (divergence_g_contMDiff g W).continuous) hh.mul_right
  have hp : Integrable p μ := by
    have hpc : Continuous p := (contMDiff_g_inner_of_smooth_sections g W (gradG g h)).continuous
    apply hpc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hh : IsCompact (tsupport h))
    intro x hx
    apply support_gradFun_subset g h
    intro hz
    exact hx (by simp only [p, hz]; exact (g.inner x (W x)).map_zero)
  have hs : (∫ x, (r x + p x) ∂μ) = 0 := by
    refine Eq.trans ?_ (integral_divergence_eq_zero_of_hasCompactSupport g Y hc)
    apply integral_congr_ae
    filter_upwards [] with x
    exact ((divergence_g_smoothSmul g h h.contMDiff W x).trans
      (congrArg (r x + ·) (tangentSectionAction_eq_inner_grad_g g h W x))).symm
  rw [integral_add hr hp, add_comm] at hs
  exact ⟨hp, hr, eq_neg_of_add_eq_zero_left hs⟩

open private restrictCompact extend_restrict from
  RicciFlow.Analysis.Integration.L2.VectorOpenL2Support in
private lemma compact_section_chart (g : SmoothRiemannianMetric I M)
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) :
    ∃ V : AdjointCarrier M,
      let : SigmaCompactSpace V.val := isSigmaCompact_iff_sigmaCompactSpace.mp
        (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
      let J := (exists_unique_native_vector_open_extension g V.val).choose
      tsupport Y.val ⊆ (V.val : Set M) ∧
      ∃ U : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
        (∀ x : V.val, U.val x = φ x • Y.val x) ∧
        J (compactVectorToL2 (g.restrictOpen V.val) U) =
          compactVectorToL2 g (compactTangentMul φ hφ Y) := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let K := CompactExhaustion.choice M
  obtain ⟨n, hn⟩ :=
    K.exists_superset_of_isCompact (compactlySupportedSmoothTangentSections_support Y)
  let V : TopologicalSpace.Opens M := ⟨interior (K (n + 1)), isOpen_interior⟩
  have hv : IsCompact (closure (V : Set M)) :=
    (K.isCompact _).of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset (K.isCompact _).isClosed)
  have hy : tsupport Y.val ⊆ (V : Set M) := hn.trans (K.subset_interior_succ n)
  let X := compactTangentMul φ hφ Y
  have hs : tsupport X.val ⊆ (V : Set M) := by
    refine Subset.trans (closure_mono ?_) hy
    intro x hx h
    change φ x • Y.val x ≠ 0 at hx
    apply hx
    rw [h]
    change φ x • (0 : E) = 0
    exact smul_zero (φ x)
  let U := restrictCompact V X hs
  obtain ⟨Z, hz, he⟩ := (exists_unique_native_vector_open_extension g V).choose_spec.1.1 U
  have heq : Z = X := by
    apply Subtype.ext
    apply ContMDiffSection.ext
    intro x
    exact (hz x).trans (extend_restrict V X hs x)
  rw [heq] at he
  exact ⟨⟨V, hv⟩, hy, U, fun x => restrictOpenTangentSection_apply V X.val x, he⟩

private lemma pairing_on_chart (g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (hr : ∀ x, 0 < ρ x)
    (W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hi : Integrable (fun x => g.inner x (W x) (Y.val x)) (riemannianVolumeMeasure I M g))
    (V : TopologicalSpace.Opens M) [SigmaCompactSpace V]
    (hY : tsupport Y.val ⊆ (V : Set M))
    (U : compactlySupportedSmoothTangentSections (I := I) (M := V))
    (hU : ∀ x : V, U.val x = Real.sqrt (ρ x) • Y.val x)
    (hd : ContMDiff I 𝓘(ℝ) ∞ (fun x : V => (Real.sqrt (ρ x))⁻¹)) :
    let gV := g.restrictOpen V
    let D := compactTangentMul _ hd U
    (∫ x : V, ρ x * gV.inner x (D.val x) ((ρ x)⁻¹ • W x)
      ∂riemannianVolumeMeasure I V gV) =
      ∫ x, g.inner x (W x) (Y.val x) ∂riemannianVolumeMeasure I M g := by
  intro gV D
  let p := fun x => g.inner x (W x) (Y.val x)
  have hz : ∀ᵐ x ∂riemannianVolumeMeasure I M g, x ∉ V → p x = 0 := by
    filter_upwards [] with x hx
    have he : Y.val x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hY h))
    unfold p
    rw [he]
    exact (g.inner x (W x)).map_zero
  have hv : Integrable p ((riemannianVolumeMeasure I M g).restrict V) := hi.restrict
  change _ = ∫ x, p x ∂riemannianVolumeMeasure I M g
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hz,
    ← map_riemannianVolumeMeasure_restrictOpen g V]
  rw [← map_riemannianVolumeMeasure_restrictOpen g V] at hv
  rw [integral_map continuous_subtype_val.measurable.aemeasurable hv.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with x
  have hD : D.val x = Y.val x := by
    change (Real.sqrt (ρ x))⁻¹ • U.val x = _
    rw [hU]
    exact inv_smul_smul₀ (Real.sqrt_pos.mpr (hr x)).ne' (Y.val x)
  rw [hD]
  change ρ x * g.inner (x : M) (Y.val x) ((ρ x)⁻¹ • W x) = g.inner (x : M) (W x) (Y.val x)
  rw [map_smul, smul_eq_mul, mul_inv_cancel_left₀ (hr x).ne', g.symm]

open private inverse_weight_pair from
  RicciFlow.Geometry.Flow.RicciFlow.NativeForwardSharpExtension in
/-- Test the prescribed weighted adjoint on a compact raised differential. -/
theorem native_forward_gradient_pair (q g : SmoothRiemannianMetric I M)
    (ρ : C^∞⟮I, M; ℝ⟯) (hr : ∀ x, 0 < ρ x) :
    nativeForwardGradientPairContract q g ρ := by
  unfold nativeForwardGradientPairContract
  intro i W b hcoord μ d X hs h hh p r
  have hp : p = fun x => g.inner x (W x) (gradFun g h x) := by
    funext x
    simp only [p, X, map_smul, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (hr x).ne']
  have hq : r = fun x => h x * divergenceG g W x := by
    funext x
    dsimp only [r, d, rowAdjointDivergence]
    rw [mul_comm (ρ x), mul_assoc, mul_inv_cancel_left₀ (hr x).ne']
  obtain ⟨hi, hj, he⟩ := compact_scalar_green g W h hh
  rw [hp, hq]
  refine ⟨hi, hj, ?_, he⟩
  let Y : compactlySupportedSmoothTangentSections (I := I) (M := M) :=
    ⟨gradG g h, hasCompactSupport_grad_g g h hh⟩
  obtain ⟨V, hY, U, hU, hJ⟩ := compact_section_chart g Y _ hs
  let gV := g.restrictOpen V.val
  let qV := q.restrictOpen V.val
  let R := (exists_unique_native_vector_open_L2_restriction g V.val).choose
  have hj' : ⟪R b, compactVectorToL2 gV U⟫_ℝ = ⟪b, weightedGradientInput g ρ hs h hh⟫_ℝ :=
    ((exists_unique_native_vector_open_L2_restriction g V.val).choose_spec.1.2.2.1
      b (compactVectorToL2 gV U)).trans (congrArg (fun y => ⟪b, y⟫_ℝ) hJ)
  obtain ⟨u, hu, C, hb, A, ha, ht, hm, hR⟩ := hcoord V
  refine hj'.symm.trans ?_
  change R b = _ at hR
  rw [hR]
  exact (inverse_weight_pair qV gV (fun y => ρ y) (fun y => hr y)
    (fun y : V.val => W y) u hu hb A ha ht hm U).trans
      (pairing_on_chart g ρ hr W Y hi V.val hY U hU ht)

end DifferentialGeometry.PDE.RicciFlow
end
