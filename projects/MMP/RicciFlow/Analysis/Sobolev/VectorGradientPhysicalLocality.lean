/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Tensor11PhysicalNorm
import RicciFlow.Analysis.Sobolev.VectorWeightedGradientExtension

/-! # Physical covariant-gradient norm under zero extension and localization -/
noncomputable section
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩
open TensorPhysicalNorm

open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.VectorField

open private coreEnergy covariant_pair from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
private lemma gradient_norm_core (g : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    (exists_unique_physical_tensor11_norm g).choose
      (tensorCovGradL2Compl g 1 0
        (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g X⟩))
      =ᵐ[riemannianVolumeMeasure I M g] fun x => Real.sqrt (coreEnergy g X X x) := by
  rw [tensorCovGradL2Compl_smoothToTensorH1Compl_eq_coe]
  filter_upwards [(exists_unique_physical_tensor11_norm g).choose_spec.1.2.1
    (covGrad g 1 0 (compactTangentTensorEquiv g X))] with x hx
  exact hx.trans (congrArg Real.sqrt (covariant_pair g X X x))

open private coreEnergy from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
open private compactExtension extension_unique cov_extension_on cov_extension_off from
  RicciFlow.Analysis.Sobolev.VectorOpenH1Extension in
/-- The physical gradient norm commutes with the original native H1 open zero extension. -/
theorem vector_open_gradient_physical_norm
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    let q := g.restrictOpen U
    let N := (exists_unique_physical_tensor11_norm g).choose
    let NU := (exists_unique_physical_tensor11_norm q).choose
    ∀ a : TensorH1Compl q 1 0,
      N (tensorCovGradL2Compl g 1 0 (vectorOpenH1Isometry g U a)) =
        scalarOpenL2Isometry g U (NU (tensorCovGradL2Compl q 1 0 a)) := by
  intro _σU q N NU a
  have hN := (exists_unique_physical_tensor11_norm g).choose_spec.1.1
  have hNU := (exists_unique_physical_tensor11_norm q).choose_spec.1.1
  let J := vectorOpenH1Isometry g U
  refine (denseRange_compactTangentTensorH1 q).induction_on a
    (isClosed_eq (hN.continuous.comp ((tensorCovGradL2Compl g 1 0).continuous.comp J.continuous))
      ((scalarOpenL2Isometry g U).continuous.comp
        (hNU.continuous.comp (tensorCovGradL2Compl q 1 0).continuous))) ?_
  intro X
  obtain ⟨Y, hY, hJX⟩ := (exists_unique_native_vector_open_H1_extension g U).choose_spec.1.1 X
  rw [extension_unique g U X Y hY] at hJX
  change J (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩) =
    smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g (compactExtension g U X)⟩ at hJX
  change N (tensorCovGradL2Compl g 1 0
    (J (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩))) =
      scalarOpenL2Isometry g U (NU (tensorCovGradL2Compl q 1 0
        (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩)))
  rw [hJX]
  apply Lp.ext
  have he := scalarOpenL2Isometry_coe_of_ae g U
    (NU (tensorCovGradL2Compl q 1 0
      (smoothToTensorH1Compl q 1 0 ⟨compactTangentTensorEquiv q X⟩))) _
    (gradient_norm_core q X)
  filter_upwards [gradient_norm_core g (compactExtension g U X), he] with x hx heq
  rw [hx, heq]
  by_cases hxu : x ∈ U
  · have hX : ((LeviCivita g).toFun (compactExtension g U X).val x).toLinearMap =
        ((LeviCivita q).toFun X.val (⟨x, hxu⟩ : U)).toLinearMap := by
      ext v
      exact cov_extension_on g U X ⟨x, hxu⟩ v
    have hinner : coreEnergy g (compactExtension g U X) (compactExtension g U X) x =
        coreEnergy q X X ⟨x, hxu⟩ := by
      dsimp only [coreEnergy]
      rw [hX]
      rfl
    rw [hinner]
    exact (Subtype.val_injective.extend_apply
      (fun y => Real.sqrt (coreEnergy q X X y)) (0 : M → ℝ) ⟨x, hxu⟩).symm
  · have hz : coreEnergy g (compactExtension g U X) (compactExtension g U X) x = 0 := by
      dsimp only [coreEnergy]
      rw [cov_extension_off g U X x hxu]
      exact ((MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).flat _).map_zero
    rw [hz, Real.sqrt_zero]
    symm
    apply Function.extend_apply'
    rintro ⟨y, rfl⟩
    exact hxu y.property

open private coreEnergy from RicciFlow.Analysis.Sobolev.VectorQuotientEnergy in
open private scalarLpMultiplier scalarLpMultiplier_coeFn from
  RicciFlow.Analysis.Sobolev.VectorPhysicalNormMultiplier in
/-- A cutoff equal to one near the observation preserves the physical gradient norm there. -/
theorem vector_gradient_norm_cutoff
    (g : SmoothRiemannianMetric I M) (φ χ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (Aφ Aχ Bχ : ℝ) (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ)
    (haφ : ∀ x, |φ x| ≤ Aφ) (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt (g.inner x (gradFun g χ x) (gradFun g χ x)) ≤ Bχ)
    (hnear : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1) :
    let N := (exists_unique_physical_tensor11_norm g).choose
    let G := tensorCovGradL2Compl g 1 0
    ∀ a : TensorH1Compl g 1 0,
      (fun x => |φ x| * N (G (vectorH1Mul g χ hχ Aχ Bχ hAχ hBχ haχ hbχ a)) x)
        =ᵐ[riemannianVolumeMeasure I M g] fun x => |φ x| * N (G a) x := by
  intro N G a
  have hm : MemLp (fun x => |φ x|) ⊤ (riemannianVolumeMeasure I M g) :=
    memLp_top_of_bound hφ.continuous.abs.aestronglyMeasurable Aφ
      (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs, abs_abs] using haφ x)
  let L := scalarLpMultiplier hm
  let W := vectorH1Mul g χ hχ Aχ Bχ hAχ hBχ haχ hbχ
  have hN := (exists_unique_physical_tensor11_norm g).choose_spec.1.1
  have he : L (N (G (W a))) = L (N (G a)) := by
    refine (denseRange_compactTangentTensorH1 g).induction_on a
      (isClosed_eq
        (L.continuous.comp (hN.continuous.comp (G.continuous.comp W.continuous)))
        (L.continuous.comp (hN.continuous.comp G.continuous))) ?_
    intro X
    have hW := vectorH1Mul_core g χ hχ Aχ Bχ hAχ hBχ haχ hbχ X
    change W _ = _ at hW
    change L (N (G (W (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g X⟩)))) =
      L (N (G (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g X⟩)))
    rw [hW]
    apply Lp.ext
    filter_upwards [scalarLpMultiplier_coeFn hm (N (G
      (smoothToTensorH1Compl g 1 0
        ⟨compactTangentTensorEquiv g (compactTangentMul χ hχ X)⟩))),
      scalarLpMultiplier_coeFn hm (N (G
        (smoothToTensorH1Compl g 1 0 ⟨compactTangentTensorEquiv g X⟩))),
      gradient_norm_core g (compactTangentMul χ hχ X), gradient_norm_core g X]
      with x hl hr hnl hnr
    rw [hl, hr, hnl, hnr]
    by_cases hx : φ x = 0
    · simp only [hx, abs_zero, zero_mul]
    have hfield : (compactTangentMul χ hχ X).val =ᶠ[𝓝 x] X.val := by
      filter_upwards [hnear x (subset_tsupport φ hx)] with y hy
      change χ y • X.val y = X.val y
      rw [hy, one_smul]
    have hd := (LeviCivita g).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (compactTangentMul χ hχ X).val.mdifferentiableAt X.val.mdifferentiableAt
      univ_mem hfield
    dsimp only [coreEnergy]
    rw [hd]
  filter_upwards [scalarLpMultiplier_coeFn hm (N (G (W a))),
    scalarLpMultiplier_coeFn hm (N (G a))] with x hl hr
  exact hl.symm.trans ((congrArg (fun f : Lp ℝ 2 (riemannianVolumeMeasure I M g) => f x)
    he).trans hr)

/-- Compatible native H1 localizations have the same physical gradient norm on the observation. -/
theorem vector_gradient_norm_compatible
    (g : SmoothRiemannianMetric I M) (φ χ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (Aφ Aχ Bχ : ℝ) (hAχ : 0 ≤ Aχ) (hBχ : 0 ≤ Bχ)
    (haφ : ∀ x, |φ x| ≤ Aφ) (haχ : ∀ x, |χ x| ≤ Aχ)
    (hbχ : ∀ x, Real.sqrt (g.inner x (gradFun g χ x) (gradFun g χ x)) ≤ Bχ)
    (hnear : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, χ y = 1)
    (ψ : M → ℝ) (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ)
    (Aψ Bψ : ℝ) (hAψ : 0 ≤ Aψ) (hBψ : 0 ≤ Bψ)
    (haψ : ∀ x, |ψ x| ≤ Aψ)
    (hbψ : ∀ x, Real.sqrt (g.inner x (gradFun g ψ x) (gradFun g ψ x)) ≤ Bψ)
    (hnearψ : ∀ x ∈ tsupport φ, ∀ᶠ y in 𝓝 x, ψ y = 1) :
    let N := (exists_unique_physical_tensor11_norm g).choose
    let G := tensorCovGradL2Compl g 1 0
    ∀ a b : TensorH1Compl g 1 0,
      vectorH1Mul g ψ hψ Aψ Bψ hAψ hBψ haψ hbψ a =
        vectorH1Mul g χ hχ Aχ Bχ hAχ hBχ haχ hbχ b →
      (fun x => |φ x| * N (G a) x)
        =ᵐ[riemannianVolumeMeasure I M g] fun x => |φ x| * N (G b) x := by
  intro N G a b hab
  have hl := vector_gradient_norm_cutoff g φ ψ hφ hψ Aφ Aψ Bψ hAψ hBψ haφ haψ hbψ
    hnearψ a
  have hr := vector_gradient_norm_cutoff g φ χ hφ hχ Aφ Aχ Bχ hAχ hBχ haφ haχ hbχ
    hnear b
  rw [hab] at hl
  exact hl.symm.trans hr

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
