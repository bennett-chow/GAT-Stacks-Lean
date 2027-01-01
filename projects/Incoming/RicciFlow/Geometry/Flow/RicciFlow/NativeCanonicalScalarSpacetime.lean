/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorScalarH1
import RicciFlow.Analysis.Sobolev.VectorInverseMassContraction
import RicciFlow.Analysis.Sobolev.InverseMassGeneratorForcing
import RicciFlow.Analysis.Sobolev.ScalarInverseDensityWeight
import RicciFlow.Analysis.Sobolev.ScalarH1MetricTransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorSpacetimeEquation

/-! The normalized scalar spacetime equation of the canonical vector row. -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.TensorMetric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open scoped NNReal Manifold ContDiff Topology InnerProductSpace
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Native normalized scalar and forcing belong to the same canonical vector row. -/
def nativeCanonicalScalarSpacetimeContract {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∀ (ξ : V.val → ℝ) (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ), HasCompactSupport ξ →
    ∃ (B : ℝ) (hB : 0 ≤ B)
      (hb : ∀ x, Real.sqrt (qV.inner x (gradFun qV ξ x) (gradFun qV ξ x)) ≤ B),
    ∃ X : compactlySupportedSmoothTangentSections (I := I) (M := V.val),
      (∀ x, X.val x = gradFun qV ξ x) ∧
    ∃ F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT,
    ∃ Γ : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := V.val),
      (∀ r x, (Γ r).val x = Pro.MovingMass.vecCoefficient (g (c - r)) qV x (X.val x)) ∧
    ∃ (χ : M → ℝ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ), HasCompactSupport χ ∧
      tsupport χ ⊆ (V.val : Set M) ∧
      (∀ x ∈ tsupport X.val, ∀ᶠ y in 𝓝 x, χ (y : M) = 1) ∧
    ∃ (Aχ : ℝ) (hAχ : 0 ≤ Aχ) (haχ : ∀ x, |χ x| ≤ Aχ),
    ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
    ∃ v : timeL2 (TensorH1Compl qV 0 0) T,
    ∃ Y : timeL2 (TensorH1Compl qV 1 0) T,
    ∃ f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I V.val qV)) T,
      (‖v‖ ^ 2 + ‖Y‖ ^ 2 + ‖f‖ ^ 2 ≤ N) ∧
      ((fun r => TensorH1ComplToTensorL2 qV 1 0 (Y r)) =ᵐ[timeMeasure T]
        fun r => vectorL2Mul qV (fun x : V.val => χ x)
          (hχ.comp contMDiff_subtype_val) Aχ hAχ (fun x => haχ x)
            (hc.choose V Z (pt r))) ∧
      (∀ᵐ r ∂timeMeasure T,
        (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val qV]
          fun x => riemannianVolumeDensity (g (pr r)) qV x *
            vectorL2GradientContraction qV ξ hξ B hB hb (hc.choose V Z (pt r)) x) ∧
        (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val (g (pr r))]
          fun x => riemannianVolumeDensity (g (pr r)) qV x *
            vectorL2GradientContraction qV ξ hξ B hB hb (hc.choose V Z (pt r)) x)) ∧
      (∀ᵐ r ∂timeMeasure T,
        let A := (vector_adjoint_compact_generator (g (pr r))
          (F.ricciBound (pr r) (pr r).property)
          (F.scalarBound (pr r) (pr r).property) (Γ (pt r))).choose
        let Force := (compact_vector_first_order_forcing
          (g (pr r)) (Γ (pt r)) A).choose_spec.2.choose
        let Ht := vectorH1MetricEquiv qV (g (pr r))
          (F.metricBound (pr r) (pr r).property) (F.connectionBound (pr r) (pr r).property)
        (f r =ᵐ[riemannianVolumeMeasure I V.val qV] Force (Ht (Y r))) ∧
        (f r =ᵐ[riemannianVolumeMeasure I V.val (g (pr r))] Force (Ht (Y r)))) ∧
      ∀ (J : Set ℝ), IsOpen J → ∀ φ : ℝ × V.val → ℝ,
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ φ (J ×ˢ (univ : Set V.val)) →
        ∀ K : Set V.val, IsCompact K →
          (∀ r ∈ J, tsupport (fun x => φ (r, x)) ⊆ K) → Icc (0 : ℝ) T ⊆ J →
          (∀ x, φ (0, x) = 0) → (∀ x, φ (T, x) = 0) →
          let R := fun r : ℝ =>
            (∫ x, scalarH1ToL2 qV (v r) x * deriv (fun s => φ (s, x)) (pt r)
              ∂riemannianVolumeMeasure I V.val (g (pr r))) +
            (∫ x, scalarH1ToL2 qV (v r) x *
              Geometry.Operator.laplacian (Geometry.Connection.LeviCivita (g (pr r)))
                (g (pr r)) (fun y => φ (pt r, y)) x
              ∂riemannianVolumeMeasure I V.val (g (pr r))) +
            (∫ x, f r x * φ (pt r, x) ∂riemannianVolumeMeasure I V.val (g (pr r)))
          IntervalIntegrable R volume 0 T ∧ ∫ r in (0 : ℝ)..T, R r = 0

open private scalarLpMul mul_memLp from RicciFlow.Analysis.Sobolev.ScalarH1Multiplier in
private lemma normalized_cutoff_component
    (q : SmoothRiemannianMetric I M) (φ χ : M → ℝ)
    (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (B A : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (ha : ∀ x, |χ x| ≤ A) (hone : ∀ x ∈ tsupport φ, χ x = 1)
    (v : TensorL2 1 0 q) :
    (fun x => χ x * vectorL2GradientContraction q φ hφ B hB hb v x) =ᵐ[
      riemannianVolumeMeasure I M q] vectorL2GradientContraction q φ hφ B hB hb v := by
  let L := vectorL2GradientContraction q φ hφ B hB hb
  let P := scalarLpMul q χ hχ A ha
  have he : P (L v) = L v := by
    refine (denseRange_compactTangentTensorL2 q).induction_on v
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro U
    apply Lp.ext
    have hp : P (L (compactTangentTensorEquiv q U : TensorL2 1 0 q)) =ᵐ[
        riemannianVolumeMeasure I M q]
        fun x => χ x * L (compactTangentTensorEquiv q U : TensorL2 1 0 q) x :=
      (mul_memLp q χ hχ A ha (Lp.memLp _)).coeFn_toLp
    have hl : L (compactTangentTensorEquiv q U : TensorL2 1 0 q) =ᵐ[riemannianVolumeMeasure I M q]
        fun x => q.inner x (gradFun q φ x) (U.val x) := by
      rw [show L = vectorL2GradientContraction q φ hφ B hB hb from rfl,
        vectorL2GradientContraction_core]
      exact (memLp_compactTangent_contraction q φ hφ U).coeFn_toLp
    filter_upwards [hp, hl] with x hpx hlx
    rw [hpx, hlx]
    by_cases hx : x ∈ tsupport φ
    · rw [hone x hx, one_mul]
    · have hz : gradFun q φ x = 0 := by
        by_contra hn
        exact hx (support_gradFun_subset q φ hn)
      simp only [hz, map_zero, zero_apply, mul_zero]
  have hp : P (L v) =ᵐ[riemannianVolumeMeasure I M q] fun x => χ x * L v x :=
    (mul_memLp q χ hχ A ha (Lp.memLp _)).coeFn_toLp
  rw [he] at hp
  exact hp.symm

private lemma normalized_component_family (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M) (D : RealTimeInterval)
    (hg : MetricFamilySmoothOn D g) {c T Cmetric : ℝ} (hT : 0 < T)
    (hJD : Icc (c - T) c ⊆ D.regular)
    (hmetric : ∀ t ∈ Icc (c - T) c, MetricUniformEquivalentOn (univ : Set M) q (g t) Cmetric)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hcφ : HasCompactSupport φ)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    {Test : Type*} (J : Test → ℝ → TensorL2 1 0 q) (M₀ : ℝ) (hM₀ : 0 ≤ M₀)
    (hu : ∀ Z : Test, ∃! u : timeL2 (TensorH1Compl q 0 0) T,
      ((fun r => scalarH1ToL2 q (u r)) =ᵐ[timeMeasure T]
        fun r => vectorL2GradientContraction q φ hφ B hB hb (J Z r)) ∧ ‖u‖ ^ 2 ≤ M₀) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
      ∃! v : timeL2 (TensorH1Compl q 0 0) T,
        ‖v‖ ^ 2 ≤ N ∧ ∀ᵐ r ∂timeMeasure T,
          (scalarH1ToL2 q (v r) =ᵐ[riemannianVolumeMeasure I M q]
            fun x => riemannianVolumeDensity (g (c - projIcc 0 T hT.le r)) q x *
              vectorL2GradientContraction q φ hφ B hB hb (J Z r) x) ∧
          (scalarH1ToL2 q (v r) =ᵐ[riemannianVolumeMeasure I M
              (g (c - projIcc 0 T hT.le r))]
            fun x => riemannianVolumeDensity (g (c - projIcc 0 T hT.le r)) q x *
              vectorL2GradientContraction q φ hφ B hB hb (J Z r) x) := by
  let pt := projIcc 0 T hT.le
  obtain ⟨χ, hχ, hχc, _hχs, hχrange, hχnear⟩ :=
    DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
      (I := I) hcφ isOpen_univ (subset_univ _)
  have hone (x : M) (hx : x ∈ tsupport φ) : χ x = 1 :=
    ((eventually_nhdsSet_iff_forall.mp hχnear) x hx).self_of_nhds
  have haχ (x : M) : |χ x| ≤ 1 := by
    rw [abs_of_nonneg (hχrange x).1]
    exact (hχrange x).2
  obtain ⟨A, C, hA, hC, hs, ha, hbW, _hW, _hN, htime⟩ :=
    scalar_inverse_density_weight.{0, _, _, _} q g D hg χ hχ hχc (c - T) c hJD
  let N := Real.sqrt (2 * (A ^ 2 + C ^ 2))
  let pr := fun r : ℝ => (⟨c - pt r, sub_le_sub_left (pt r).2.2 c,
    sub_le_self c (pt r).2.1⟩ : Icc (c - T) c)
  have hm : Measurable pr :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)).subtype_mk
      _).measurable
  refine ⟨N ^ 2 * M₀, mul_nonneg (sq_nonneg _) hM₀, ?_⟩
  intro Z
  obtain ⟨u, hus, _⟩ := hu Z
  obtain ⟨v, hvs, _⟩ := htime (timeMeasure T) pr hm u
  have hvnorm : ‖v‖ ^ 2 ≤ N ^ 2 * M₀ := by
    calc
      ‖v‖ ^ 2 ≤ (N * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hvs.2.1 2
      _ = N ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ _
      _ ≤ N ^ 2 * M₀ := mul_le_mul_of_nonneg_left hus.2 (sq_nonneg _)
  have hvref : ∀ᵐ r ∂timeMeasure T,
      scalarH1ToL2 q (v r) =ᵐ[riemannianVolumeMeasure I M q]
        fun x => riemannianVolumeDensity (g (pr r)) q x *
          vectorL2GradientContraction q φ hφ B hB hb (J Z r) x := by
    filter_upwards [hvs.2.2, hus.1] with r hr hur
    have hcut := normalized_cutoff_component q φ χ hφ hχ B 1 hB hb haχ hone
      (J Z r)
    rw [hur] at hr
    filter_upwards [hr, hcut] with x hx hcx
    rw [hx]
    calc
      χ x * riemannianVolumeDensity (g (pr r)) q x *
          vectorL2GradientContraction q φ hφ B hB hb (J Z r) x =
        riemannianVolumeDensity (g (pr r)) q x * (χ x *
          vectorL2GradientContraction q φ hφ B hB hb (J Z r) x) := by ring
      _ = _ := by rw [hcx]
  refine ⟨v, ⟨hvnorm, ?_⟩, ?_⟩
  · filter_upwards [hvref] with r hr
    refine ⟨hr, ?_⟩
    apply (Measure.absolutelyContinuous_of_le_smul
      (volumeMeasure_le q (g (pr r)) (lt_of_lt_of_le zero_lt_one
        (hmetric (pr r) (pr r).property).1)
          (fun x w => ((hmetric (pr r) (pr r).property).2 x (mem_univ x) w).2))).ae_eq
    exact hr
  · intro v' hv'
    apply Lp.ext
    filter_upwards [hv'.2, hvref] with r hr hvr
    apply scalarH1ToL2_injective q
    exact Lp.ext (hr.1.trans hvr.symm)

open private contraction_core from RicciFlow.Analysis.Sobolev.VectorInverseMassContraction
open private contraction_cutoff from
  RicciFlow.Geometry.Flow.RicciFlow.NativeCanonicalVectorScalarH1

private lemma gradient_contraction_eq (q : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hX : ∀ x, X.val x = gradFun q φ x) (a : TensorL2 1 0 q) :
    (compact_tensor_l2_contraction q 1 0 (compactTangentTensorEquiv q X)).2.choose a =
      vectorL2GradientContraction q φ hφ B hB hb a := by
  refine (denseRange_compactTangentTensorL2 q).induction_on a
    (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro U
  apply Lp.ext
  have he := (memLp_compactTangent_contraction q φ hφ U).coeFn_toLp
  rw [← vectorL2GradientContraction_core q φ hφ B hB hb U] at he
  filter_upwards [contraction_core q X U, he] with x hx he
  rw [hx, he, hX x]

private lemma normalized_h1_contraction (q h : SmoothRiemannianMetric I M) {C K : ℝ}
    (hb : MetricUniformEquivalentOn (univ : Set M) q h C)
    (hconn : VectorConnectionBound q h K)
    (φ χ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (B A : ℝ) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hgrad : ∀ x, Real.sqrt (q.inner x (gradFun q φ x) (gradFun q φ x)) ≤ B)
    (ha : ∀ x, |χ x| ≤ A) (hone : ∀ x ∈ tsupport φ, χ x = 1)
    (X Γ : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hX : ∀ x, X.val x = gradFun q φ x)
    (hΓ : ∀ x, Γ.val x = Pro.MovingMass.vecCoefficient h q x (X.val x))
    (a : TensorL2 1 0 q) (Y : TensorH1Compl q 1 0) (v : TensorH1Compl q 0 0)
    (hY : TensorH1ComplToTensorL2 q 1 0 Y = vectorL2Mul q χ hχ A hA ha a)
    (hv : scalarH1ToL2 q v =ᵐ[riemannianVolumeMeasure I M h]
      fun x => riemannianVolumeDensity h q x *
        vectorL2GradientContraction q φ hφ B hB hgrad a x) :
    (compact_tensor_l2_contraction h 1 0 (compactTangentTensorEquiv h Γ)).2.choose
      (TensorH1ComplToTensorL2 h 1 0 (vectorH1MetricEquiv q h hb hconn Y)) =
      scalarH1ToL2 h (scalarH1MetricEquiv q h hb v) := by
  have hp := congrArg (fun L : TensorH1Compl q 1 0 →L[ℝ] TensorL2 1 0 h => L Y)
    (vectorH1MetricEquiv_toL2 q h hb hconn)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at hp
  rw [hp]
  apply Lp.ext
  have hc := (vector_inverse_mass_contraction q h hb X Γ hΓ
    (TensorH1ComplToTensorL2 q 1 0 Y)).1
  have hg := gradient_contraction_eq q φ hφ B hB hgrad X hX
    (TensorH1ComplToTensorL2 q 1 0 Y)
  have hcut := contraction_cutoff q φ χ hφ hχ B A hB hA hgrad ha hone a
  have hga := hg.trans ((congrArg (vectorL2GradientContraction q φ hφ B hB hgrad) hY).trans hcut)
  rw [hga] at hc
  exact hc.trans (((scalarH1MetricEquiv_ae q h hb v).2).trans hv).symm


open private contraction_scalar_pair tensor_scalar_core from
  RicciFlow.Analysis.Sobolev.CompactVectorFirstOrderForcing

private lemma normalized_reference_pair (q h : SmoothRiemannianMetric I M) {C : ℝ}
    (heq : MetricUniformEquivalentOn (univ : Set M) q h C)
    (ξ : M → ℝ) (hξ : ContMDiff I 𝓘(ℝ) ∞ ξ)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ x, Real.sqrt (q.inner x (gradFun q ξ x) (gradFun q ξ x)) ≤ B)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hX : ∀ x, X.val x = gradFun q ξ x) (a : TensorL2 1 0 q)
    (v : M → ℝ)
    (hv : v =ᵐ[riemannianVolumeMeasure I M h]
      fun x => riemannianVolumeDensity h q x * vectorL2GradientContraction q ξ hξ B hB hb a x)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hcφ : HasCompactSupport φ) :
    ⟪a, compactVectorToL2 q (compactTangentMul φ hφ X)⟫_ℝ =
      ∫ x, v x * φ x ∂riemannianVolumeMeasure I M h := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M q) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts q
  have hφL : MemLp φ 2 (riemannianVolumeMeasure I M q) :=
    hφ.continuous.memLp_of_hasCompactSupport hcφ
  have hp := contraction_scalar_pair q 1 0 (compactTangentTensorEquiv q X) φ hφ hφL a
  rw [tensor_scalar_core] at hp
  change ⟪(compact_tensor_l2_contraction q 1 0 (compactTangentTensorEquiv q X)).2.choose a,
    hφL.toLp φ⟫_ℝ = _ at hp
  rw [gradient_contraction_eq q ξ hξ B hB hb X hX a] at hp
  change ⟪a, (compactTangentTensorEquiv q (compactTangentMul φ hφ X) :
    TensorL2 1 0 q)⟫_ℝ = _
  rw [← hp, L2.inner_def,
    integral_riemannianVolumeMeasure_eq_integral_volumeDensity_smul h q]
  apply integral_congr_ae
  have hac : (riemannianVolumeMeasure I M h).AbsolutelyContinuous
      (riemannianVolumeMeasure I M q) :=
    Measure.absolutelyContinuous_of_le_smul
      (volumeMeasure_le q h (lt_of_lt_of_le zero_lt_one heq.1)
        (fun x w => (heq.2 x (mem_univ x) w).2))
  filter_upwards [hv, hac.ae_eq hφL.coeFn_toLp] with x hx hφx
  rw [hx, hφx, Real.inner_apply]
  change _ * (_ * _) = (_ * _) * _
  ring

omit [I.Boundaryless] in
private lemma scalar_pair_of_ae (h : SmoothRiemannianMetric I M)
    (a : Lp ℝ 2 (riemannianVolumeMeasure I M h)) (v φ : M → ℝ)
    (hv : a =ᵐ[riemannianVolumeMeasure I M h] v)
    (hφ : MemLp φ 2 (riemannianVolumeMeasure I M h)) :
    ⟪a, hφ.toLp φ⟫_ℝ = ∫ x, v x * φ x ∂riemannianVolumeMeasure I M h := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv, hφ.coeFn_toLp] with x hx hφx
  rw [hx, hφx, Real.inner_apply, mul_comm]

omit [SigmaCompactSpace M] in
private lemma time_derivative_compact (J : Set ℝ) (hJ : IsOpen J)
    (φ : ℝ × M → ℝ) (K : Set M) (hK : IsCompact K)
    (hs : ∀ t ∈ J, tsupport (fun x => φ (t, x)) ⊆ K)
    (t : ℝ) (ht : t ∈ J) : HasCompactSupport (fun x => deriv (fun r => φ (r, x)) t) := by
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  by_contra hxK
  have he : (fun r => φ (r, x)) =ᶠ[𝓝 t] (fun _ => (0 : ℝ)) := by
    filter_upwards [hJ.mem_nhds ht] with r hr
    exact image_eq_zero_of_notMem_tsupport (f := fun y => φ (r, y))
      (fun h => hxK (hs r hr h))
  exact hx (he.deriv_eq.trans (deriv_const t (0 : ℝ)))

private lemma forcing_time_realization (q : SmoothRiemannianMetric I M)
    (g : ℝ → SmoothRiemannianMetric I M)
    (Γ A : ℝ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    {J : Set ℝ} {C B T : ℝ}
    (hb : ∀ t ∈ J, MetricUniformEquivalentOn (univ : Set M) q (g t) C)
    (hconn : ∀ t ∈ J, VectorConnectionBound q (g t) B)
    (hf : movingVectorFirstOrderForcingContract.{0, _, _, _} q g Γ A hb hconn)
    (p : ℝ → J) (hp : Measurable p) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ Y : timeL2 (TensorH1Compl q 1 0) T,
      ∃ f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T,
        ‖f‖ ^ 2 ≤ L ^ 2 * ‖Y‖ ^ 2 ∧
        ∀ᵐ r ∂timeMeasure T,
          let Force := (compact_vector_first_order_forcing (g (p r))
            (Γ (p r)) (A (p r))).choose_spec.2.choose
          let Ht := vectorH1MetricEquiv q (g (p r)) (hb (p r) (p r).property)
            (hconn (p r) (p r).property)
          (f r =ᵐ[riemannianVolumeMeasure I M q] Force (Ht (Y r))) ∧
          (f r =ᵐ[riemannianVolumeMeasure I M (g (p r))] Force (Ht (Y r))) := by
  obtain ⟨L, hL, _hLb, htime⟩ := hf.2.2
  refine ⟨L, hL, ?_⟩
  intro Y
  obtain ⟨hRY, G, hG, _⟩ := htime (timeMeasure T) p hp Y (Lp.memLp Y)
  let R := fun r => vectorMetricFamilyFirstOrderForcing q g Γ A hb hconn (p r) (Y r)
  let f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I M q)) T := hRY.toLp R
  have hi : (∫ r, ‖Y r‖ ^ 2 ∂timeMeasure T) = ‖Y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  have hfi : ‖f‖ ^ 2 = ∫ r, ‖R r‖ ^ 2 ∂timeMeasure T := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hRY.coeFn_toLp] with r hr
    rw [hr, real_inner_self_eq_norm_sq]
  refine ⟨f, ?_, ?_⟩
  · rw [hfi, ← hG.2.2.1]
    exact hG.2.2.2.trans (by rw [hi])
  · filter_upwards [hRY.coeFn_toLp] with r hr
    rw [hr]
    exact hf.2.1 (p r) (Y r)

/-- The density-normalized compact component belongs to native scalar time L2-H1. -/
private def normalizedComponentApplication {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (k : ℝ → C^∞⟮I, M; ℝ⟯)
    {c T : ℝ} (hT : 0 < T)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT) : Prop :=
  let q := S.family.metric c
  let O := {V : TopologicalSpace.Opens M // IsCompact (closure (V : Set M))}
  let : ∀ V : O, SigmaCompactSpace V.val := fun V => isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I V.val.isOpen)
  let Test := {Z : (∀ x : M, TangentSpace I x) //
    @Measurable M (TangentBundle I M) (borel M) (borel (TangentBundle I M))
      (fun x => (⟨x, Z x⟩ : TangentBundle I M)) ∧
    ∀ᵐ x ∂riemannianVolumeMeasure I M q, q.inner x (Z x) (Z x) ≤ 1}
  let hc : nativeCanonicalVectorRowLimitContract (c := c) S k hT := ht.choose.choose
  let pt := projIcc 0 T hT.le
  ∀ V : O,
    let qV := q.restrictOpen V.val
    let g := fun r => (S.family.metric r).restrictOpen V.val
    ∀ (φ : V.val → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ), HasCompactSupport φ →
      ∃ (B : ℝ) (hB : 0 ≤ B)
        (hb : ∀ x, Real.sqrt (qV.inner x (gradFun qV φ x) (gradFun qV φ x)) ≤ B),
      ∃ N : ℝ, 0 ≤ N ∧ ∀ Z : Test,
        let u := fun r => vectorL2GradientContraction qV φ hφ B hB hb
          (hc.choose V Z (pt r))
        ∃! v : timeL2 (TensorH1Compl qV 0 0) T,
          ‖v‖ ^ 2 ≤ N ∧
          ∀ᵐ r ∂timeMeasure T,
            (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val qV]
              fun x => riemannianVolumeDensity (g (c - pt r)) qV x * u r x) ∧
            (scalarH1ToL2 qV (v r) =ᵐ[riemannianVolumeMeasure I V.val (g (c - pt r))]
              fun x => riemannianVolumeDensity (g (c - pt r)) qV x * u r x)

set_option maxHeartbeats 4800000 in
-- Reused checked normalization proof; retained default and local1200000 failures
-- in scalar-inverse-density-weight and the current assembly diagnostics.
private theorem normalization_on_canonical_row {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht) :
    normalizedComponentApplication S k hT ht := by
  classical
  unfold normalizedComponentApplication
  intro q O _σO Test hc pt V qV g φ hφ hcφ
  obtain ⟨B, hB, hb, M₀, hM₀, hu⟩ :=
    native_canonical_vector_scalar_h1 S k c T hT ht hw V φ hφ hcφ
  obtain ⟨F, _b, _hb, _⟩ := hw V
  have hg := (isSolutionOn_restrictOpen S hS V.val).smoothMetric
  have hJD : Icc (c - T) c ⊆ D.regular := by
    intro t ht
    have hmem : c - t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [sub_sub_cancel] using hreg (c - t) hmem
  refine ⟨B, hB, hb, ?_⟩
  exact normalized_component_family qV g D hg hT hJD F.metricBound φ hφ hcφ B hB hb
    (fun Z r => hc.choose V Z (pt r)) M₀ hM₀ hu

open private coreOfCompactField from RicciFlow.Analysis.Sobolev.VectorInverseMassTimeTest
open private generator generator_value from RicciFlow.Analysis.Sobolev.VectorAdjointCompactGenerator

set_option maxHeartbeats 4800000 in
-- Retained completed default and local1200000 exhaustions normalizing canonical witnesses.
/-- The same canonical row satisfies scalar spacetime testing with actual physical forcing. -/
theorem native_canonical_scalar_spacetime {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (k : ℝ → C^∞⟮I, M; ℝ⟯) {c T : ℝ} (hT : 0 < T)
    (hreg : ∀ t ∈ Icc (0 : ℝ) T, c - t ∈ D.regular)
    (ht : nativeCanonicalVectorTimeLimitContract (c := c) S k hT)
    (hw : nativeCanonicalVectorWeakEquationContract S k hT ht)
    (hsp : nativeCanonicalVectorSpacetimeEquationContract S k hT ht hw) :
    nativeCanonicalScalarSpacetimeContract S k hT ht := by
  unfold nativeCanonicalScalarSpacetimeContract
  intro q O _σO Test hc pt pr V qV g ξ hξ hcξ
  let F : NativeSlabEvolution (c := c) (solutionOnRestrictOpen S V.val) hT := (hw V).choose
  have hg := (isSolutionOn_restrictOpen S hS V.val).smoothMetric
  have hJD : Icc (c - T) c ⊆ D.regular := by
    intro t ht
    have hm : c - t ∈ Icc (0 : ℝ) T := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [sub_sub_cancel] using hreg (c - t) hm
  have hn := normalization_on_canonical_row S hS k hT hreg ht hw V ξ hξ hcξ
  let B := hn.choose
  have hB := hn.choose_spec.choose
  have hb := hn.choose_spec.choose_spec.choose
  let Nv := hn.choose_spec.choose_spec.choose_spec.choose
  have hNv := hn.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hvdata := hn.choose_spec.choose_spec.choose_spec.choose_spec.2
  have hgradc : HasCompactSupport (gradFun qV ξ) :=
    hcξ.of_isClosed_subset isClosed_closure
      (closure_minimal (support_gradFun_subset qV ξ) isClosed_closure)
  let X := coreOfCompactField (gradFun qV ξ) (gradG qV ⟨ξ, hξ⟩).contMDiff hgradc
  have hX (x : V.val) : X.val x = gradFun qV ξ x := rfl
  have hXs : tsupport X.val ⊆ tsupport ξ :=
    closure_minimal (support_gradFun_subset qV ξ) isClosed_closure
  let K : Set M := Subtype.val '' tsupport ξ
  have hK : IsCompact K := hcξ.image continuous_subtype_val
  have hKV : K ⊆ (V.val : Set M) := by
    rintro x ⟨y, _hy, rfl⟩
    exact y.property
  have hcut := DifferentialGeometry.Topology.exists_contMDiff_cutoff_of_isCompact
    (I := I) hK V.val.isOpen hKV
  let χ := hcut.choose
  have hχ := hcut.choose_spec.1
  have hcχ := hcut.choose_spec.2.1
  have hsχ := hcut.choose_spec.2.2.1
  have hχnear := hcut.choose_spec.2.2.2.2
  have hχone (x : V.val) (hx : x ∈ tsupport ξ) : χ x = 1 :=
    ((eventually_nhdsSet_iff_forall.mp hχnear) x ⟨x, hx, rfl⟩).self_of_nhds
  have houter := hsp V χ hχ hcχ hsχ
  rcases houter with ⟨ψ, hψdata⟩
  rcases hψdata with ⟨hψ, hψdata₂⟩
  rcases hψdata₂ with ⟨hcψ, hψdata₃⟩
  rcases hψdata₃ with ⟨hsψ, hψdata₄⟩
  have hψnear := hψdata₄.1
  have hΓdata := hψdata₄.2 X (fun x hx => hχone x (hXs hx))
  rcases hΓdata with ⟨Γ, hΓspec⟩
  have hΓ := hΓspec.1
  have htests := hΓspec.2.2
  have hψnearξ (x : V.val) (hx : x ∈ tsupport ξ) : ∀ᶠ y in 𝓝 x, ψ (y : M) = 1 := by
    have hxχ : (x : M) ∈ tsupport χ := subset_closure (by
      change χ x ≠ 0
      rw [hχone x hx]
      exact one_ne_zero)
    exact hψnear (x : M) hxχ
  have hψone (x : V.val) (hx : x ∈ tsupport ξ) : ψ x = 1 :=
    (hψnearξ x hx).self_of_nhds
  let Hψ := (hw V).choose_spec.choose_spec.2 ψ hψ hcψ hsψ
  let Aψ := Hψ.choose
  have hAψ := Hψ.choose_spec.choose
  have haψ := Hψ.choose_spec.choose_spec.choose
  let My := Hψ.choose_spec.choose_spec.choose_spec.choose
  have hMy := Hψ.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hYdata := Hψ.choose_spec.choose_spec.choose_spec.choose_spec.2
  let Γp := fun t => Γ (c - t)
  let G := fun t => generator (g t) (Γp t)
  have hΓp (t : ℝ) (x : V.val) : (Γp t).val x =
      Pro.MovingMass.vecCoefficient (g t) qV x (X.val x) := by
    simpa only [Γp, sub_sub_cancel] using hΓ (c - t) x
  have hforce := inverse_mass_generator_forcing.{0, _, _, _} qV g D hg X Γp G hΓp
    (fun t x => generator_value (g t) (Γp t) x) (Icc (c - T) c) isCompact_Icc hJD
    _ _ F.metricBound F.connectionBound
  have hm : Measurable pr :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)).subtype_mk
      _).measurable
  have hftime := forcing_time_realization qV g Γp G
    F.metricBound F.connectionBound hforce pr hm (T := T)
  let L := hftime.choose
  have hfdata := hftime.choose_spec.2
  have hΓpr (r : ℝ) : Γp (pr r) = Γ (pt r) := by
    change Γ (c - (c - pt r)) = Γ (pt r)
    rw [sub_sub_cancel]
  have hGpr (r : ℝ) : G (pr r) = (vector_adjoint_compact_generator (g (pr r))
      (F.ricciBound (pr r) (pr r).property)
      (F.scalarBound (pr r) (pr r).property) (Γ (pt r))).choose := by
    ext x
    rw [show (G (pr r)).val x = _ from generator_value (g (pr r)) (Γp (pr r)) x,
      hΓpr]
    exact ((vector_adjoint_compact_generator (g (pr r))
      (F.ricciBound (pr r) (pr r).property)
      (F.scalarBound (pr r) (pr r).property) (Γ (pt r))).choose_spec.1.1 x).symm
  refine ⟨B, hB, hb, X, hX, F, Γ, hΓ, ψ, hψ, hcψ, hsψ,
    (fun x hx => hψnearξ x (hXs hx)), Aψ, hAψ, haψ,
    Nv + My + L ^ 2 * My, add_nonneg (add_nonneg hNv hMy) (mul_nonneg (sq_nonneg _) hMy), ?_⟩
  intro Z
  let v : timeL2 (TensorH1Compl qV 0 0) T := (hvdata Z).choose
  have hv := (hvdata Z).choose_spec.1
  let Y : timeL2 (TensorH1Compl qV 1 0) T := (hYdata Z).choose
  have hY := (hYdata Z).choose_spec.1
  have hfd := hfdata Y
  let f : timeL2 (Lp ℝ 2 (riemannianVolumeMeasure I V.val qV)) T := hfd.choose
  have hfn := hfd.choose_spec.1
  have hfs := hfd.choose_spec.2
  have hfs' : ∀ᵐ r ∂timeMeasure T,
      let A := (vector_adjoint_compact_generator (g (pr r))
        (F.ricciBound (pr r) (pr r).property)
        (F.scalarBound (pr r) (pr r).property) (Γ (pt r))).choose
      let Force := (compact_vector_first_order_forcing (g (pr r))
        (Γ (pt r)) A).choose_spec.2.choose
      let Ht := vectorH1MetricEquiv qV (g (pr r))
        (F.metricBound (pr r) (pr r).property) (F.connectionBound (pr r) (pr r).property)
      (f r =ᵐ[riemannianVolumeMeasure I V.val qV] Force (Ht (Y r))) ∧
      (f r =ᵐ[riemannianVolumeMeasure I V.val (g (pr r))] Force (Ht (Y r))) := by
    filter_upwards [hfs] with r hr
    simpa only [hΓpr r, hGpr r] using hr
  refine ⟨v, Y, f, ?_, hY.1, hv.2, hfs', ?_⟩
  · exact add_le_add (add_le_add hv.1 hY.2.1)
      (hfn.trans (mul_le_mul_of_nonneg_left hY.2.1 (sq_nonneg _)))
  · intro J hJ φ hφ Kφ hKφ hsφ hTJ hφ0 hφT R
    have htest := htests J hJ φ hφ Kφ hKφ hsφ hTJ
    rcases htest with ⟨hs, htest₁⟩
    rcases htest₁ with ⟨hd, htest₂⟩
    rcases htest₂ with ⟨hφL, htest₃⟩
    rcases htest₃ with ⟨hΔL, htest₄⟩
    have hZ := htest₄ Z
    let Ht := fun r => vectorH1MetricEquiv qV (g (pr r))
      (F.metricBound (pr r) (pr r).property) (F.connectionBound (pr r) (pr r).property)
    let A := fun r => (vector_adjoint_compact_generator (g (pr r))
      (F.ricciBound (pr r) (pr r).property)
      (F.scalarBound (pr r) (pr r).property) (Γ (pt r))).choose
    let LΓ := fun r => (compact_tensor_l2_contraction (g (pr r)) 1 0
      (compactTangentTensorEquiv (g (pr r)) (Γ (pt r)))).2.choose
    let Force := fun r => (compact_vector_first_order_forcing (g (pr r))
      (Γ (pt r)) (A r)).choose_spec.2.choose
    let Rv := fun r : ℝ =>
      ⟪hc.choose V Z (pt r), compactVectorToL2 qV
        (compactTangentMul (fun x => deriv (fun s => φ (s, x)) (pt r)) (hd (pt r)) X)⟫_ℝ +
      ⟪LΓ r (TensorH1ComplToTensorL2 (g (pr r)) 1 0 (Ht r (Y r))),
        (hΔL (pt r)).toLp (laplacian (Geometry.Connection.LeviCivita (g (pr r)))
          (g (pr r)) (fun x => φ (pt r, x)))⟫_ℝ +
      ⟪Force r (Ht r (Y r)), (hφL (pt r)).toLp (fun x => φ (pt r, x))⟫_ℝ
    have he : Rv =ᵐ[timeMeasure T] R := by
      filter_upwards [hv.2, hY.1, hfs'] with r hvr hyr hfr
      dsimp only [Rv, R]
      apply congrArg₂ (· + ·)
      · apply congrArg₂ (· + ·)
        · exact normalized_reference_pair qV (g (pr r)) (F.metricBound (pr r) (pr r).property)
            ξ hξ B hB hb X hX (hc.choose V Z (pt r)) (scalarH1ToL2 qV (v r)) hvr.2
            (fun x => deriv (fun s => φ (s, x)) (pt r)) (hd (pt r))
            (time_derivative_compact J hJ φ Kφ hKφ hsφ (pt r) (hTJ (pt r).property))
        · have hc := normalized_h1_contraction qV (g (pr r))
            (F.metricBound (pr r) (pr r).property) (F.connectionBound (pr r) (pr r).property)
            ξ (fun x : V.val => ψ x) hξ (hψ.comp contMDiff_subtype_val)
            B Aψ hB hAψ hb (fun x => haψ x) hψone X (Γ (pt r)) hX (hΓ (pt r))
            (hc.choose V Z (pt r)) (Y r) (v r) hyr hvr.2
          change ⟪LΓ r _, _⟫_ℝ = _
          rw [hc]
          exact scalar_pair_of_ae (g (pr r)) _ (scalarH1ToL2 qV (v r)) _
            (scalarH1MetricEquiv_ae qV (g (pr r)) (F.metricBound (pr r) (pr r).property) (v r)).2
            (hΔL (pt r))
      · exact scalar_pair_of_ae (g (pr r)) _ (f r) _ hfr.2.symm (hφL (pt r))
    have heI : Rv =ᵐ[volume.restrict (uIoc (0 : ℝ) T)] R :=
      he.filter_mono (ae_mono (Measure.restrict_mono
        (by simpa only [uIoc_of_le hT.le] using
          (Ioc_subset_Icc_self : Ioc (0 : ℝ) T ⊆ Icc 0 T)) le_rfl))
    have hz := hZ.1.choose_spec.1.2.2.2 ⟨0, le_rfl, hT.le⟩ ⟨T, hT.le, le_rfl⟩
    have hi : IntervalIntegrable Rv volume 0 T := hz.1
    have hzero : ∫ r in (0 : ℝ)..T, Rv r = 0 := hZ.2 hφ0 hφT
    exact ⟨hi.congr_ae heI,
      (intervalIntegral.integral_congr_ae_restrict heI).symm.trans hzero⟩

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
