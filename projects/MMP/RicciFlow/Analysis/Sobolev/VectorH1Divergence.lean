/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.VectorCoreDensity
import RicciFlow.Analysis.Sobolev.ScalarGlobalWeakGradient
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradientEnergy
import DifferentialGeometry.Geometry.Connection.DivergenceCovariantTrace

/-!
# Divergence and physical Green duality on native completions

The actual compact-vector divergence extends to the existing tensor H¹ space.
The physical scalar-gradient pairing extends to the existing tensor L² space.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian

private lemma fiber_cs {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (v w : V) :
    (D.inner v w) ^ 2 ≤ D.inner v v * D.inner w w := by
  let addV : AddCommGroup V := inferInstance
  let modV : Module ℝ V := inferInstance
  let : InnerProductSpace.Core ℝ V := D.toCore
  let : NormedAddCommGroup V :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ addV modV D.toCore
  let : AddCommGroup V := addV
  let : Module ℝ V := modV
  let : InnerProductSpace ℝ V := @InnerProductSpace.ofCore ℝ V _ _ _ D.toCore.toCore
  have h := real_inner_mul_inner_self_le v w
  simp only [MetricFiberData.toCore_inner D] at h
  simpa only [pow_two] using h

private lemma trace_sq_le {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (D : MetricFiberData V) (A : V →ₗ[ℝ] V) :
    (LinearMap.trace ℝ V A) ^ 2 ≤ (Module.finrank ℝ V : ℝ) *
      (MetricFiberData.hom D D).inner A A := by
  have hid : MetricFiberData.adjoint D D LinearMap.id = LinearMap.id := by
    ext v
    change D.flat.symm (D.flat v) = v
    exact D.flat.symm_apply_apply v
  have h := fiber_cs (MetricFiberData.hom D D) LinearMap.id A
  simpa only [MetricFiberData.hom_inner, hid, LinearMap.id_comp, LinearMap.trace_id] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Physical integration uses the native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The selected measurable structure is Borel. -/
private local instance : BorelSpace M := ⟨rfl⟩

omit [SigmaCompactSpace M] in
/-- The square of actual divergence is bounded by dimension times the physical
Levi-Civita Hom-metric energy density, also in dimension zero. -/
theorem divergence_sq_le_covariant_energy (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (divergenceG g X x) ^ 2 ≤ (Module.finrank ℝ E : ℝ) *
      (MetricFiberData.hom (tangentMetricData g x).metric
        (tangentMetricData g x).metric).inner
        ((LeviCivita g).toFun X x).toLinearMap
        ((LeviCivita g).toFun X x).toLinearMap := by
  rw [divergence_g_eq_leviCivita_divergence_of_isInteriorPoint g X
    (by rw [I.interior_eq_univ]; exact mem_univ x),
    ← LeviCivita_eq_leviCivitaConnectionOfMetric]
  exact trace_sq_le (tangentMetricData g x).metric ((LeviCivita g).toFun X x).toLinearMap

private abbrev CompactVector := compactlySupportedSmoothTangentSections (I := I) (M := M)

private def vectorLift (g : SmoothRiemannianMetric I M) :
    CompactVector (I := I) (M := M) →ₗ[ℝ] TensorH1Compl g 1 0 :=
  (smoothToTensorH1Compl g 1 0).toLinearMap.comp
    (vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
      compactlySupportedSmoothTangentSections_support)

private def vectorMass (g : SmoothRiemannianMetric I M) :
    CompactVector (I := I) (M := M) →ₗ[ℝ] TensorL2 1 0 g :=
  (SmoothCcTensor.toL2 (g := g) (r := 1) (s := 0)).toLinearMap.comp
    (compactTangentTensorEquiv g).toLinearMap

private lemma vectorLift_dense (g : SmoothRiemannianMetric I M) : DenseRange (vectorLift g) :=
  denseRange_compactTangentTensorH1 g

omit [I.Boundaryless] in
private lemma vectorMass_dense (g : SmoothRiemannianMetric I M) : DenseRange (vectorMass g) :=
  denseRange_compactTangentTensorL2 g

private lemma vector_mass_lift (g : SmoothRiemannianMetric I M)
    (X : CompactVector (I := I) (M := M)) :
    TensorH1ComplToTensorL2 g 1 0 (vectorLift g X) = vectorMass g X :=
  TensorH1ComplToTensorL2_vectorCoreToTensorH1 g _ _ X

private lemma divergence_memLp (g : SmoothRiemannianMetric I M)
    (X : CompactVector (I := I) (M := M)) :
    MemLp (divergenceG g X.val) 2 (riemannianVolumeMeasure I M g) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  exact (divergence_g_contMDiff g X.val).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_divergence_g g X.property)

private def divergenceLin (g : SmoothRiemannianMetric I M) :
    CompactVector (I := I) (M := M) →ₗ[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) where
  toFun X := (divergence_memLp g X).toLp (divergenceG g X.val)
  map_add' X Y := by
    apply Lp.ext
    filter_upwards [(divergence_memLp g (X + Y)).coeFn_toLp,
      (divergence_memLp g X).coeFn_toLp, (divergence_memLp g Y).coeFn_toLp,
      Lp.coeFn_add ((divergence_memLp g X).toLp _)
        ((divergence_memLp g Y).toLp _)] with x hxy hx hy hsum
    rw [hxy, hsum, Pi.add_apply, hx, hy]
    exact divergence_g_add g X.val Y.val x
  map_smul' c X := by
    apply Lp.ext
    filter_upwards [(divergence_memLp g (c • X)).coeFn_toLp,
      (divergence_memLp g X).coeFn_toLp,
      Lp.coeFn_smul c ((divergence_memLp g X).toLp _)] with x hcx hx hc
    simp only [RingHom.id_apply]
    rw [hcx, hc, Pi.smul_apply, hx]
    have h := divergence_g_smoothSmul g (fun _ => c) contMDiff_const X.val x
    have he : smoothSmul (fun _ => c) contMDiff_const X.val = (c • X).val := by
      ext y
      rfl
    have hz : tangentSectionAction X.val (fun _ => c) x = (0 : ℝ) := by
      unfold tangentSectionAction
      rw [mfderiv_const]
      rfl
    rw [he, hz, add_zero] at h
    exact h

private lemma raw_norm_sq {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {f : A → ℝ} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma divergence_core_bound (g : SmoothRiemannianMetric I M)
    (X : CompactVector (I := I) (M := M)) :
    ‖divergenceLin g X‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) *
      (‖vectorLift g X‖ ^ 2 - ‖vectorMass g X‖ ^ 2) := by
  let J := (compactlySupportedSmoothTangentSections I M).subtype
  let hJ := compactlySupportedSmoothTangentSections_support (I := I) (M := M)
  have h1 := inner_vectorCoreToTensorH1 g J hJ X X
  have h0 := inner_vectorCoreToTensor g J hJ X X
  rw [real_inner_self_eq_norm_sq] at h1 h0
  change ‖vectorLift g X‖ ^ 2 = _ at h1
  change ‖vectorMass g X‖ ^ 2 = _ at h0
  have hd := (divergence_memLp g X).integrable_sq
  have hc := integrable_vectorCore_covariant g J hJ X X
  have he := integral_mono hd (hc.const_mul (Module.finrank ℝ E : ℝ))
    (fun x => divergence_sq_le_covariant_energy g X.val x)
  rw [integral_const_mul] at he
  change ‖(divergence_memLp g X).toLp (divergenceG g X.val)‖ ^ 2 ≤ _
  rw [raw_norm_sq, h1, h0, add_sub_cancel_left]
  exact he

private lemma divergence_core_norm_bound (g : SmoothRiemannianMetric I M)
    (X : CompactVector (I := I) (M := M)) :
    ‖divergenceLin g X‖ ≤ Real.sqrt (Module.finrank ℝ E : ℝ) * ‖vectorLift g X‖ := by
  have h := divergence_core_bound g X
  have hn : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hn]
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hn)

/-- The continuous extension of actual positive-sign compact vector divergence
into scalar L² with respect to the physical Riemannian volume. -/
def vectorH1Divergence (g : SmoothRiemannianMetric I M) :
    TensorH1Compl g 1 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) :=
  (divergenceLin g).extendOfNorm (vectorLift g)

private lemma divergence_lift (g : SmoothRiemannianMetric I M)
    (X : CompactVector (I := I) (M := M)) :
    vectorH1Divergence g (vectorLift g X) = divergenceLin g X :=
  LinearMap.extendOfNorm_eq (vectorLift_dense g) ⟨_, divergence_core_norm_bound g⟩ X

/-- The canonical divergence retains its actual compact-core scalar L² class. -/
theorem vectorH1Divergence_core (g : SmoothRiemannianMetric I M)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    ∃ hX : MemLp (divergenceG g X.val) 2 (riemannianVolumeMeasure I M g),
      vectorH1Divergence g (smoothToTensorH1Compl g 1 0
        (vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
          compactlySupportedSmoothTangentSections_support X)) =
        hX.toLp (divergenceG g X.val) :=
  ⟨divergence_memLp g X, divergence_lift g X⟩

/-- Divergence is bounded by the physical first-derivative energy defect, with
exact dimensional constant and no extra mass term. -/
theorem vectorH1Divergence_energy_bound (g : SmoothRiemannianMetric I M)
    (A : TensorH1Compl g 1 0) :
    ‖vectorH1Divergence g A‖ ^ 2 ≤ (Module.finrank ℝ E : ℝ) *
      (‖A‖ ^ 2 - ‖TensorH1ComplToTensorL2 g 1 0 A‖ ^ 2) := by
  refine (vectorLift_dense g).induction_on A (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro X
  rw [divergence_lift, vector_mass_lift]
  exact divergence_core_bound g X

/-- The operator norm of native divergence is at most the square root of dimension. -/
theorem norm_vectorH1Divergence_le (g : SmoothRiemannianMetric I M) :
    ‖vectorH1Divergence g‖ ≤ Real.sqrt (Module.finrank ℝ E : ℝ) :=
  LinearMap.opNorm_extendOfNorm_le (vectorLift_dense g) (Real.sqrt_nonneg _)
    (divergence_core_norm_bound g)

omit [I.Boundaryless] in
private lemma mass_norm_sq (g : SmoothRiemannianMetric I M)
    (X : CompactVector (I := I) (M := M)) :
    ‖vectorMass g X‖ ^ 2 = ∫ x, g.inner x (X.val x) (X.val x)
      ∂riemannianVolumeMeasure I M g := by
  change ‖(compactTangentTensorEquiv g X : TensorL2 1 0 g)‖ ^ 2 = _
  rw [compactTangentTensorEquiv_apply]
  simpa only [real_inner_self_eq_norm_sq, Submodule.subtype_apply] using inner_vectorCoreToTensor g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X X

private lemma physical_pair_bound (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (X : CompactVector (I := I) (M := M)) :
    |∫ x, g.inner x (scalarGlobalGradient g a x) (X.val x)
      ∂riemannianVolumeMeasure I M g| ≤
      Real.sqrt (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
        ∂riemannianVolumeMeasure I M g) * ‖vectorMass g X‖ := by
  let μ := riemannianVolumeMeasure I M g
  let F := scalarGlobalGradient g a
  let q := fun x => g.inner x (F x) (F x)
  let b := fun x => g.inner x (F x) (X.val x)
  let c := fun x => g.inner x (X.val x) (X.val x)
  have hq : Integrable q μ := (scalarGlobalGradient_energy g a).1
  have hb : Integrable b μ := (scalarGlobalGradient_compact_test g a X.val X.property).1
  have hc : Integrable c μ := integrable_vectorCore_mass g
    (compactlySupportedSmoothTangentSections I M).subtype
    compactlySupportedSmoothTangentSections_support X X
  have hh : ∀ t : ℝ, 0 ≤ (∫ x, q x ∂μ) * (t * t) +
      (2 * ∫ x, b x ∂μ) * t + ∫ x, c x ∂μ := by
    intro t
    have he : (fun x => g.inner x (t • F x + X.val x) (t • F x + X.val x)) =
        (fun x => t ^ 2 * q x + (2 * t) * b x + c x) := by
      ext x
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      rw [g.symm x (X.val x) (F x)]
      dsimp only [q, b, c]
      ring
    have hn : 0 ≤ ∫ x, g.inner x (t • F x + X.val x) (t • F x + X.val x) ∂μ :=
      integral_nonneg (fun x => metric_inner_self_nonneg g x (t • F x + X.val x))
    have hab : Integrable (fun x => t ^ 2 * q x + (2 * t) * b x) μ :=
      (hq.const_mul (t ^ 2)).add (hb.const_mul (2 * t))
    rw [he, integral_add hab hc,
      integral_add (hq.const_mul (t ^ 2)) (hb.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hn
    nlinarith [hn]
  have hcs := discrim_le_zero hh
  rw [discrim] at hcs
  have hmass := mass_norm_sq g X
  have hn : 0 ≤ ∫ x, q x ∂μ := integral_nonneg fun x =>
    metric_inner_self_nonneg g x (F x)
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt hn, hmass]
  nlinarith [hcs]

private def pairingSeed (g : SmoothRiemannianMetric I M) :
    CompactVector (I := I) (M := M) →ₗ[ℝ] (TensorH1Compl g 0 0 →L[ℝ] ℝ) where
  toFun X := -((innerSL ℝ (divergenceLin g X)).comp (scalarH1ToL2 g))
  map_add' X Y := by
    ext a
    simp only [map_add, neg_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, add_apply, neg_add]
  map_smul' r X := by
    ext a
    simp only [map_smul, neg_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_apply, smul_eq_mul,
      RingHom.id_apply, mul_neg]

private lemma pairingSeed_integral (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (X : CompactVector (I := I) (M := M)) :
    pairingSeed g X a = ∫ x, g.inner x (scalarGlobalGradient g a x) (X.val x)
      ∂riemannianVolumeMeasure I M g := by
  change -⟪divergenceLin g X, scalarH1ToL2 g a⟫_ℝ = _
  rw [(scalarGlobalGradient_compact_test g a X.val X.property).2.2]
  congr 1
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(divergence_memLp g X).coeFn_toLp] with x hx
  change scalarH1ToL2 g a x * ((divergence_memLp g X).toLp _ x) = _
  rw [hx]

private lemma pairingSeed_norm_bound (g : SmoothRiemannianMetric I M)
    (X : CompactVector (I := I) (M := M)) : ‖pairingSeed g X‖ ≤ ‖vectorMass g X‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  rw [Real.norm_eq_abs, pairingSeed_integral]
  have he := (scalarGlobalGradient_energy g a).2.2
  have hroot : Real.sqrt (∫ x, g.inner x (scalarGlobalGradient g a x)
      (scalarGlobalGradient g a x) ∂riemannianVolumeMeasure I M g) ≤ ‖a‖ := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨norm_nonneg _, by linarith [sq_nonneg ‖scalarH1ToL2 g a‖]⟩
  exact (physical_pair_bound g a X).trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right hroot (norm_nonneg (vectorMass g X)))

/-- Canonical continuous physical pairing of a scalar H¹ gradient with the native
vector L² completion. Its compact-core values are actual metric-volume integrals. -/
def scalarGradientVectorL2Pairing (g : SmoothRiemannianMetric I M) :
    TensorH1Compl g 0 0 →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ :=
  ((pairingSeed g).extendOfNorm (vectorMass g)).flip

private lemma pairing_mass (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (X : CompactVector (I := I) (M := M)) :
    scalarGradientVectorL2Pairing g a (vectorMass g X) = pairingSeed g X a := by
  change ((pairingSeed g).extendOfNorm (vectorMass g) (vectorMass g X)) a = _
  rw [LinearMap.extendOfNorm_eq (vectorMass_dense g)
    ⟨1, fun X => by simpa only [one_mul] using pairingSeed_norm_bound g X⟩]

/-- On an actual compact smooth vector, the completed pairing is its integrable
physical metric-volume pairing with the canonical scalar gradient. -/
theorem scalarGradientVectorL2Pairing_core (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0)
    (X : compactlySupportedSmoothTangentSections (I := I) (M := M)) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (X.val x))
      (riemannianVolumeMeasure I M g) ∧
    scalarGradientVectorL2Pairing g a (compactTangentTensorEquiv g X : TensorL2 1 0 g) =
      ∫ x, g.inner x (scalarGlobalGradient g a x) (X.val x)
        ∂riemannianVolumeMeasure I M g :=
  ⟨(scalarGlobalGradient_compact_test g a X.val X.property).1,
    (pairing_mass g a X).trans (pairingSeed_integral g a X)⟩

/-- The physical pairing is controlled by scalar gradient energy alone. -/
theorem scalarGradientVectorL2Pairing_bound (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (v : TensorL2 1 0 g) :
    |scalarGradientVectorL2Pairing g a v| ≤
      Real.sqrt (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g a x)
        ∂riemannianVolumeMeasure I M g) * ‖v‖ := by
  refine (vectorMass_dense g).induction_on v (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro X
  rw [pairing_mass, pairingSeed_integral]
  exact physical_pair_bound g a X

/-- Green duality holds for every native scalar and vector H¹ element, through the
completed physical vector L² pairing and with the positive divergence convention. -/
theorem vectorH1Divergence_green (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (A : TensorH1Compl g 1 0) :
    ⟪scalarH1ToL2 g a, vectorH1Divergence g A⟫_ℝ =
      -scalarGradientVectorL2Pairing g a (TensorH1ComplToTensorL2 g 1 0 A) := by
  refine (vectorLift_dense g).induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  rw [divergence_lift, vector_mass_lift, pairing_mass]
  change ⟪scalarH1ToL2 g a, divergenceLin g X⟫_ℝ = -(-⟪divergenceLin g X, scalarH1ToL2 g a⟫_ℝ)
  rw [neg_neg, real_inner_comm]

/-- Actual compact divergence classes determine the native continuous operator uniquely. -/
theorem vectorH1Divergence_unique (g : SmoothRiemannianMetric I M)
    (D : TensorH1Compl g 1 0 →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hD : ∀ X : compactlySupportedSmoothTangentSections (I := I) (M := M),
      (fun x => D (smoothToTensorH1Compl g 1 0
        (vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
          compactlySupportedSmoothTangentSections_support X)) x) =ᵐ[
            riemannianVolumeMeasure I M g] divergenceG g X.val) :
    D = vectorH1Divergence g := by
  apply ContinuousLinearMap.ext
  intro A
  refine (vectorLift_dense g).induction_on A (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  rw [divergence_lift]
  apply Lp.ext
  exact (hD X).trans (divergence_memLp g X).coeFn_toLp.symm

/-- Actual compact physical integrals determine the completed bilinear pairing uniquely. -/
theorem scalarGradientVectorL2Pairing_unique (g : SmoothRiemannianMetric I M)
    (P : TensorH1Compl g 0 0 →L[ℝ] TensorL2 1 0 g →L[ℝ] ℝ)
    (hP : ∀ (a : TensorH1Compl g 0 0)
      (X : compactlySupportedSmoothTangentSections (I := I) (M := M)),
      P a (compactTangentTensorEquiv g X : TensorL2 1 0 g) =
        ∫ x, g.inner x (scalarGlobalGradient g a x) (X.val x)
          ∂riemannianVolumeMeasure I M g) :
    P = scalarGradientVectorL2Pairing g := by
  ext a v
  refine (vectorMass_dense g).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  exact (hP a X).trans (scalarGradientVectorL2Pairing_core g a X).2.symm

/-- Every convergent compact vector-core sequence, paired with every convergent
scalar H¹ sequence, gives convergence of both physical Green integrals. -/
theorem vectorH1Divergence_core_sequence (g : SmoothRiemannianMetric I M)
    (A : TensorH1Compl g 1 0)
    (X : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M))
    (hX : Tendsto (fun n => smoothToTensorH1Compl g 1 0
      (vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support (X n))) atTop (𝓝 A)) :
    Tendsto (fun n => vectorH1Divergence g (smoothToTensorH1Compl g 1 0
      (vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
        compactlySupportedSmoothTangentSections_support (X n))))
      atTop (𝓝 (vectorH1Divergence g A)) ∧
    ∀ (a : TensorH1Compl g 0 0) (s : ℕ → TensorH1Compl g 0 0),
      Tendsto s atTop (𝓝 a) →
      (∀ n, Integrable (fun x => scalarH1ToL2 g (s n) x * divergenceG g (X n).val x)
        (riemannianVolumeMeasure I M g)) ∧
      Tendsto (fun n => ∫ x, g.inner x (scalarGlobalGradient g (s n) x) ((X n).val x)
        ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (scalarGradientVectorL2Pairing g a (TensorH1ComplToTensorL2 g 1 0 A))) ∧
      Tendsto (fun n => ∫ x, scalarH1ToL2 g (s n) x * divergenceG g (X n).val x
        ∂riemannianVolumeMeasure I M g) atTop
        (𝓝 (-scalarGradientVectorL2Pairing g a (TensorH1ComplToTensorL2 g 1 0 A))) := by
  refine ⟨(vectorH1Divergence g).continuous.tendsto A |>.comp hX, ?_⟩
  intro a s hs
  have hm : Tendsto (fun n => vectorMass g (X n)) atTop
      (𝓝 (TensorH1ComplToTensorL2 g 1 0 A)) := by
    change Tendsto (fun n => vectorLift g (X n)) atTop (𝓝 A) at hX
    exact (((TensorH1ComplToTensorL2 g 1 0).continuous.tendsto A).comp hX).congr'
      (Eventually.of_forall fun n => vector_mass_lift g (X n))
  have hcont : Continuous (fun p : TensorH1Compl g 0 0 × TensorL2 1 0 g =>
      scalarGradientVectorL2Pairing g p.1 p.2) := by fun_prop
  have hp := (hcont.tendsto (a, TensorH1ComplToTensorL2 g 1 0 A)).comp
    (hs.prodMk_nhds hm)
  have hi : Tendsto (fun n => ∫ x,
      g.inner x (scalarGlobalGradient g (s n) x) ((X n).val x)
        ∂riemannianVolumeMeasure I M g) atTop
      (𝓝 (scalarGradientVectorL2Pairing g a (TensorH1ComplToTensorL2 g 1 0 A))) := by
    exact hp.congr' (Eventually.of_forall fun n =>
      (scalarGradientVectorL2Pairing_core g (s n) (X n)).2)
  refine ⟨fun n => (scalarGlobalGradient_compact_test g (s n) (X n).val (X n).property).2.1,
    hi, hi.neg.congr' (Eventually.of_forall fun n => ?_)⟩
  rw [(scalarGlobalGradient_compact_test g (s n) (X n).val (X n).property).2.2, neg_neg]

/-- The actual compact vector core supplies an approximating sequence, with
convergence of its divergences in physical scalar L². -/
theorem vectorH1Divergence_exists_core_sequence (g : SmoothRiemannianMetric I M)
    (A : TensorH1Compl g 1 0) :
    ∃ X : ℕ → compactlySupportedSmoothTangentSections (I := I) (M := M),
      Tendsto (fun n => smoothToTensorH1Compl g 1 0
        (vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
          compactlySupportedSmoothTangentSections_support (X n))) atTop (𝓝 A) ∧
      Tendsto (fun n => vectorH1Divergence g (smoothToTensorH1Compl g 1 0
        (vectorCoreToTensorH1 g (compactlySupportedSmoothTangentSections I M).subtype
          compactlySupportedSmoothTangentSections_support (X n))))
        atTop (𝓝 (vectorH1Divergence g A)) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (vectorLift_dense g A)
  choose X hX using hu
  have hl : Tendsto (fun n => vectorLift g (X n)) atTop (𝓝 A) :=
    hlim.congr' (Eventually.of_forall fun n => (hX n).symm)
  exact ⟨X, hl, (vectorH1Divergence_core_sequence g A X hl).1⟩

/-- In dimension zero both canonical operators vanish, including the empty manifold. -/
theorem vectorH1Divergence_finrank_zero (g : SmoothRiemannianMetric I M)
    (hE : Module.finrank ℝ E = 0) :
    vectorH1Divergence g = 0 ∧ scalarGradientVectorL2Pairing g = 0 := by
  have hd : vectorH1Divergence g = 0 := by
    apply norm_eq_zero.mp
    apply le_antisymm _ (norm_nonneg _)
    simpa only [hE, Nat.cast_zero, Real.sqrt_zero] using norm_vectorH1Divergence_le g
  refine ⟨hd, ?_⟩
  ext a v
  refine (vectorMass_dense g).induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro X
  have h := vectorH1Divergence_green g a (vectorLift g X)
  rw [hd, zero_apply, inner_zero_right, vector_mass_lift] at h
  simpa only [zero_apply] using (neg_eq_zero.mp h.symm)

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
