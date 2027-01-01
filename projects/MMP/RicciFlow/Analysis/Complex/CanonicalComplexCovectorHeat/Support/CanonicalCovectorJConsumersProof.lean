/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.CanonicalCovectorJ

/-! Required genuine models. Every existence below is a theorem obligation,
not a test fixture supplied by the caller. No nonempty/positive-rank assumption
is added to the general family. Source-only; no elaboration/proof claimed.
-/
noncomputable section
open Bundle DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped Manifold ContDiff Topology InnerProductSpace
namespace DifferentialGeometry.ComplexDifferential.CanonicalCovectorJOriginal
universe uE uM
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- A compact covector equal to Re(z) dx near zero, with genuine positive
connection energy and nonzero rotated action, on the infinite-volume plane. -/
def FlatCompactConsumer : Prop :=
  let g := euclideanMetric (E := ℂ)
  IsKahler g ∧ ∃ S : SmoothCcTensor g 0 1,
    (∀ z : ℂ, ‖z‖ < (1 / 2 : ℝ) → coreSection g S z = z.re • Complex.reCLM) ∧
    tsupport S.toFun ⊆ Metric.closedBall (0 : ℂ) 1 ∧
    0 < energy g (smoothToTensorH1Compl g 0 1 ⟨S⟩) ∧
    jstar (coreSection g S) (1 / 4 : ℂ) Complex.I = -(1 / 4 : ℝ) ∧
    ∃ C : SmoothCcTensor g 0 1 →ₗ[ℝ] SmoothCcTensor g 0 1,
    ∃ J0 : TensorL2 0 1 g ≃ₗᵢ[ℝ] TensorL2 0 1 g,
    ∃ J1 : TensorH1Compl g 0 1 ≃ₗᵢ[ℝ] TensorH1Compl g 0 1,
      CoreLaws g C ∧ CompletionLaws g C J0 J1 ∧ PhysicalQuotientLaws g J0 ∧
      J0 (S : TensorL2 0 1 g) = (C S : TensorL2 0 1 g) ∧
      energy g (smoothToTensorH1Compl g 0 1 ⟨C S⟩) =
        energy g (smoothToTensorH1Compl g 0 1 ⟨S⟩)

/-- Actual round-times-flat geometry: distinct Ricci eigenvalues and a mixed
covector have different physical mass and Ricci pairing. Compact support then
produces a positive, integrable Ricci form, not an assumed global Ricci bound. -/
def CurvedProductConsumer : Prop :=
  let g := CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
    (euclideanMetric (E := ℂ))
  let a : (ℂ × ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  IsKahler g ∧ FiberContract g ∧ RicciIntegralContract g ∧
    pair g (0 : ℂ × ℂ) a a = 5 / 4 ∧
    ricciPair g (0 : ℂ × ℂ) a a = 1 / 4 ∧
    a (ComplexManifold.canonicalRealTangentJ (0 : ℂ × ℂ) (Complex.I, Complex.I)) = -2 ∧
    ¬ (∃ c : ℝ, ∀ v : ℂ × ℂ, ricciSharp g (0 : ℂ × ℂ) v = c • v) ∧
    ∃ S : SmoothCcTensor g 0 1,
      (∀ z : ℂ × ℂ, ‖z‖ < (1 / 2 : ℝ) → coreSection g S z = a) ∧
      tsupport S.toFun ⊆ Metric.closedBall (0 : ℂ × ℂ) 1 ∧
      Integrable (fun x => ricciPair g x (coreSection g S x) (coreSection g S x)) (volume g) ∧
      0 < ∫ x, ricciPair g x (coreSection g S x) (coreSection g S x) ∂volume g

/-- The already-produced nonzero Hessian model fixes the literal dᶜ sign and quarter energy. -/
def DCSignConsumer : Prop :=
  let f := CanonicalKahlerPotential.quadraticPotential
  let g := euclideanMetric (E := ℂ)
  let df := formCovector (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f))
  let dc := formCovector (ComplexManifold.canonicalDC f)
  dc = (- (1 / 2) : ℝ) • jstar df ∧
    df (1 : ℂ) (1 : ℂ) = 1 ∧ jstar df (1 : ℂ) Complex.I = -1 ∧
    dc (1 : ℂ) Complex.I = 1 / 2 ∧
    (∀ z, pair g z (dc z) (dc z) = pair g z (df z) (df z) / 4) ∧
    dirichletPoint g dc dc (0 : ℂ) = 1 / 2

/-- A genuine nonzero representative supported at a null singleton is zero in
physical L². This exercises actual a.e. realization rather than smooth completion alone. -/
def NullSpikeConsumer : Prop :=
  let g := euclideanMetric (E := ℂ)
  ∃ a b : RawL2 g,
    (∀ z : ℂ, a.section z = if z = 0 then Complex.reCLM else 0) ∧
    b.section = 0 ∧ a.section ≠ b.section ∧ rawClass g a = rawClass g b ∧
    ∫ z, pair g z (a.section z) (a.section z) ∂volume g = 0

/-- Inhabited complex rank zero: all cotangent completions and the true quotient vanish. -/
def ZeroDimensionConsumer : Prop :=
  let E := EuclideanSpace ℂ (Fin 0)
  let g := euclideanMetric (E := E)
  Nonempty E ∧ IsKahler g ∧ NativeContract (E := E) (M := E) ∧
    (∀ a : TensorL2 0 1 g, a = 0) ∧
    (∀ a : TensorH1Compl g 0 1, a = 0) ∧ Subsingleton (PhysicalL2 g)

/-- Empty manifold over the positive-dimensional model is a separate case. -/
def EmptyConsumer : Prop :=
  letI : TopologicalSpace Empty := ⊥
  letI : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  letI : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold
  IsEmpty Empty ∧ NativeContract (E := ℂ) (M := Empty) ∧
    ∃ g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) Empty, IsKahler g ∧
      (∀ a : TensorL2 0 1 g, a = 0) ∧
      (∀ a : TensorH1Compl g 0 1, a = 0) ∧ Subsingleton (PhysicalL2 g)

/-- All positive-energy, curved, actual-quotient and degenerate obligations. -/
def ConsumerContract : Prop :=
  FlatCompactConsumer ∧ CurvedProductConsumer ∧ DCSignConsumer ∧ NullSpikeConsumer ∧
    ZeroDimensionConsumer ∧ EmptyConsumer
/-- No promised clause or consumer is omitted from the full literal family. -/
def FullContract : Prop := FiberFamily.{uE,uM} ∧ GeometricFamily.{uE,uM} ∧ ConsumerContract
end DifferentialGeometry.ComplexDifferential.CanonicalCovectorJOriginal

namespace DifferentialGeometry.ComplexDifferential.CanonicalCovectorJConsumers
open CanonicalCovectorJOriginal CanonicalCovectorJ DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator
open scoped InnerProductSpace
attribute [local instance] normedAddCommGroupTangentSpace normedSpaceTangentSpace

/-- The actual zero-dimensional cotangent quotient has exactly one element. -/
theorem zeroDimensionConsumer : ZeroDimensionConsumer := by
  let E := EuclideanSpace ℂ (Fin 0)
  let g := euclideanMetric (E := E)
  have hd : Module.finrank ℝ E = 0 := Module.finrank_zero_of_subsingleton
  have hg : IsKahler g := ⟨CanonicalKahler.zero_dimension_consumer.2.1,
    CanonicalKahler.zero_dimension_consumer.2.2.2.1⟩
  refine ⟨inferInstance, hg, nativeContract, ?_, h1_eq_zero_of_finrank_zero g hd, ?_⟩
  · intro a
    induction a using UniformSpace.Completion.induction_on with
    | hp => exact isClosed_eq continuous_id continuous_const
    | ih S => rw [core_eq_zero_of_finrank_zero g hd S, UniformSpace.Completion.coe_zero]
  · refine ⟨?_⟩
    intro a b
    induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b =>
        apply Quotient.sound
        exact Filter.Eventually.of_forall (fun x => by
          ext v
          have hv : v = 0 := by
            change (show E from v) = 0
            ext i
            exact Fin.elim0 i
          rw [hv, map_zero, map_zero])

/-- The separate empty manifold retains actual native completions and quotient. -/
theorem emptyConsumer : EmptyConsumer := by
  let : TopologicalSpace Empty := ⊥
  let : ChartedSpace ℂ Empty := ChartedSpace.empty ℂ Empty
  let : IsManifold 𝓘(ℂ, ℂ) ∞ Empty := inferInstance
  let : IsManifold 𝓘(ℝ, ℂ) ∞ Empty := ComplexManifold.realIsManifold
  obtain ⟨g, hg, _, hc, _⟩ := CanonicalKahler.empty_consumer
  exact ⟨inferInstance, nativeContract, g, ⟨hg, hc⟩,
    l2_eq_zero_of_isEmpty g, h1_eq_zero_of_isEmpty g, physical_subsingleton_of_isEmpty g⟩

/-- A null singleton carries a nonzero raw covector but no physical L² class. -/
theorem nullSpikeConsumer : NullSpikeConsumer := by
  let g := euclideanMetric (E := ℂ)
  let b := rawCore g 0
  have hb : b.section = 0 := by
    change coreSection g 0 = 0
    funext z
    ext v
    rfl
  have hnull : ∀ᵐ z : ℂ ∂volume g, z ≠ 0 := by
    change ∀ᵐ z : ℂ ∂riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ g, z ≠ 0
    rw [riemannianVolumeMeasure_euclideanMetric]
    rw [ae_iff]
    simp only [not_not, ofPred_eq_eq_singleton, measure_singleton]
  let aS : Section (E := ℂ) (M := ℂ) := fun z => if z = 0 then Complex.reCLM else 0
  have hae : ∀ᵐ z ∂volume g, aS z = b.section z := by
    filter_upwards [hnull] with z hz
    rw [hb]
    change (if z = 0 then Complex.reCLM else 0) = 0
    split_ifs with h
    · exact False.elim (hz h)
    · rfl
  have hm : Integrable (fun z => pair g z (aS z) (aS z)) (volume g) :=
    b.finite_mass.congr (hae.mono (fun z hz => by
      change pair g z (b.section z) (b.section z) = pair g z (aS z) (aS z)
      rw [hz]))
  let a : RawL2 g := ⟨aS, by
    let : MeasurableSpace (TotalSpace (ℂ →L[ℝ] ℝ) (Covector (E := ℂ) (M := ℂ))) := borel _
    exact b.measurable.congr (hae.mono (fun z hz => by
      change TotalSpace.mk' (ℂ →L[ℝ] ℝ) z (b.section z) =
        TotalSpace.mk' (ℂ →L[ℝ] ℝ) z (aS z)
      rw [hz])), hm⟩
  refine ⟨a, b, fun _ => rfl, hb, ?_, Quotient.sound hae, ?_⟩
  · intro h
    have h0 := congrArg (fun c => c (0 : ℂ) (1 : ℂ)) h
    change (if (0 : ℂ) = 0 then Complex.reCLM else 0) (1 : ℂ) = _ at h0
    rw [ite_eq_left rfl, hb] at h0
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  · calc
      _ = ∫ z, pair g z (b.section z) (b.section z) ∂volume g :=
        integral_congr_ae (hae.mono (fun z hz => by
          change pair g z (aS z) (aS z) = pair g z (b.section z) (b.section z)
          rw [hz]))
      _ = 0 := by simp only [hb, Pi.zero_apply, pair, zero_apply,
        integral_zero]

/-- Model differential as the actual cotangent section. -/
theorem df_apply (f : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯) (z v : ℂ) :
    formCovector (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f)) z v =
      mvfderiv 𝓘(ℝ, ℂ) f z v := by
  exact DifferentialForm.exteriorDerivative_ofFunction_apply f f.contMDiff z v

/-- The physical dual pairing on metric-flat covectors. -/
theorem pair_flat (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (z v w : ℂ) :
    pair g z (g.inner z v) (g.inner z w) = g.inner z v w := by
  have hs : Geometry.Operator.metricSharp g z (g.inner z w).toLinearMap = w := by
    apply SmoothRiemannianMetric.eq_of_inner_eq g
    intro q
    rw [Geometry.Operator.inner_metricSharp]
    rfl
  change g.inner z v (Geometry.Operator.metricSharp g z (g.inner z w).toLinearMap) = _
  rw [hs]

/-- Scaling both actual covectors scales physical mass quadratically. -/
theorem pair_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (g : SmoothRiemannianMetric 𝓘(ℝ, V) V) (z : V)
    (t : ℝ) (a b : Covector (E := V) z) : pair g z (t • a) (t • b) = t ^ 2 * pair g z a b := by
  have hs : Geometry.Operator.metricSharp g z (t • b).toLinearMap =
      t • Geometry.Operator.metricSharp g z b.toLinearMap := by
    apply SmoothRiemannianMetric.eq_of_inner_eq g
    intro q
    rw [Geometry.Operator.inner_metricSharp]
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [Geometry.Operator.inner_metricSharp]
    rfl
  change t * a (Geometry.Operator.metricSharp g z (t • b).toLinearMap) = _
  rw [hs, map_smul]
  change t * (t * a (Geometry.Operator.metricSharp g z b.toLinearMap)) = _
  unfold pair
  ring

/-- The actual covector differential has the native physical Hessian. -/
theorem nabla_df (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (f : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯) (z v w : ℂ) :
    nabla g (formCovector (DifferentialForm.exteriorDerivative
      (DifferentialForm.ofFunctionMap f))) z v w = hessFun g f z v w := by
  have he : formCovector (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f)) =
      metricFlat g (gradFun g f) := by
    funext x
    ext q
    erw [df_apply]
    exact (inner_gradFun g f x q).symm
  rw [he]
  change (cotangentCov (LeviCivita g)).toFun (metricFlat g (gradFun g f)) z v w = _
  erw [cotangentCov_metricDuality g
    ((gradFun_contMDiff_total g f.contMDiff z).mdifferentiableAt (by simp))]
  exact (hessFun_eq_cov_grad g f.contMDiff z v w).symm

/-- Covariant differentiation respects fixed real scalar multiples of smooth covectors. -/
theorem nabla_smul (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ)
    (a : Section (E := ℂ) (M := ℂ)) (ha : Smooth a) (t : ℝ) (z : ℂ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    nabla g (t • a) z v = t • nabla g a z v := by
  have h := (cotangentCov (LeviCivita g)).isCovariantDerivativeOnUniv.smul_const t
    ((ha z).mdifferentiableAt (by simp))
  exact congrArg (fun L => L v) h

/-- Literal dC sign and a nonzero physical covariant-gradient energy. -/
theorem dcSignConsumer : DCSignConsumer := by
  let : NeZero (Module.finrank ℝ ℂ) := ⟨by simp⟩
  let f := CanonicalKahlerPotential.quadraticPotential
  let g := euclideanMetric (E := ℂ)
  let df := formCovector (DifferentialForm.exteriorDerivative (DifferentialForm.ofFunctionMap f))
  let dc := formCovector (ComplexManifold.canonicalDC f)
  have hd (z v : ℂ) : df z v = inner ℝ z v :=
    (df_apply f z v).trans (CanonicalKahlerPotential.quadraticPotential_mvfderiv z v)
  have hdc : dc = (- (1 / 2) : ℝ) • jstar df := canonicalDC_eq_jstar f
  have hs : Smooth df := by
    have he : df = fun z => mvfderiv 𝓘(ℝ, ℂ) f z := by
      funext z
      ext v
      exact df_apply f z v
    rw [he]
    exact cotangentCov_mvfderiv_smooth f.contMDiff
  have hj (z v : ℂ) : jstar df z v = inner ℝ z (Complex.I * v) := by
    change df z (ComplexManifold.canonicalRealTangentJ z v) = _
    erw [CanonicalKahler.canonicalJ_model]
    exact hd z _
  have hq (z : ℂ) : pair g z (dc z) (dc z) = pair g z (df z) (df z) / 4 := by
    rw [hdc]
    change pair g z ((-(1 / 2) : ℝ) • jstar df z)
      ((-(1 / 2) : ℝ) • jstar df z) = _
    rw [pair_smul]
    have hp := pair_jstar g CanonicalKahlerPotential.euclideanPlane_isKahler.1 z (df z) (df z)
    change pair g z (jstar df z) (jstar df z) = pair g z (df z) (df z) at hp
    rw [hp]
    ring
  refine ⟨hdc, ?_, ?_, ?_, hq, ?_⟩
  · rw [hd]
    norm_num
  · rw [hj]
    norm_num
  · change dc (1 : ℂ) Complex.I = _
    rw [hdc]
    change (-(1 / 2) : ℝ) * jstar df (1 : ℂ) Complex.I = _
    rw [hj]
    norm_num
  · have hn (z v : ℂ) : nabla g df z v = g.inner z v := by
      ext w
      exact (nabla_df g f z v w).trans (CanonicalKahlerPotential.quadraticPotential_hessian z v w)
    change dirichletPoint g dc dc 0 = _
    rw [hdc]
    unfold dirichletPoint
    have he (i : Fin (Module.finrank ℝ ℂ)) :
        pair g 0 (nabla g ((-(1 / 2) : ℝ) • jstar df) 0 (smoothOrthoFrame g 0 i 0))
          (nabla g ((-(1 / 2) : ℝ) • jstar df) 0 (smoothOrthoFrame g 0 i 0)) = 1 / 4 := by
      erw [nabla_smul g _ (smooth_jstar df hs), pair_smul,
        nabla_jstar g CanonicalKahlerPotential.euclideanPlane_isKahler df hs,
        pair_jstar g CanonicalKahlerPotential.euclideanPlane_isKahler.1, hn, pair_flat]
      erw [smoothOrthoFrame_orthonormal_at_center]
      norm_num
    simp_rw [he]
    norm_num [Complex.finrank_real_complex]

open private plane_real_inner from RicciFlow.Analysis.Complex.CurvedHolomorphicMapEnergy

/-- Constant model covectors are smooth in the actual cotangent bundle. -/
theorem smooth_const_covector {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (a : V →L[ℝ] ℝ) : Smooth (fun _ : V => a) := by
  have he (x : V) : mvfderiv 𝓘(ℝ, V) a x = a := by
    ext v
    change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, ℝ) a x) v = a v
    erw [mfderiv_eq_fderiv, a.fderiv]
    rfl
  have h := cotangentCov_mvfderiv_smooth a.contMDiff
  simpa only [Smooth, he] using h

/-- A fixed model bump with strict inner/outer radii. -/
def unitBump {V : Type*} [NormedAddCommGroup V] : ContDiffBump (0 : V) :=
  { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

/-- Bump-localized smooth model covectors have compact support in the closed unit ball. -/
theorem localized_support {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (a : Section (E := V) (M := V)) :
    sectionSupport (fun x => (unitBump (V := V)) x • a x) ⊆
      Metric.closedBall (0 : V) 1 := by
  have h : sectionSupport (fun x => (unitBump (V := V)) x • a x) ⊆
      tsupport (unitBump (V := V)) := by
    apply closure_mono
    intro x hx
    change (unitBump (V := V)) x ≠ 0
    intro hz
    apply hx
    change (unitBump (V := V)) x • a x = 0
    rw [hz, zero_smul]
  simpa only [ContDiffBump.tsupport_eq, unitBump] using h

/-- The actual flat compact covector has nonzero native connection energy. -/
theorem flatCompactConsumer : FlatCompactConsumer := by
  let : NeZero (Module.finrank ℝ ℂ) := ⟨by simp⟩
  let g := euclideanMetric (E := ℂ)
  have hg : IsKahler g := CanonicalKahlerPotential.euclideanPlane_isKahler
  let β := unitBump (V := ℂ)
  let a0 : Section (E := ℂ) (M := ℂ) := fun z => z.re • Complex.reCLM
  have h0 : Smooth a0 := Complex.reCLM.contMDiff.smul_section
    (smooth_const_covector Complex.reCLM)
  let a : Section (E := ℂ) (M := ℂ) := fun z => β z • a0 z
  have ha : Smooth a := β.contDiff.contMDiff.smul_section h0
  have hsup : sectionSupport a ⊆ Metric.closedBall (0 : ℂ) 1 := localized_support a0
  let S := compactCovectorTensor g a ha
    (isCompact_closedBall (0 : ℂ) 1 |>.of_isClosed_subset isClosed_closure hsup)
  have hS : coreSection g S = a := coreSection_compactCovectorTensor g a ha _
  have hnear (z : ℂ) (hz : ‖z‖ < (1 / 2 : ℝ)) : coreSection g S z = z.re • Complex.reCLM := by
    rw [hS]
    change β z • a0 z = a0 z
    rw [β.one_of_mem_closedBall, one_smul]
    change dist z 0 ≤ 1 / 2
    simpa only [dist_zero_right] using hz.le
  have hnabla (v : ℂ) : nabla g a0 0 v = v.re • Complex.reCLM := by
    let X : ℂ → ℂ := fun z => z.re • (1 : ℂ)
    have hX : ContDiff ℝ ∞ X := Complex.reCLM.contDiff.smul contDiff_const
    have hflat : a0 = metricFlat g X := by
      funext z
      ext w
      let q : ℂ := w
      change z.re * q.re = inner ℝ (z.re • (1 : ℂ)) q
      simp only [real_inner_smul_left, plane_real_inner, Complex.one_re, Complex.one_im,
        one_mul, zero_mul, add_zero]
    rw [hflat]
    ext w
    change (cotangentCov (LeviCivita g)).toFun (metricFlat g X) 0 v w = v.re * w.re
    erw [cotangentCov_metricDuality g
      ((contMDiffAt_vectorSpace_iff_contDiffAt.mpr (hX.contDiffAt)).mdifferentiableAt (by simp)),
      CurvedMapEnergy.leviCivita_euclidean (hX.differentiable (by simp) 0)]
    have hder : fderiv ℝ X 0 = Complex.reCLM.smulRight (1 : ℂ) := by
      exact (Complex.reCLM.hasFDerivAt.smul_const (1 : ℂ)).fderiv
    rw [hder]
    let q : ℂ := w
    change inner ℝ (v.re • (1 : ℂ)) q = v.re * q.re
    simp only [real_inner_smul_left, plane_real_inner, Complex.one_re, Complex.one_im,
      one_mul, zero_mul, add_zero]
  have hloc : ∀ᶠ z in 𝓝 (0 : ℂ), a z = a0 z := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with z hz
    change β z • a0 z = a0 z
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_smul]
  have hcov := (cotangentCov (LeviCivita g)).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((ha 0).mdifferentiableAt (by simp)) ((h0 0).mdifferentiableAt (by simp))
    Filter.univ_mem hloc
  have hr : pair g 0 Complex.reCLM Complex.reCLM = 1 := by
    have hflat : Complex.reCLM = g.inner 0 (1 : ℂ) := by
      ext v
      change v.re = inner ℝ (1 : ℂ) v
      simp only [plane_real_inner, Complex.one_re, Complex.one_im, one_mul, zero_mul, add_zero]
    erw [hflat, pair_flat]
    change inner ℝ (1 : ℂ) 1 = 1
    norm_num
  have hd0 : dirichletPoint g a a 0 = 1 := by
    unfold dirichletPoint
    change (∑ i, pair g 0 ((cotangentCov (LeviCivita g)).toFun a 0
      (smoothOrthoFrame g 0 i 0)) ((cotangentCov (LeviCivita g)).toFun a 0
        (smoothOrthoFrame g 0 i 0))) = _
    rw [hcov]
    change (∑ i, pair g 0 (nabla g a0 0 (smoothOrthoFrame g 0 i 0))
      (nabla g a0 0 (smoothOrthoFrame g 0 i 0))) = _
    have he (i : Fin (Module.finrank ℝ ℂ)) :
        pair g 0 (nabla g a0 0 (smoothOrthoFrame g 0 i 0))
          (nabla g a0 0 (smoothOrthoFrame g 0 i 0)) =
          (show ℂ from smoothOrthoFrame g 0 i 0).re ^ 2 := by
      erw [hnabla, pair_smul, hr, mul_one]
    simp_rw [he]
    have hp := g_inner_eq_orthonormal_parseval_sum g (0 : ℂ) (1 : ℂ) (1 : ℂ)
      (fun i => smoothOrthoFrame g 0 i 0)
      (smoothOrthoFrame_orthonormal_at_center g 0)
    change inner ℝ (1 : ℂ) 1 = ∑ i, inner ℝ (1 : ℂ) (show ℂ from smoothOrthoFrame g 0 i 0) *
      inner ℝ (show ℂ from smoothOrthoFrame g 0 i 0) (1 : ℂ) at hp
    calc
      _ = ∑ i, inner ℝ (1 : ℂ) (show ℂ from smoothOrthoFrame g 0 i 0) *
          inner ℝ (show ℂ from smoothOrthoFrame g 0 i 0) (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro i _
        let e : ℂ := smoothOrthoFrame g 0 i 0
        change e.re ^ 2 = inner ℝ (1 : ℂ) e * inner ℝ e (1 : ℂ)
        simp only [plane_real_inner, Complex.one_re, Complex.one_im, one_mul, mul_one,
          zero_mul, mul_zero, add_zero]
        ring
      _ = inner ℝ (1 : ℂ) 1 := hp.symm
      _ = 1 := by norm_num
  have henergy : 0 < energy g (smoothToTensorH1Compl g 0 1 ⟨S⟩) := by
    rw [energy_core]
    let : (volume g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
    apply integral_pos_of_integrable_nonneg_nonzero
    · have hf : tensorCovDerivPointwiseInner g 0 1 S S =
          dirichletPoint g (coreSection g S) (coreSection g S) :=
          funext (tensorCovDerivInner_eq_dirichletPoint g S S)
      rw [← hf]
      exact tensorCovDerivPointwiseInner_continuous g 0 1 S S
    · exact integrable_core_dirichlet g S S
    · intro z
      rw [← tensorCovDerivInner_eq_dirichletPoint]
      exact tensorCovDerivPointwiseInner_nonneg g 0 1 S z
    · rw [hS, hd0]
      norm_num
  refine ⟨hg, S, hnear, ?_, henergy, ?_, coreJ g, l2JEquiv g hg.1, h1JEquiv g hg,
    coreLaws g, completionLaws g hg, physicalQuotientLaws g hg, l2J_core g hg.1 S, ?_⟩
  · rw [← tensorCovector_support, hS]
    exact hsup
  · change coreSection g S (1 / 4 : ℂ)
      (ComplexManifold.canonicalRealTangentJ (1 / 4 : ℂ) Complex.I) = _
    erw [hnear (1 / 4 : ℂ) (by norm_num), CanonicalKahler.canonicalJ_model]
    change ((1 / 4 : ℂ).re) * (Complex.I * Complex.I).re = -(1 / 4)
    norm_num
  · have he := h1J_energy g hg (smoothToTensorH1Compl g 0 1 ⟨S⟩)
    erw [h1J_core] at he
    exact he


/-- Actual round-times-flat metric recovered from the already-produced product geometry. -/
theorem roundFlat_isKahler : IsKahler (CanonicalKahler.modelProductMetric
    CurvedMapEnergy.roundMetric (euclideanMetric (E := ℂ))) := by
  obtain ⟨g, hi, hg, hc, _⟩ := CanonicalKahler.product_consumer
  have he : g = CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
      (euclideanMetric (E := ℂ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    have h := hi x v w
    change g.inner x v w = _ at h
    erw [CanonicalKahler.modelProductMetric_inner, CurvedMapEnergy.roundMetric_inner]
    exact h
  rw [he] at hg hc
  exact ⟨hg, hc⟩

/-- Ricci pairing also has its literal quadratic scalar law. -/
theorem ricciPair_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (g : SmoothRiemannianMetric 𝓘(ℝ, V) V)
    (x : V) (t : ℝ) (a : Covector (E := V) x) :
    ricciPair g x (t • a) (t • a) = t ^ 2 * ricciPair g x a a := by
  have hc : (t • a).comp (ricciSharp g x) = t • (a.comp (ricciSharp g x)) := by
    ext v
    rfl
  unfold ricciPair
  rw [hc, pair_smul]

/-- The genuine curved mixed covector and its positive compact Ricci integral. -/
theorem curvedProductConsumer : CurvedProductConsumer := by
  let g := CanonicalKahler.modelProductMetric CurvedMapEnergy.roundMetric
    (euclideanMetric (E := ℂ))
  let a : (ℂ × ℂ) →L[ℝ] ℝ :=
    Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ) +
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let c : ℂ × ℂ → ℝ := fun x => (1 + Complex.normSq x.1) ^ 2 / 4
  have hg : IsKahler g := roundFlat_isKahler
  have hsharp (x : ℂ × ℂ) : metricSharp g x a.toLinearMap = ((c x : ℂ), (1 : ℂ)) := by
    apply SmoothRiemannianMetric.eq_of_inner_eq g
    intro w
    erw [inner_metricSharp, CanonicalKahler.modelProductMetric_inner,
      CurvedMapEnergy.roundMetric_inner]
    let q : ℂ × ℂ := w
    change q.1.re + q.2.re = 4 / (1 + Complex.normSq x.1) ^ 2 *
      inner ℝ (c x : ℂ) q.1 + inner ℝ (1 : ℂ) q.2
    simp only [plane_real_inner, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im, zero_mul, one_mul, add_zero]
    have hn : (1 + Complex.normSq x.1) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
        (le_add_of_nonneg_right (Complex.normSq_nonneg x.1)))
    dsimp only [c]
    field_simp
  have hpair (x : ℂ × ℂ) : pair g x a a = c x + 1 := by
    change a (metricSharp g x a.toLinearMap) = _
    rw [hsharp]
    change (c x : ℂ).re + (1 : ℂ).re = _
    simp only [Complex.ofReal_re, Complex.one_re]
  have hricci (x : ℂ × ℂ) : ricciPair g x a a = c x := by
    change a (ricciSharp g x (metricSharp g x a.toLinearMap)) = _
    erw [hsharp, CanonicalKahlerRicciCompatibility.roundFlat_ricciSharp]
    change (c x : ℂ).re + (0 : ℂ).re = _
    simp only [Complex.ofReal_re, Complex.zero_re, add_zero]
  have hpair0 : pair g 0 a a = 5 / 4 := by rw [hpair]; norm_num [c]
  have hricci0 : ricciPair g 0 a a = 1 / 4 := by rw [hricci]; norm_num [c]
  let β := unitBump (V := ℂ × ℂ)
  let aS : Section (E := ℂ × ℂ) (M := ℂ × ℂ) := fun x => β x • a
  have haS : Smooth aS := β.contDiff.contMDiff.smul_section (smooth_const_covector a)
  have hsup : sectionSupport aS ⊆ Metric.closedBall (0 : ℂ × ℂ) 1 :=
    localized_support (fun _ => a)
  let S := compactCovectorTensor g aS haS
    (isCompact_closedBall (0 : ℂ × ℂ) 1 |>.of_isClosed_subset isClosed_closure hsup)
  have hS : coreSection g S = aS := coreSection_compactCovectorTensor g aS haS _
  have hnear (z : ℂ × ℂ) (hz : ‖z‖ < (1 / 2 : ℝ)) : coreSection g S z = a := by
    rw [hS]
    change β z • a = a
    rw [β.one_of_mem_closedBall, one_smul]
    change dist z 0 ≤ 1 / 2
    simpa only [dist_zero_right] using hz.le
  have hr (x : ℂ × ℂ) : ricciPair g x (coreSection g S x) (coreSection g S x) =
      (β x) ^ 2 * c x := by
    rw [hS]
    change ricciPair g x (β x • a) (β x • a) = _
    erw [ricciPair_smul, hricci]
  have hpos : 0 < ∫ x, ricciPair g x (coreSection g S x) (coreSection g S x) ∂volume g := by
    let : (volume g).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure g
    apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℂ × ℂ))
    · have he : (fun x => ricciPair g x (coreSection g S x) (coreSection g S x)) =
          fun x => (β x) ^ 2 * c x := funext hr
      rw [he]
      exact ((β.contDiff (n := ⊤)).continuous.pow 2).mul
        (((continuous_const.add (Complex.continuous_normSq.comp continuous_fst)).pow 2).div_const 4)
    · exact integrable_core_ricciPair g S S
    · intro x
      change 0 ≤ ricciPair g x (coreSection g S x) (coreSection g S x)
      rw [hr]
      dsimp only [c]
      positivity
    · rw [hnear 0 (by norm_num), hricci0]
      norm_num
  refine ⟨hg, fiberContract g hg, ricciIntegralContract g hg, hpair0, hricci0,
    ?_, ?_, S, hnear, ?_, integrable_core_ricciPair g S S, hpos⟩
  · erw [CanonicalKahler.canonicalJ_model]
    change (Complex.I * Complex.I).re + (Complex.I * Complex.I).re = -2
    norm_num
  · rintro ⟨t, ht⟩
    have h1 := congrArg Prod.fst (ht ((1 : ℂ), 0))
    have h0 := congrArg Prod.snd (ht (0, (1 : ℂ)))
    erw [CanonicalKahlerRicciCompatibility.roundFlat_ricciSharp] at h1 h0
    have hr1 := congrArg Complex.re h1
    have hr0 := congrArg Complex.re h0
    norm_num at hr1 hr0
    linarith
  · rw [← tensorCovector_support, hS]
    exact hsup

/-- Every original genuine consumer is obtained from the same physical constructions. -/
theorem consumerContract : ConsumerContract :=
  ⟨flatCompactConsumer, curvedProductConsumer, dcSignConsumer, nullSpikeConsumer,
    zeroDimensionConsumer, emptyConsumer⟩

universe uE uM
/-- The entire original full theorem family, including every genuine consumer. -/
theorem fullContract : CanonicalCovectorJOriginal.FullContract.{uE,uM} :=
  ⟨fiberFamily, geometricFamily, consumerContract⟩

end DifferentialGeometry.ComplexDifferential.CanonicalCovectorJConsumers

namespace DifferentialGeometry.ComplexDifferential.CanonicalCovectorJ
universe uE uM
open CanonicalCovectorJOriginal
/-- The pointwise subfamily has no sigma-compact hypothesis. -/
def FiberFamily : Prop := CanonicalCovectorJOriginal.FiberFamily.{uE,uM}
/-- Full original geometry, native completion and actual measurable-quotient family. -/
def GeometricFamily : Prop := CanonicalCovectorJOriginal.GeometricFamily.{uE,uM}
/-- The native family preserves the complete original function and its universes. -/
theorem geometricFamily_identity :
    GeometricFamily.{uE,uM} = CanonicalCovectorJOriginal.GeometricFamily.{uE,uM} := rfl
end DifferentialGeometry.ComplexDifferential.CanonicalCovectorJ


namespace DifferentialGeometry.ComplexDifferential.CanonicalCovectorJ
universe uE uM
/-- The proposed native full family preserves every original consumer. -/
def FullContract : Prop :=
  FiberFamily.{uE,uM} ∧ GeometricFamily.{uE,uM} ∧ CanonicalCovectorJOriginal.ConsumerContract
/-- Entire original/native function identity, to be elaborated in the next phase. -/
theorem fullContract_identity : FullContract.{uE,uM} =
    CanonicalCovectorJOriginal.FullContract.{uE,uM} := rfl
end DifferentialGeometry.ComplexDifferential.CanonicalCovectorJ

namespace DifferentialGeometry.ComplexDifferential.CanonicalCovectorJ
universe uE uM
/-- The full unchanged native mirror follows from the entire produced original family. -/
theorem fullFamily : FullContract.{uE,uM} := CanonicalCovectorJConsumers.fullContract
end DifferentialGeometry.ComplexDifferential.CanonicalCovectorJ
