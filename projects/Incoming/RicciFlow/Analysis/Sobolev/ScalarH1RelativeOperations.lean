/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarH1NativeMultiplier
import RicciFlow.Analysis.Sobolev.ScalarH1Lattice
import Mathlib.Topology.Sequences

/-!
# Native scalar operations preserve relative H¹ domains

Support-preserving composition of genuine compact cores and their full native limits
preserve the existing closed relative domain. Native bounded-gradient multipliers
restrict canonically to that same submodule.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
/-- Scalar integration uses the actual native Borel structure. -/
private local instance : MeasurableSpace M := borel M
/-- The chosen measurable structure is Borel by definition. -/
private local instance : BorelSpace M := ⟨rfl⟩

private lemma relative_core_sequence (g : SmoothRiemannianMetric I M) (U : Set M)
    (a : TensorH1Compl g 0 0) (ha : a ∈ scalarRelativeFormDomain g U) :
    ∃ S : ℕ → SmoothCcTensorH1 g 0 0,
      (∀ n, tsupport (TensorRSField.scalar0 (S n).toCcTensor.toSection) ⊆ U) ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) := by
  classical
  rw [← SetLike.mem_coe, scalarRelativeFormDomain_coe] at ha
  obtain ⟨A, hA, hlim⟩ := mem_closure_iff_seq_limit.mp ha
  choose f hf hfc hU he using hA
  let S := fun n => (⟨SmoothCcTensor.ofScalar g (f n) (hf n) (hfc n)⟩ : SmoothCcTensorH1 g 0 0)
  refine ⟨S, ?_, ?_⟩
  · intro n
    simpa only [S, SmoothCcTensor.scalar0_ofScalar] using hU n
  · convert hlim using 1
    exact funext (fun n => (he n).symm)

private lemma core_mem_relative (g : SmoothRiemannianMetric I M) (U : Set M)
    (S : SmoothCcTensorH1 g 0 0)
    (hS : tsupport (TensorRSField.scalar0 S.toCcTensor.toSection) ⊆ U) :
    smoothToTensorH1Compl g 0 0 S ∈ scalarRelativeFormDomain g U :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨S, hS, rfl⟩)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private lemma comp_support (g : SmoothRiemannianMetric I M) (F : ℝ → ℝ)
    (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (S : SmoothCcTensorH1 g 0 0) :
    tsupport (TensorRSField.scalar0 (S.compScalar g F hF hF0).toCcTensor.toSection) ⊆
      tsupport (TensorRSField.scalar0 S.toCcTensor.toSection) := by
  rw [SmoothCcTensorH1.scalar0_compScalar]
  exact tsupport_comp_subset hF0 _

/-- Smooth zero-preserving composition stays in the original relative domain;
every genuine supported core sequence has the same native composition limit. -/
theorem exists_scalarH1_relative_smooth_comp (g : SmoothRiemannianMetric I M) (U : Set M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (K : ℝ≥0)
    (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) (a : TensorH1Compl g 0 0)
    (ha : a ∈ scalarRelativeFormDomain g U) :
  let μ := riemannianVolumeMeasure I M g
  ∃ (hp : MemLp (fun x => F (scalarH1ToL2 g a x)) 2 μ) (b : TensorH1Compl g 0 0),
    scalarH1ToL2 g b = hp.toLp (fun x => F (scalarH1ToL2 g a x)) ∧
    (∀ c : TensorH1Compl g 0 0,
      (fun x => scalarH1ToL2 g c x) =ᵐ[μ] (fun x => F (scalarH1ToL2 g a x)) → c = b) ∧
    (fun x => (scalarGlobalGradient g b x : E)) =ᵐ[μ]
      (fun x => (deriv F (scalarH1ToL2 g a x) • scalarGlobalGradient g a x : E)) ∧
    b ∈ scalarRelativeFormDomain g U ∧
    ∀ S : ℕ → SmoothCcTensorH1 g 0 0,
      (∀ n, tsupport (TensorRSField.scalar0 (S n).toCcTensor.toSection) ⊆ U) →
      Tendsto (fun n => smoothToTensorH1Compl g 0 0 (S n)) atTop (𝓝 a) →
      (∀ n, tsupport (TensorRSField.scalar0
        (SmoothCcTensorH1.compScalar g F hF hF0 (S n)).toCcTensor.toSection) ⊆ U) ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0
        (SmoothCcTensorH1.compScalar g F hF hF0 (S n))) atTop (𝓝 b) := by
  obtain ⟨hp, b, hc, hu, hg, _, _, _, _, _, _, hseq⟩ :=
    exists_scalarH1_smooth_comp g F hF hF0 K hK a
  have hs (S : ℕ → SmoothCcTensorH1 g 0 0)
      (hS : ∀ n, tsupport (TensorRSField.scalar0 (S n).toCcTensor.toSection) ⊆ U) (n : ℕ) :
      tsupport (TensorRSField.scalar0
        (SmoothCcTensorH1.compScalar g F hF hF0 (S n)).toCcTensor.toSection) ⊆ U :=
    (comp_support g F hF hF0 (S n)).trans (hS n)
  obtain ⟨S, hS, hlim⟩ := relative_core_sequence g U a ha
  have hb : b ∈ scalarRelativeFormDomain g U :=
    scalarRelativeFormDomain_mem_of_tendsto g U _ b
      (fun n => core_mem_relative g U _ (hs S hS n)) (hseq S hlim).1
  refine ⟨hp, b, hc, ?_, hg, hb, ?_⟩
  · intro c hh
    exact hu c (Lp.ext (hh.trans hp.coeFn_toLp.symm))
  · intro R hR hlimR
    exact ⟨hs R hR, (hseq R hlimR).1⟩

private lemma smooth_mem_of_class (g : SmoothRiemannianMetric I M) (U : Set M)
    (F : ℝ → ℝ) (hF : ContDiff ℝ ∞ F) (hF0 : F 0 = 0) (K : ℝ≥0)
    (hK : ∀ t, |deriv F t| ≤ (K : ℝ)) (a b : TensorH1Compl g 0 0)
    (ha : a ∈ scalarRelativeFormDomain g U)
    (hb : (fun x => scalarH1ToL2 g b x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => F (scalarH1ToL2 g a x))) : b ∈ scalarRelativeFormDomain g U := by
  obtain ⟨_, c, _, hu, _, hc, _⟩ :=
    exists_scalarH1_relative_smooth_comp g U F hF hF0 K hK a ha
  exact (hu b hb) ▸ hc

/-- The unique actual absolute scalar class retains membership in the original relative domain. -/
theorem scalarH1_abs_mem_relative (g : SmoothRiemannianMetric I M) (U : Set M)
    (a b : TensorH1Compl g 0 0) (ha : a ∈ scalarRelativeFormDomain g U)
    (hb : (fun x => scalarH1ToL2 g b x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => |scalarH1ToL2 g a x|)) : b ∈ scalarRelativeFormDomain g U := by
  obtain ⟨hp, r, B, hReg, hr, _, _, _, _, _, _, _, _, _, hB, hlim, _⟩ :=
    (exists_scalarH1_abs g a).2
  have hBn (n : ℕ) : B n ∈ scalarRelativeFormDomain g U := by
    have hd := scalarAbsRegularization_data (1 / ((n : ℝ) + 1)) (hB n).1
    apply smooth_mem_of_class g U _ hd.1 hd.2.1 1 (fun t => (hd.2.2 t).2) a (B n) ha
    rw [(hB n).2.1]
    exact (hReg n).coeFn_toLp
  have hm := scalarRelativeFormDomain_mem_of_tendsto g U B r hBn hlim
  have he : b = r := scalarH1ToL2_injective g (by
    rw [hr]
    exact Lp.ext (hb.trans hp.coeFn_toLp.symm))
  exact he ▸ hm

/-- Both native nonnegative parts preserve the existing relative submodule. -/
theorem scalarH1Parts_mem_relative (g : SmoothRiemannianMetric I M) (U : Set M)
    (a : TensorH1Compl g 0 0) (ha : a ∈ scalarRelativeFormDomain g U) :
    scalarH1PosPart g a ∈ scalarRelativeFormDomain g U ∧
    scalarH1NegPart g a ∈ scalarRelativeFormDomain g U := by
  obtain ⟨r, hr, hp, hn⟩ := scalarH1Parts_formula g a
  have hm := scalarH1_abs_mem_relative g U a r ha hr
  rw [hp, hn]
  exact ⟨(scalarRelativeFormDomain g U).smul_mem _
    ((scalarRelativeFormDomain g U).add_mem ha hm),
    (scalarRelativeFormDomain g U).smul_mem _ ((scalarRelativeFormDomain g U).sub_mem hm ha)⟩

/-- Native max and min preserve the same relative domain for both inputs. -/
theorem scalarH1Lattice_mem_relative (g : SmoothRiemannianMetric I M) (U : Set M)
    (a b : TensorH1Compl g 0 0) (ha : a ∈ scalarRelativeFormDomain g U)
    (hb : b ∈ scalarRelativeFormDomain g U) :
    scalarH1Max g a b ∈ scalarRelativeFormDomain g U ∧
    scalarH1Min g a b ∈ scalarRelativeFormDomain g U := by
  have hp := (scalarH1Parts_mem_relative g U (a - b)
    ((scalarRelativeFormDomain g U).sub_mem ha hb)).1
  exact ⟨(scalarRelativeFormDomain g U).add_mem hb hp,
    (scalarRelativeFormDomain g U).sub_mem ha hp⟩

/-- Every positive-radius native truncation stays in the original relative domain. -/
theorem scalarH1Truncation_mem_relative (g : SmoothRiemannianMetric I M) (U : Set M)
    (R : {R : ℝ // 0 < R}) (a : TensorH1Compl g 0 0)
    (ha : a ∈ scalarRelativeFormDomain g U) :
    scalarH1Truncation g R a ∈ scalarRelativeFormDomain g U := by
  obtain ⟨_, B, hReg, _, _, _, _, _, _, _, _, _, _, hB, hlim, _⟩ :=
    scalarH1Truncation_spec g R a
  apply scalarRelativeFormDomain_mem_of_tendsto g U B _ _ hlim
  intro n
  have hd := (scalarClipRegularization_data R R.property).2.1
    (1 / ((n : ℝ) + 1)) (hB n).1
  apply smooth_mem_of_class g U _ hd.1 hd.2.1 1 (fun t => (hd.2.2 t).1) a (B n) ha
  rw [(hB n).2.1]
  exact (hReg n).coeFn_toLp

/-- Actual bounded relative truncations recover the original element as a whole,
with all-index finite physical errors before the metric-L² limit. -/
theorem scalarH1Truncation_relative_tendsto (g : SmoothRiemannianMetric I M) (U : Set M)
    (a : TensorH1Compl g 0 0) (ha : a ∈ scalarRelativeFormDomain g U) :
  let μ := riemannianVolumeMeasure I M g
  let A := fun n : ℕ => scalarH1Truncation g ⟨(n : ℝ) + 1, by positivity⟩ a
  (∀ n, A n ∈ scalarRelativeFormDomain g U ∧
    (∀ᵐ x ∂μ, |scalarH1ToL2 g (A n) x| ≤ (n : ℝ) + 1) ∧
    Integrable (fun x => g.inner x
      (scalarGlobalGradient g (A n) x - scalarGlobalGradient g a x)
      (scalarGlobalGradient g (A n) x - scalarGlobalGradient g a x)) μ ∧
    MemLp (fun x => Real.sqrt (g.inner x
      (scalarGlobalGradient g (A n) x - scalarGlobalGradient g a x)
      (scalarGlobalGradient g (A n) x - scalarGlobalGradient g a x))) 2 μ) ∧
  Tendsto A atTop (𝓝 a) ∧
  Tendsto (fun n => eLpNorm (fun x => Real.sqrt (g.inner x
    (scalarGlobalGradient g (A n) x - scalarGlobalGradient g a x)
    (scalarGlobalGradient g (A n) x - scalarGlobalGradient g a x))) 2 μ) atTop (𝓝 0) := by
  have ht := scalarH1Truncation_tendsto g a
  refine ⟨?_, ht.2⟩
  intro n
  obtain ⟨_, _, _, _, _, hb, _⟩ :=
    scalarH1Truncation_spec g ⟨(n : ℝ) + 1, by positivity⟩ a
  exact ⟨scalarH1Truncation_mem_relative g U _ a ha, hb, ht.1 n⟩

/-- Multiplying an actual compact scalar lift equals the existing smooth multiplier
by that scalar applied to the native coefficient. -/
theorem scalarH1NativeMultiplier_apply_scalarLift (g : SmoothRiemannianMetric I M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ)
    (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) (ha : ∀ x, |φ x| ≤ A)
    (hd : ∀ x, Real.sqrt (g.inner x (gradFun g φ x) (gradFun g φ x)) ≤ D) :
    scalarH1NativeMultiplier g b B C hb hC
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g φ hφ hc⟩) =
      scalarH1Mul g φ hφ A D hA hD ha hd b := by
  let S : SmoothCcTensorH1 g 0 0 := ⟨SmoothCcTensor.ofScalar g φ hφ hc⟩
  have hs : (fun x => scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) x)
      =ᵐ[riemannianVolumeMeasure I M g] φ := by
    rw [scalarH1ToL2_smoothToTensorH1Compl]
    simpa only [S, SmoothCcTensor.scalar0_ofScalar] using
      (SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2).coeFn_toLp
  obtain ⟨hp, he⟩ := scalarH1Mul_scalar g φ hφ A D hA hD ha hd b
  apply scalarH1ToL2_injective g
  rw [he]
  apply Lp.ext
  filter_upwards [scalarH1NativeMultiplier_ae g b B C hb hC
    (smoothToTensorH1Compl g 0 0 S), hs, hp.coeFn_toLp] with x hx hy hz
  rw [hx, hy, hz]

/-- The actual native bounded-gradient multiplier preserves every existing relative domain. -/
theorem scalarH1NativeMultiplier_mem_relative (g : SmoothRiemannianMetric I M) (U : Set M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ))
    (a : TensorH1Compl g 0 0) (ha : a ∈ scalarRelativeFormDomain g U) :
    scalarH1NativeMultiplier g b B C hb hC a ∈ scalarRelativeFormDomain g U := by
  rw [← SetLike.mem_coe, scalarRelativeFormDomain_coe] at ha
  apply closure_minimal ?_
    ((isClosed_scalarRelativeFormDomain g U).preimage
      (scalarH1NativeMultiplier g b B C hb hC).continuous) ha
  rintro a ⟨φ, hφ, hc, hU, rfl⟩
  change scalarH1NativeMultiplier g b B C hb hC
    (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g φ hφ hc⟩) ∈
    scalarRelativeFormDomain g U
  obtain ⟨A, D, hA, hD, hval, hgrad⟩ := exists_scalarH1Mul_bounds_of_compactSupport g φ hφ hc
  rw [scalarH1NativeMultiplier_apply_scalarLift g b B C hb hC φ hφ hc A D hA hD hval hgrad]
  exact scalarH1Mul_mem_relative g φ hφ A D hA hD hval hgrad U hU b

/-- Canonical restriction of the actual multiplier to the existing relative-domain submodule. -/
def scalarH1RelativeMultiplier (g : SmoothRiemannianMetric I M) (U : Set M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ)) :
    scalarRelativeFormDomain g U →L[ℝ] scalarRelativeFormDomain g U :=
  (scalarH1NativeMultiplier g b B C hb hC).restrict
    (scalarH1NativeMultiplier_mem_relative g U b B C hb hC)

/-- The restricted operator has the actual inclusion diagram, inherited bound,
and uniqueness among continuous linear maps with that inclusion law. -/
theorem scalarH1RelativeMultiplier_spec (g : SmoothRiemannianMetric I M) (U : Set M)
    (b : TensorH1Compl g 0 0) (B C : ℝ≥0)
    (hb : ∀ᵐ x ∂riemannianVolumeMeasure I M g, |scalarH1ToL2 g b x| ≤ (B : ℝ))
    (hC : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      Real.sqrt (g.inner x (scalarGlobalGradient g b x) (scalarGlobalGradient g b x)) ≤ (C : ℝ)) :
  let L := scalarH1NativeMultiplier g b B C hb hC
  let R := scalarH1RelativeMultiplier g U b B C hb hC
  (∀ a : scalarRelativeFormDomain g U, (R a : TensorH1Compl g 0 0) = L a) ∧
  (scalarRelativeFormDomain g U).subtypeL.comp R =
    L.comp (scalarRelativeFormDomain g U).subtypeL ∧
  (∀ a : scalarRelativeFormDomain g U,
    ‖R a‖ ^ 2 ≤ 2 * ((B : ℝ) ^ 2 + (C : ℝ) ^ 2) * ‖a‖ ^ 2) ∧
  ∀ R' : scalarRelativeFormDomain g U →L[ℝ] scalarRelativeFormDomain g U,
    (∀ a : scalarRelativeFormDomain g U, (R' a : TensorH1Compl g 0 0) = L a) → R' = R := by
  refine ⟨fun _ => rfl, rfl, ?_, ?_⟩
  · intro a
    exact scalarH1NativeMultiplier_norm_sq_le g b B C hb hC a
  · intro R' hR'
    ext a
    exact hR' a

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
