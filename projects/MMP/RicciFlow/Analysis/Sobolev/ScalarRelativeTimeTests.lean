/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeCountableCore
import RicciFlow.Analysis.Sobolev.ScalarRelativeForm
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Supported finite spatial tests for native relative scalar time paths

One supported countable scalar family and its canonical orthogonal projections
approximate every C¹ path and its derivative uniformly on compact time sets.
Finite stages have smooth scalar representatives on a literal common compact
spatial support, actual temporal derivatives, physical coefficient-one pairings,
and integrable native, scalar L², and nonnegative residual-energy errors.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Literal finite-generator spatial support, independent of every time path. -/
def scalarRelativeTimeCompactSupport (v : ℕ → M → ℝ) (n : ℕ) : Set M :=
  ⋃ i : Fin n, tsupport (v i)

/-- Point evaluation is continuous ONLY after restricting to the actual finite-dimensional span.
This construction assumes no norm or continuous-operator structure on M → ℝ. -/
def scalarRelativeTimeEval (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (n : ℕ) (J : scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ)) (x : M) :
    scalarRelativeCountableSpan g D v hv n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.proj x).comp J)

/-- Literal finite-stage raw scalar of a native relative time path. -/
def scalarRelativeTimeStage (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (n : ℕ) (u : ℝ → scalarRelativeFormDomain g D) (t : ℝ) (x : M) : ℝ :=
  J n (scalarRelativeCountableProjection g D v hv n (u t)) x

/-- Literal raw derivative stage; no second-time-derivative assertion is made. -/
def scalarRelativeTimeStageDerivative (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (n : ℕ) (u : ℝ → scalarRelativeFormDomain g D) (t : ℝ) (x : M) : ℝ :=
  J n (scalarRelativeCountableProjection g D v hv n (deriv u t)) x


omit [T2Space M] [SigmaCompactSpace M] in
private lemma compact_time_support (v : ℕ → M → ℝ)
    (hv : ∀ i, HasCompactSupport (v i)) (n : ℕ) :
    IsCompact (scalarRelativeTimeCompactSupport v n) :=
  isCompact_iUnion fun i : Fin n => hv i

private lemma projection_uniform_compact
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : ℕ → Submodule ℝ V) [∀ n, (P n).HasOrthogonalProjection]
    (hmono : Monotone P) (w : ℝ → V) (hw : Continuous w)
    (hlim : ∀ t, Tendsto (fun n => (P n).starProjection (w t)) atTop (𝓝 (w t)))
    {T : Set ℝ} (hT : IsCompact T) :
    TendstoUniformlyOn (fun n t => (P n).starProjection (w t)) w atTop T := by
  have hnorm : TendstoUniformlyOn
      (fun n t => ‖w t - (P n).starProjection (w t)‖) (fun _ => 0) atTop T := by
    apply Antitone.tendstoUniformlyOn_of_forall_tendsto hT
    · intro n
      exact (hw.sub ((P n).starProjection.continuous.comp hw)).norm.continuousOn
    · intro t ht m n hmn
      simp only [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]
      exact Metric.infDist_le_infDist_of_subset (hmono hmn) ⟨0, (P m).zero_mem⟩
    · exact continuous_const.continuousOn
    · intro t ht
      simpa only [sub_self, norm_zero] using
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => w t) atTop (𝓝 (w t))).sub (hlim t)).norm
  rw [Metric.tendstoUniformlyOn_iff] at hnorm ⊢
  intro ε hε
  filter_upwards [hnorm ε hε] with n hn t ht
  rw [dist_eq_norm]
  simpa [Real.dist_eq] using hn t ht

private lemma realization_prefix_support (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (n : ℕ) (J : scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (J b))
    (hmem : ∀ b, MemLp (J b) 2 (riemannianVolumeMeasure I M g))
    (hclass : ∀ b : scalarRelativeCountableSpan g D v hv n,
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem b).toLp (J b))
    (b : scalarRelativeCountableSpan g D v hv n) :
    tsupport (J b) ⊆ scalarRelativeTimeCompactSupport v n := by
  let : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  have hgen (i : Fin n) :
      J ⟨scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2,
        Submodule.subset_span (Set.mem_range_self i)⟩ = v i := by
    let S : SmoothCcTensorH1 g 0 0 :=
      ⟨SmoothCcTensor.ofScalar g (v i) (hv i).1 (hv i).2.1⟩
    have hvi : MemLp (v i) 2 (riemannianVolumeMeasure I M g) := by
      simpa only [S, SmoothCcTensor.scalar0_ofScalar] using
        SmoothCcTensor.memLp_scalar0 g S.toCcTensor 2
    apply MeasureTheory.Measure.eq_of_ae_eq (μ := riemannianVolumeMeasure I M g) ?_
      (hJ _).continuous (hv i).1.continuous
    apply ((hmem _).toLp_eq_toLp_iff hvi).mp
    rw [← hclass]
    change scalarH1ToL2 g (smoothToTensorH1Compl g 0 0 S) = _
    simpa only [S, SmoothCcTensor.scalar0_ofScalar] using
      scalarH1ToL2_smoothToTensorH1Compl g S
  rcases b with ⟨b, hb⟩
  change tsupport (J ⟨b, hb⟩) ⊆ scalarRelativeTimeCompactSupport v n
  induction hb using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩
    rw [hgen]
    exact Set.subset_iUnion (fun i : Fin n => tsupport (v i)) i
  | zero =>
    change tsupport (J 0) ⊆ _
    rw [map_zero]
    simp
  | add x y hx hy hxi hyi =>
    change tsupport (J ((⟨x, hx⟩ : scalarRelativeCountableSpan g D v hv n) +
      (⟨y, hy⟩ : scalarRelativeCountableSpan g D v hv n))) ⊆ _
    rw [map_add]
    exact (tsupport_add _ _).trans (Set.union_subset hxi hyi)
  | smul r x hx hxi =>
    change tsupport (J (r • (⟨x, hx⟩ : scalarRelativeCountableSpan g D v hv n))) ⊆ _
    rw [map_smul]
    exact (tsupport_smul_subset_right (fun _ : M => r) (J ⟨x, hx⟩)).trans hxi

private lemma linear_time_path
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →L[ℝ] W) (u : ℝ → V) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun t => f (u t)) ∧
    (∀ t, HasDerivAt (fun s => f (u s)) (f (deriv u t)) t) ∧
    Continuous (fun t => f (deriv u t)) := by
  exact ⟨f.contDiff.comp hu,
    (fun t => f.hasFDerivAt.comp_hasDerivAt t ((hu.differentiable (by norm_num)) t).hasDerivAt),
    f.continuous.comp hu.continuous_deriv_one⟩

private lemma uniform_nonneg_squeeze {T : Set ℝ} {f h : ℕ → ℝ → ℝ}
    (hf : ∀ n t, 0 ≤ f n t) (hfh : ∀ n t, f n t ≤ h n t)
    (hh : TendstoUniformlyOn h (fun _ => 0) atTop T) :
    TendstoUniformlyOn f (fun _ => 0) atTop T := by
  rw [Metric.tendstoUniformlyOn_iff] at hh ⊢
  intro ε hε
  filter_upwards [hh ε hε] with n hn t ht
  have ha : |h n t| < ε := by simpa [Real.dist_eq] using hn t ht
  simpa [Real.dist_eq, abs_of_nonneg (hf n t)] using
    lt_of_le_of_lt (hfh n t) (lt_of_le_of_lt (le_abs_self _) ha)

private lemma uniform_zero_integral {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ n, IntegrableOn (f n) (Icc a b) (volume : Measure ℝ))
    (hlim : TendstoUniformlyOn f (fun _ => 0) atTop (Icc a b)) :
    Tendsto (fun n => ∫ t in Icc a b, f n t ∂(volume : Measure ℝ)) atTop (𝓝 0) := by
  have hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      ∀ᵐ t ∂(volume.restrict (Icc a b)), ‖f n t‖ ≤ C := by
    refine ⟨1, ?_⟩
    have h := (Metric.tendstoUniformlyOn_iff.mp hlim) 1 zero_lt_one
    filter_upwards [h] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact le_of_lt (by simpa [Real.dist_eq] using hn t ht)
  simpa only [integral_zero] using
    tendsto_integral_filter_of_norm_le_const (f := fun _ : ℝ => (0 : ℝ))
      (Eventually.of_forall fun n => (hf n).aestronglyMeasurable) hbound
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact hlim.tendsto_at ht)


private def finiteTimeProperties (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g)) : Prop :=
  let Q := scalarRelativeFormDomain g D
  let P := scalarRelativeCountableSpan g D v hv
  (scalarRelativeTimeCompactSupport v 0 = ∅) ∧
  (∀ n, IsCompact (scalarRelativeTimeCompactSupport v n) ∧
    scalarRelativeTimeCompactSupport v n ⊆ D) ∧
  (∀ n (b : P n), tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n) ∧
  ∀ u : ℝ → Q, ContDiff ℝ 1 u →
    let q : ∀ n, ℝ → P n := fun n t => scalarRelativeCountableProjection g D v hv n (u t)
    let qd : ∀ n, ℝ → P n := fun n t =>
      scalarRelativeCountableProjection g D v hv n (deriv u t)
    let F : ℕ → ℝ → M → ℝ := fun n => scalarRelativeTimeStage g D v hv J n u
    let Fp : ℕ → ℝ → M → ℝ := fun n => scalarRelativeTimeStageDerivative g D v hv J n u
    let e : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
      (u t : TensorH1Compl g 0 0) - (((q n t) : Q) : TensorH1Compl g 0 0)
    let ed : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
      ((deriv u t : Q) : TensorH1Compl g 0 0) - (((qd n t) : Q) : TensorH1Compl g 0 0)
    let L : ℕ → ℝ → ℝ := fun n t =>
      ‖scalarH1ToL2 g (u t : TensorH1Compl g 0 0) -
        (hmem n (q n t)).toLp (F n t)‖ ^ 2
    let Ld : ℕ → ℝ → ℝ := fun n t =>
      ‖scalarH1ToL2 g ((deriv u t : Q) : TensorH1Compl g 0 0) -
        (hmem n (qd n t)).toLp (Fp n t)‖ ^ 2
    (∀ n, ContDiff ℝ 1 (fun t => ((q n t) : Q))) ∧
    (∀ n t, HasDerivAt (fun s => ((q n s) : Q)) ((qd n t) : Q) t) ∧
    (∀ n, Continuous (fun t => ((qd n t) : Q))) ∧
    (∀ n x, ContDiff ℝ 1 (fun t => F n t x)) ∧
    (∀ n x t, HasDerivAt (fun s => F n s x) (Fp n t x) t) ∧
    (∀ n x t, deriv (fun s => F n s x) t = Fp n t x) ∧
    (∀ n x, Continuous (fun t => Fp n t x)) ∧
    (∀ n, ContDiff ℝ 1 (fun t => (hmem n (q n t)).toLp (F n t))) ∧
    (∀ n t, HasDerivAt (fun s => (hmem n (q n s)).toLp (F n s))
      ((hmem n (qd n t)).toLp (Fp n t)) t) ∧
    (∀ n t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n t) ∧ HasCompactSupport (F n t) ∧
      tsupport (F n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    (∀ n t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (Fp n t) ∧ HasCompactSupport (Fp n t) ∧
      tsupport (Fp n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    (∀ n t, smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (F n t) (hJ n (q n t)).1 (hJ n (q n t)).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = (((q n t) : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n t, smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (Fp n t) (hJ n (qd n t)).1 (hJ n (qd n t)).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = (((qd n t) : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n t, scalarH1ToL2 g (((q n t) : Q) : TensorH1Compl g 0 0) =
      (hmem n (q n t)).toLp (F n t)) ∧
    (∀ n t, scalarH1ToL2 g (((qd n t) : Q) : TensorH1Compl g 0 0) =
      (hmem n (qd n t)).toLp (Fp n t)) ∧
    (∀ n t, 0 ≤ scalarMinimalEnergy g (e n t) (e n t)) ∧
    (∀ n t, 0 ≤ scalarMinimalEnergy g (ed n t) (ed n t)) ∧
    (∀ n t, ‖e n t‖ ^ 2 = L n t + scalarMinimalEnergy g (e n t) (e n t)) ∧
    (∀ n t, ‖ed n t‖ ^ 2 = Ld n t + scalarMinimalEnergy g (ed n t) (ed n t)) ∧
    (∀ n x, tsupport (fun t => F n t x) ⊆ tsupport u ∧
      tsupport (fun t => Fp n t x) ⊆ tsupport u) ∧
    (HasCompactSupport u → ∀ n x,
      HasCompactSupport (fun t => F n t x) ∧ HasCompactSupport (fun t => Fp n t x)) ∧
    (∀ a b : ℝ, tsupport u ⊆ Ioo a b → ∀ n x,
      F n a x = 0 ∧ Fp n a x = 0 ∧ F n b x = 0 ∧ Fp n b x = 0) ∧
    ∀ a b : ℝ,
      (∀ n,
        IntegrableOn (fun t => ‖e n t‖ ^ 2) (Icc a b) (volume : Measure ℝ) ∧
        IntegrableOn (fun t => ‖ed n t‖ ^ 2) (Icc a b) (volume : Measure ℝ) ∧
        IntegrableOn (L n) (Icc a b) (volume : Measure ℝ) ∧
        IntegrableOn (Ld n) (Icc a b) (volume : Measure ℝ) ∧
        IntegrableOn (fun t => scalarMinimalEnergy g (e n t) (e n t))
          (Icc a b) (volume : Measure ℝ) ∧
        IntegrableOn (fun t => scalarMinimalEnergy g (ed n t) (ed n t))
          (Icc a b) (volume : Measure ℝ)) ∧
      (∀ n,
        (∫ t in Icc a b, ‖e n t‖ ^ 2 ∂(volume : Measure ℝ)) =
          (∫ t in Icc a b, L n t ∂(volume : Measure ℝ)) +
          ∫ t in Icc a b, scalarMinimalEnergy g (e n t) (e n t) ∂(volume : Measure ℝ)) ∧
      (∀ n,
        (∫ t in Icc a b, ‖ed n t‖ ^ 2 ∂(volume : Measure ℝ)) =
          (∫ t in Icc a b, Ld n t ∂(volume : Measure ℝ)) +
          ∫ t in Icc a b, scalarMinimalEnergy g (ed n t) (ed n t) ∂(volume : Measure ℝ))

private lemma finite_time_properties (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g))
    (hcom : ∀ n (b : scalarRelativeCountableSpan g D v hv n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0))
    (hclass : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem n b).toLp (J n b)) : finiteTimeProperties g D v hv J hJ hmem := by
  let Q := scalarRelativeFormDomain g D
  let P := scalarRelativeCountableSpan g D v hv
  let proj := scalarRelativeCountableProjection g D v hv
  have hs (n : ℕ) (b : P n) : tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n :=
    realization_prefix_support g D v hv n (J n) (fun b => (hJ n b).1) (hmem n) (hclass n) b
  refine ⟨by simp [scalarRelativeTimeCompactSupport], ?_, hs, ?_⟩
  · intro n
    refine ⟨compact_time_support v (fun i => (hv i).2.1) n, ?_⟩
    exact Set.iUnion_subset fun i => (hv i).2.2
  intro u hu
  let q : ∀ n, ℝ → P n := fun n t => proj n (u t)
  let qd : ∀ n, ℝ → P n := fun n t => proj n (deriv u t)
  let F : ℕ → ℝ → M → ℝ := fun n t => J n (q n t)
  let Fp : ℕ → ℝ → M → ℝ := fun n t => J n (qd n t)
  let e : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
    (u t : TensorH1Compl g 0 0) - ((q n t : Q) : TensorH1Compl g 0 0)
  let ed : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
    ((deriv u t : Q) : TensorH1Compl g 0 0) - ((qd n t : Q) : TensorH1Compl g 0 0)
  let L : ℕ → ℝ → ℝ := fun n t =>
    ‖scalarH1ToL2 g (u t : TensorH1Compl g 0 0) - (hmem n (q n t)).toLp (F n t)‖ ^ 2
  let Ld : ℕ → ℝ → ℝ := fun n t =>
    ‖scalarH1ToL2 g ((deriv u t : Q) : TensorH1Compl g 0 0) -
      (hmem n (qd n t)).toLp (Fp n t)‖ ^ 2
  let p : ∀ n, Q →L[ℝ] Q := fun n => (P n).subtypeL.comp (proj n)
  let f : ℕ → M → Q →L[ℝ] ℝ := fun n x =>
    (scalarRelativeTimeEval g D v hv n (J n) x).comp (proj n)
  let c : ℕ → Q →L[ℝ] Lp ℝ 2 (riemannianVolumeMeasure I M g) := fun n =>
    (scalarH1ToL2 g).comp ((scalarRelativeFormDomain g D).subtypeL.comp (p n))
  have hq n := linear_time_path (p n) u hu
  have hf n x := linear_time_path (f n x) u hu
  have hc n := linear_time_path (c n) u hu
  have heq n : Continuous (e n) :=
    ((scalarRelativeFormDomain g D).subtypeL.continuous.comp hu.continuous).sub
      ((scalarRelativeFormDomain g D).subtypeL.continuous.comp (hq n).1.continuous)
  have hed n : Continuous (ed n) :=
    ((scalarRelativeFormDomain g D).subtypeL.continuous.comp hu.continuous_deriv_one).sub
      ((scalarRelativeFormDomain g D).subtypeL.continuous.comp (hq n).2.2)
  have hL n t : L n t = ‖scalarH1ToL2 g (e n t)‖ ^ 2 := by
    dsimp only [L, F]
    rw [← hclass]
    rw [map_sub]
  have hLd n t : Ld n t = ‖scalarH1ToL2 g (ed n t)‖ ^ 2 := by
    dsimp only [Ld, Fp]
    rw [← hclass]
    rw [map_sub]
  have hE n : Continuous (fun t => scalarMinimalEnergy g (e n t) (e n t)) :=
    ((scalarMinimalEnergy g).continuous.comp (heq n)).clm_apply (heq n)
  have hEd n : Continuous (fun t => scalarMinimalEnergy g (ed n t) (ed n t)) :=
    ((scalarMinimalEnergy g).continuous.comp (hed n)).clm_apply (hed n)
  have hLi n : Continuous (L n) := by
    rw [show L n = (fun t => ‖scalarH1ToL2 g (e n t)‖ ^ 2) from funext (hL n)]
    exact ((scalarH1ToL2 g).continuous.comp (heq n)).norm.pow 2
  have hLdi n : Continuous (Ld n) := by
    rw [show Ld n = (fun t => ‖scalarH1ToL2 g (ed n t)‖ ^ 2) from funext (hLd n)]
    exact ((scalarH1ToL2 g).continuous.comp (hed n)).norm.pow 2
  have hnorm n t : ‖e n t‖ ^ 2 = L n t + scalarMinimalEnergy g (e n t) (e n t) := by
    rw [hL]
    exact (norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (e n t)).symm
  have hnormd n t : ‖ed n t‖ ^ 2 = Ld n t + scalarMinimalEnergy g (ed n t) (ed n t) := by
    rw [hLd]
    exact (norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (ed n t)).symm
  have hts (w : ℝ → Q) n x : tsupport (fun t => f n x (w t)) ⊆ tsupport w := by
    apply closure_mono
    intro t ht hz
    exact ht (by simp only [hz, map_zero])
  have htsu n x : tsupport (fun t => F n t x) ⊆ tsupport u ∧
      tsupport (fun t => Fp n t x) ⊆ tsupport u :=
    ⟨hts u n x, (hts (deriv u) n x).trans tsupport_deriv_subset⟩
  refine ⟨(fun n => (hq n).1), (fun n => (hq n).2.1), (fun n => (hq n).2.2),
    (fun n x => (hf n x).1), (fun n x => (hf n x).2.1),
    (fun n x t => ((hf n x).2.1 t).deriv), (fun n x => (hf n x).2.2),
    ?_, ?_, (fun n t => ⟨(hJ n (q n t)).1, (hJ n (q n t)).2.1, hs n (q n t)⟩),
    (fun n t => ⟨(hJ n (qd n t)).1, (hJ n (qd n t)).2.1, hs n (qd n t)⟩),
    (fun n t => hcom n (q n t)), (fun n t => hcom n (qd n t)),
    (fun n t => hclass n (q n t)), (fun n t => hclass n (qd n t)),
    (fun n t => scalarMinimalEnergy_nonneg g (e n t)),
    (fun n t => scalarMinimalEnergy_nonneg g (ed n t)), hnorm, hnormd,
    htsu, ?_, ?_, ?_⟩
  · intro n
    convert (hc n).1 using 1
    funext t
    exact (hclass n (q n t)).symm
  · intro n t
    convert (hc n).2.1 t using 1
    · funext s
      exact (hclass n (q n s)).symm
    · exact (hclass n (qd n t)).symm
  · intro hucomp n x
    exact ⟨hucomp.of_isClosed_subset isClosed_closure (htsu n x).1,
      hucomp.of_isClosed_subset isClosed_closure (htsu n x).2⟩
  · intro a b hinside n x
    have ha : a ∉ tsupport u := fun ht => (lt_irrefl a) (hinside ht).1
    have hb : b ∉ tsupport u := fun ht => (lt_irrefl b) (hinside ht).2
    exact ⟨image_eq_zero_of_notMem_tsupport (f := fun t => F n t x)
        (fun ht => ha ((htsu n x).1 ht)),
      image_eq_zero_of_notMem_tsupport (f := fun t => Fp n t x) (fun ht => ha ((htsu n x).2 ht)),
      image_eq_zero_of_notMem_tsupport (f := fun t => F n t x) (fun ht => hb ((htsu n x).1 ht)),
      image_eq_zero_of_notMem_tsupport (f := fun t => Fp n t x) (fun ht => hb ((htsu n x).2 ht))⟩
  · intro a b
    have hi n : IntegrableOn (L n) (Icc a b) (volume : Measure ℝ) := (hLi n).integrableOn_Icc
    have hdi n : IntegrableOn (Ld n) (Icc a b) (volume : Measure ℝ) := (hLdi n).integrableOn_Icc
    have hei n : IntegrableOn (fun t => scalarMinimalEnergy g (e n t) (e n t))
        (Icc a b) (volume : Measure ℝ) := (hE n).integrableOn_Icc
    have hedi n : IntegrableOn (fun t => scalarMinimalEnergy g (ed n t) (ed n t))
        (Icc a b) (volume : Measure ℝ) := (hEd n).integrableOn_Icc
    refine ⟨(fun n => ⟨((heq n).norm.pow 2).integrableOn_Icc,
      ((hed n).norm.pow 2).integrableOn_Icc, hi n, hdi n, hei n, hedi n⟩), ?_, ?_⟩
    · intro n
      exact (integral_congr_ae (Eventually.of_forall (hnorm n))).trans
        (integral_add (hi n) (hei n))
    · intro n
      exact (integral_congr_ae (Eventually.of_forall (hnormd n))).trans
        (integral_add (hdi n) (hedi n))

private lemma uniform_relative_errors (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g))
    (hclass : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem n b).toLp (J n b))
    (hmono : Monotone (scalarRelativeCountableSpan g D v hv))
    (hlim : ∀ A : scalarRelativeFormDomain g D,
      Tendsto (fun n => ((scalarRelativeCountableProjection g D v hv n A) :
        scalarRelativeFormDomain g D)) atTop (𝓝 A))
    (w : ℝ → scalarRelativeFormDomain g D) (hw : Continuous w)
    {T : Set ℝ} (hT : IsCompact T) :
    let Q := scalarRelativeFormDomain g D
    let q := fun n t => scalarRelativeCountableProjection g D v hv n (w t)
    let e := fun n t => (w t : TensorH1Compl g 0 0) - ((q n t : Q) : TensorH1Compl g 0 0)
    let L := fun n t => ‖scalarH1ToL2 g (w t : TensorH1Compl g 0 0) -
      (hmem n (q n t)).toLp (J n (q n t))‖ ^ 2
    TendstoUniformlyOn (fun n t => ((q n t) : Q)) w atTop T ∧
    TendstoUniformlyOn (fun n t => (hmem n (q n t)).toLp (J n (q n t)))
      (fun t => scalarH1ToL2 g (w t : TensorH1Compl g 0 0)) atTop T ∧
    TendstoUniformlyOn (fun n t => ‖e n t‖ ^ 2) (fun _ => (0 : ℝ)) atTop T ∧
    TendstoUniformlyOn L (fun _ => (0 : ℝ)) atTop T ∧
    TendstoUniformlyOn (fun n t => scalarMinimalEnergy g (e n t) (e n t))
      (fun _ => (0 : ℝ)) atTop T := by
  let Q := scalarRelativeFormDomain g D
  let P := scalarRelativeCountableSpan g D v hv
  let q := fun n t => scalarRelativeCountableProjection g D v hv n (w t)
  let e := fun n t => (w t : TensorH1Compl g 0 0) - ((q n t : Q) : TensorH1Compl g 0 0)
  let L := fun n t => ‖scalarH1ToL2 g (w t : TensorH1Compl g 0 0) -
    (hmem n (q n t)).toLp (J n (q n t))‖ ^ 2
  let : ∀ n, CompleteSpace (P n) := fun n => FiniteDimensional.complete ℝ (P n)
  let : ∀ n, (P n).HasOrthogonalProjection := fun n => .ofCompleteSpace (P n)
  have hq : TendstoUniformlyOn (fun n t => (q n t : Q)) w atTop T :=
    projection_uniform_compact P hmono w hw (fun t => hlim (w t)) hT
  have hn : TendstoUniformlyOn (fun n t => ‖e n t‖) (fun _ => (0 : ℝ)) atTop T := by
    rw [Metric.tendstoUniformlyOn_iff] at hq ⊢
    intro ε hε
    filter_upwards [hq ε hε] with n h t ht
    simpa [Real.dist_eq, dist_eq_norm] using h t ht
  have hn2 : TendstoUniformlyOn (fun n t => ‖e n t‖ ^ 2) (fun _ => (0 : ℝ)) atTop T := by
    rw [Metric.tendstoUniformlyOn_iff] at hn ⊢
    intro ε hε
    filter_upwards [hn (min 1 ε) (lt_min zero_lt_one hε)] with n h t ht
    have hb : ‖e n t‖ < min 1 ε := by simpa [Real.dist_eq] using h t ht
    have hb1 : ‖e n t‖ < 1 := lt_of_lt_of_le hb (min_le_left _ _)
    have hbε : ‖e n t‖ < ε := lt_of_lt_of_le hb (min_le_right _ _)
    have hs : ‖e n t‖ ^ 2 < ε := by nlinarith [norm_nonneg (e n t)]
    simpa [Real.dist_eq] using hs
  have hLp : TendstoUniformlyOn (fun n t => (hmem n (q n t)).toLp (J n (q n t)))
      (fun t => scalarH1ToL2 g (w t : TensorH1Compl g 0 0)) atTop T := by
    rw [Metric.tendstoUniformlyOn_iff] at hq ⊢
    intro ε hε
    filter_upwards [hq ε hε] with n h t ht
    rw [← hclass, dist_eq_norm, ← map_sub]
    exact lt_of_le_of_lt (norm_scalarH1ToL2_apply_le g (e n t))
      (by simpa [dist_eq_norm] using h t ht)
  have hL n t : L n t = ‖scalarH1ToL2 g (e n t)‖ ^ 2 := by
    dsimp only [L]
    rw [← hclass, map_sub]
  have hLle n t : L n t ≤ ‖e n t‖ ^ 2 := by
    rw [hL]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_scalarH1ToL2_apply_le g (e n t)) 2
  have hEle n t : scalarMinimalEnergy g (e n t) (e n t) ≤ ‖e n t‖ ^ 2 := by
    have h := norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (e n t)
    nlinarith [sq_nonneg ‖scalarH1ToL2 g (e n t)‖]
  exact ⟨hq, hLp, hn2, uniform_nonneg_squeeze (fun n t => sq_nonneg _) hLle hn2,
    uniform_nonneg_squeeze (fun n t => scalarMinimalEnergy_nonneg g (e n t)) hEle hn2⟩



private def denseTimeProperties (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g)) : Prop :=
  let Q := scalarRelativeFormDomain g D
  let P := scalarRelativeCountableSpan g D v hv
  (scalarRelativeTimeCompactSupport v 0 = ∅) ∧
  (∀ n, IsCompact (scalarRelativeTimeCompactSupport v n) ∧
    scalarRelativeTimeCompactSupport v n ⊆ D) ∧
  (∀ n (b : P n), tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n) ∧
  ∀ u : ℝ → Q, ContDiff ℝ 1 u →
    let q : ∀ n, ℝ → P n := fun n t => scalarRelativeCountableProjection g D v hv n (u t)
    let qd : ∀ n, ℝ → P n := fun n t =>
      scalarRelativeCountableProjection g D v hv n (deriv u t)
    let F : ℕ → ℝ → M → ℝ := fun n => scalarRelativeTimeStage g D v hv J n u
    let Fp : ℕ → ℝ → M → ℝ := fun n => scalarRelativeTimeStageDerivative g D v hv J n u
    let e : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
      (u t : TensorH1Compl g 0 0) - (((q n t) : Q) : TensorH1Compl g 0 0)
    let ed : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
      ((deriv u t : Q) : TensorH1Compl g 0 0) - (((qd n t) : Q) : TensorH1Compl g 0 0)
    let L : ℕ → ℝ → ℝ := fun n t =>
      ‖scalarH1ToL2 g (u t : TensorH1Compl g 0 0) -
        (hmem n (q n t)).toLp (F n t)‖ ^ 2
    let Ld : ℕ → ℝ → ℝ := fun n t =>
      ‖scalarH1ToL2 g ((deriv u t : Q) : TensorH1Compl g 0 0) -
        (hmem n (qd n t)).toLp (Fp n t)‖ ^ 2
    (∀ n, ContDiff ℝ 1 (fun t => ((q n t) : Q))) ∧
    (∀ n t, HasDerivAt (fun s => ((q n s) : Q)) ((qd n t) : Q) t) ∧
    (∀ n, Continuous (fun t => ((qd n t) : Q))) ∧
    (∀ n x, ContDiff ℝ 1 (fun t => F n t x)) ∧
    (∀ n x t, HasDerivAt (fun s => F n s x) (Fp n t x) t) ∧
    (∀ n x t, deriv (fun s => F n s x) t = Fp n t x) ∧
    (∀ n x, Continuous (fun t => Fp n t x)) ∧
    (∀ n, ContDiff ℝ 1 (fun t => (hmem n (q n t)).toLp (F n t))) ∧
    (∀ n t, HasDerivAt (fun s => (hmem n (q n s)).toLp (F n s))
      ((hmem n (qd n t)).toLp (Fp n t)) t) ∧
    (∀ n t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n t) ∧ HasCompactSupport (F n t) ∧
      tsupport (F n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    (∀ n t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (Fp n t) ∧ HasCompactSupport (Fp n t) ∧
      tsupport (Fp n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    (∀ n t, smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (F n t) (hJ n (q n t)).1 (hJ n (q n t)).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = (((q n t) : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n t, smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (Fp n t) (hJ n (qd n t)).1 (hJ n (qd n t)).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = (((qd n t) : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n t, scalarH1ToL2 g (((q n t) : Q) : TensorH1Compl g 0 0) =
      (hmem n (q n t)).toLp (F n t)) ∧
    (∀ n t, scalarH1ToL2 g (((qd n t) : Q) : TensorH1Compl g 0 0) =
      (hmem n (qd n t)).toLp (Fp n t)) ∧
    (∀ n t, 0 ≤ scalarMinimalEnergy g (e n t) (e n t)) ∧
    (∀ n t, 0 ≤ scalarMinimalEnergy g (ed n t) (ed n t)) ∧
    (∀ n t, ‖e n t‖ ^ 2 = L n t + scalarMinimalEnergy g (e n t) (e n t)) ∧
    (∀ n t, ‖ed n t‖ ^ 2 = Ld n t + scalarMinimalEnergy g (ed n t) (ed n t)) ∧
    (∀ T : Set ℝ, IsCompact T →
      TendstoUniformlyOn (fun n t => ((q n t) : Q)) u atTop T ∧
      TendstoUniformlyOn (fun n t => ((qd n t) : Q)) (deriv u) atTop T ∧
      TendstoUniformlyOn (fun n t => (hmem n (q n t)).toLp (F n t))
        (fun t => scalarH1ToL2 g (u t : TensorH1Compl g 0 0)) atTop T ∧
      TendstoUniformlyOn (fun n t => (hmem n (qd n t)).toLp (Fp n t))
        (fun t => scalarH1ToL2 g ((deriv u t : Q) : TensorH1Compl g 0 0)) atTop T ∧
      TendstoUniformlyOn (fun n t => scalarMinimalEnergy g (e n t) (e n t))
        (fun _ => (0 : ℝ)) atTop T ∧
      TendstoUniformlyOn (fun n t => scalarMinimalEnergy g (ed n t) (ed n t))
        (fun _ => (0 : ℝ)) atTop T) ∧
    (∀ n x, tsupport (fun t => F n t x) ⊆ tsupport u ∧
      tsupport (fun t => Fp n t x) ⊆ tsupport u) ∧
    (HasCompactSupport u → ∀ n x,
      HasCompactSupport (fun t => F n t x) ∧ HasCompactSupport (fun t => Fp n t x)) ∧
    (∀ a b : ℝ, tsupport u ⊆ Ioo a b → ∀ n x,
      F n a x = 0 ∧ Fp n a x = 0 ∧ F n b x = 0 ∧ Fp n b x = 0) ∧
    ∀ a b : ℝ,
      (∀ n,
        IntegrableOn (fun t => ‖e n t‖ ^ 2) (Icc a b) (volume : Measure ℝ) ∧
        IntegrableOn (fun t => ‖ed n t‖ ^ 2) (Icc a b) (volume : Measure ℝ) ∧
        IntegrableOn (L n) (Icc a b) (volume : Measure ℝ) ∧
        IntegrableOn (Ld n) (Icc a b) (volume : Measure ℝ) ∧
        IntegrableOn (fun t => scalarMinimalEnergy g (e n t) (e n t))
          (Icc a b) (volume : Measure ℝ) ∧
        IntegrableOn (fun t => scalarMinimalEnergy g (ed n t) (ed n t))
          (Icc a b) (volume : Measure ℝ)) ∧
      (∀ n,
        (∫ t in Icc a b, ‖e n t‖ ^ 2 ∂(volume : Measure ℝ)) =
          (∫ t in Icc a b, L n t ∂(volume : Measure ℝ)) +
          ∫ t in Icc a b, scalarMinimalEnergy g (e n t) (e n t) ∂(volume : Measure ℝ)) ∧
      (∀ n,
        (∫ t in Icc a b, ‖ed n t‖ ^ 2 ∂(volume : Measure ℝ)) =
          (∫ t in Icc a b, Ld n t ∂(volume : Measure ℝ)) +
          ∫ t in Icc a b, scalarMinimalEnergy g (ed n t) (ed n t) ∂(volume : Measure ℝ)) ∧
      Tendsto (fun n => ∫ t in Icc a b, ‖e n t‖ ^ 2 ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ t in Icc a b, ‖ed n t‖ ^ 2 ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ t in Icc a b, L n t ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ t in Icc a b, Ld n t ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ t in Icc a b, scalarMinimalEnergy g (e n t) (e n t)
        ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ t in Icc a b, scalarMinimalEnergy g (ed n t) (ed n t)
        ∂(volume : Measure ℝ)) atTop (𝓝 0)

private lemma dense_time_properties (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g))
    (hcom : ∀ n (b : scalarRelativeCountableSpan g D v hv n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0))
    (hclass : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem n b).toLp (J n b))
    (hmono : Monotone (scalarRelativeCountableSpan g D v hv))
    (hlim : ∀ A : scalarRelativeFormDomain g D,
      Tendsto (fun n => ((scalarRelativeCountableProjection g D v hv n A) :
        scalarRelativeFormDomain g D)) atTop (𝓝 A)) :
    denseTimeProperties g D v hv J hJ hmem := by
  obtain ⟨hK0, hK, hs, htime⟩ := finite_time_properties g D v hv J hJ hmem hcom hclass
  refine ⟨hK0, hK, hs, ?_⟩
  intro u hu
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15,
    t16, t17, t18, t19, t20, t21, t22, t23⟩ := htime u hu
  refine ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15,
    t16, t17, t18, t19, ?_, t20, t21, t22, ?_⟩
  · intro T hT
    have h := uniform_relative_errors g D v hv J hmem hclass hmono hlim u hu.continuous hT
    have hd := uniform_relative_errors g D v hv J hmem hclass hmono hlim
      (deriv u) hu.continuous_deriv_one hT
    exact ⟨h.1, hd.1, h.2.1, hd.2.1, h.2.2.2.2, hd.2.2.2.2⟩
  · intro a b
    obtain ⟨hint, hid, hidd⟩ := t23 a b
    have h := uniform_relative_errors g D v hv J hmem hclass hmono hlim u
      hu.continuous (T := Icc a b) isCompact_Icc
    have hd := uniform_relative_errors g D v hv J hmem hclass hmono hlim (deriv u)
      hu.continuous_deriv_one (T := Icc a b) isCompact_Icc
    exact ⟨hint, hid, hidd,
      uniform_zero_integral (fun n => (hint n).1) h.2.2.1,
      uniform_zero_integral (fun n => (hint n).2.1) hd.2.2.1,
      uniform_zero_integral (fun n => (hint n).2.2.1) h.2.2.2.1,
      uniform_zero_integral (fun n => (hint n).2.2.2.1) hd.2.2.2.1,
      uniform_zero_integral (fun n => (hint n).2.2.2.2.1) h.2.2.2.2,
      uniform_zero_integral (fun n => (hint n).2.2.2.2.2) hd.2.2.2.2⟩


private def completeTimeTestsProp (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D),
  let Q := scalarRelativeFormDomain g D
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P : ℕ → Submodule ℝ Q := fun n =>
    Submodule.span ℝ (Set.range (fun i : Fin n => a i))
  DenseRange a ∧
  Dense (⋃ n, (P n : Set Q)) ∧
  (∀ n, FiniteDimensional ℝ (P n)) ∧
  ∃ (hmono : Monotone P)
    (J : ∀ n, P n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : P n), MemLp (J n b) 2 (riemannianVolumeMeasure I M g)),
    (∀ n, Function.Injective (J n)) ∧
    (∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b)) ∧
    (∀ n (b : P n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n (b : P n), scalarH1ToL2 g ((b : Q) : TensorH1Compl g 0 0) =
      (hmem n b).toLp (J n b)) ∧
    (∀ n (b c : P n), Integrable (fun x => J n b x * J n c x)
      (riemannianVolumeMeasure I M g)) ∧
    (∀ n (b c : P n), Integrable
      (fun x => g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x))
      (riemannianVolumeMeasure I M g)) ∧
    (∀ n (b c : P n),
      ⟪((b : Q) : TensorH1Compl g 0 0), ((c : Q) : TensorH1Compl g 0 0)⟫_ℝ =
        (∫ x, J n b x * J n c x ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g) ∧
    (∀ n (b c : P n),
      scalarMinimalEnergy g ((b : Q) : TensorH1Compl g 0 0)
        ((c : Q) : TensorH1Compl g 0 0) =
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g) ∧
    (∀ n (b : P n), ‖((b : Q) : TensorH1Compl g 0 0)‖ ^ 2 =
      (∫ x, (J n b x) ^ 2 ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n b) x)
        ∂riemannianVolumeMeasure I M g) ∧
    let C : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
      Set.range (fun i => scalarH1ToL2 g (a i : TensorH1Compl g 0 0))
    let F : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
      ⋃ n, Set.range (fun b : P n => (hmem n b).toLp (J n b))
    let R : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
      Set.range (fun A : Q => scalarH1ToL2 g (A : TensorH1Compl g 0 0))
    closure C = closure F ∧ closure F = closure R ∧
    (∀ A : Q,
      scalarH1ToL2 g (A : TensorH1Compl g 0 0) ∈ closure C ∧
      scalarH1ToL2 g (A : TensorH1Compl g 0 0) ∈ closure F ∧
      let q : ∀ n, P n := fun n => scalarRelativeCountableProjection g D v hv n A
      let w : ℕ → M → ℝ := fun n => J n (q n)
      let e : ℕ → TensorH1Compl g 0 0 := fun n =>
        (A : TensorH1Compl g 0 0) - (((q n) : Q) : TensorH1Compl g 0 0)
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n) ∧ HasCompactSupport (w n) ∧ tsupport (w n) ⊆ D) ∧
      Tendsto (fun n => ((q n) : Q)) atTop (𝓝 A) ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (w n) (hJ n (q n)).1 (hJ n (q n)).2.1⟩ :
          SmoothCcTensorH1 g 0 0)) atTop (𝓝 (A : TensorH1Compl g 0 0)) ∧
      Tendsto (fun n => scalarH1ToL2 g (((q n) : Q) : TensorH1Compl g 0 0))
        atTop (𝓝 (scalarH1ToL2 g (A : TensorH1Compl g 0 0))) ∧
      Tendsto (fun n => (hmem n (q n)).toLp (w n))
        atTop (𝓝 (scalarH1ToL2 g (A : TensorH1Compl g 0 0))) ∧
      (∀ n, 0 ≤ scalarMinimalEnergy g (e n) (e n)) ∧
      Tendsto (fun n => scalarMinimalEnergy g (e n) (e n)) atTop (𝓝 0)) ∧
    (scalarRelativeTimeCompactSupport v 0 = ∅) ∧
    (∀ n, IsCompact (scalarRelativeTimeCompactSupport v n) ∧
      scalarRelativeTimeCompactSupport v n ⊆ D) ∧
    (∀ n (b : P n), tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    ∀ u : ℝ → Q, ContDiff ℝ 1 u →
      let q : ∀ n, ℝ → P n := fun n t => scalarRelativeCountableProjection g D v hv n (u t)
      let qd : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (deriv u t)
      let F : ℕ → ℝ → M → ℝ := fun n => scalarRelativeTimeStage g D v hv J n u
      let Fp : ℕ → ℝ → M → ℝ := fun n => scalarRelativeTimeStageDerivative g D v hv J n u
      let e : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
        (u t : TensorH1Compl g 0 0) - (((q n t) : Q) : TensorH1Compl g 0 0)
      let ed : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
        ((deriv u t : Q) : TensorH1Compl g 0 0) - (((qd n t) : Q) : TensorH1Compl g 0 0)
      let L : ℕ → ℝ → ℝ := fun n t =>
        ‖scalarH1ToL2 g (u t : TensorH1Compl g 0 0) -
          (hmem n (q n t)).toLp (F n t)‖ ^ 2
      let Ld : ℕ → ℝ → ℝ := fun n t =>
        ‖scalarH1ToL2 g ((deriv u t : Q) : TensorH1Compl g 0 0) -
          (hmem n (qd n t)).toLp (Fp n t)‖ ^ 2
      (∀ n, ContDiff ℝ 1 (fun t => ((q n t) : Q))) ∧
      (∀ n t, HasDerivAt (fun s => ((q n s) : Q)) ((qd n t) : Q) t) ∧
      (∀ n, Continuous (fun t => ((qd n t) : Q))) ∧
      (∀ n x, ContDiff ℝ 1 (fun t => F n t x)) ∧
      (∀ n x t, HasDerivAt (fun s => F n s x) (Fp n t x) t) ∧
      (∀ n x t, deriv (fun s => F n s x) t = Fp n t x) ∧
      (∀ n x, Continuous (fun t => Fp n t x)) ∧
      (∀ n, ContDiff ℝ 1 (fun t => (hmem n (q n t)).toLp (F n t))) ∧
      (∀ n t, HasDerivAt (fun s => (hmem n (q n s)).toLp (F n s))
        ((hmem n (qd n t)).toLp (Fp n t)) t) ∧
      (∀ n t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n t) ∧ HasCompactSupport (F n t) ∧
        tsupport (F n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
      (∀ n t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (Fp n t) ∧ HasCompactSupport (Fp n t) ∧
        tsupport (Fp n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
      (∀ n t, smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (F n t) (hJ n (q n t)).1 (hJ n (q n t)).2.1⟩ :
          SmoothCcTensorH1 g 0 0) = (((q n t) : Q) : TensorH1Compl g 0 0)) ∧
      (∀ n t, smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (Fp n t) (hJ n (qd n t)).1 (hJ n (qd n t)).2.1⟩ :
          SmoothCcTensorH1 g 0 0) = (((qd n t) : Q) : TensorH1Compl g 0 0)) ∧
      (∀ n t, scalarH1ToL2 g (((q n t) : Q) : TensorH1Compl g 0 0) =
        (hmem n (q n t)).toLp (F n t)) ∧
      (∀ n t, scalarH1ToL2 g (((qd n t) : Q) : TensorH1Compl g 0 0) =
        (hmem n (qd n t)).toLp (Fp n t)) ∧
      (∀ n t, 0 ≤ scalarMinimalEnergy g (e n t) (e n t)) ∧
      (∀ n t, 0 ≤ scalarMinimalEnergy g (ed n t) (ed n t)) ∧
      (∀ n t, ‖e n t‖ ^ 2 = L n t + scalarMinimalEnergy g (e n t) (e n t)) ∧
      (∀ n t, ‖ed n t‖ ^ 2 = Ld n t + scalarMinimalEnergy g (ed n t) (ed n t)) ∧
      (∀ T : Set ℝ, IsCompact T →
        TendstoUniformlyOn (fun n t => ((q n t) : Q)) u atTop T ∧
        TendstoUniformlyOn (fun n t => ((qd n t) : Q)) (deriv u) atTop T ∧
        TendstoUniformlyOn (fun n t => (hmem n (q n t)).toLp (F n t))
          (fun t => scalarH1ToL2 g (u t : TensorH1Compl g 0 0)) atTop T ∧
        TendstoUniformlyOn (fun n t => (hmem n (qd n t)).toLp (Fp n t))
          (fun t => scalarH1ToL2 g ((deriv u t : Q) : TensorH1Compl g 0 0)) atTop T ∧
        TendstoUniformlyOn (fun n t => scalarMinimalEnergy g (e n t) (e n t))
          (fun _ => (0 : ℝ)) atTop T ∧
        TendstoUniformlyOn (fun n t => scalarMinimalEnergy g (ed n t) (ed n t))
          (fun _ => (0 : ℝ)) atTop T) ∧
      (∀ n x, tsupport (fun t => F n t x) ⊆ tsupport u ∧
        tsupport (fun t => Fp n t x) ⊆ tsupport u) ∧
      (HasCompactSupport u → ∀ n x,
        HasCompactSupport (fun t => F n t x) ∧ HasCompactSupport (fun t => Fp n t x)) ∧
      (∀ a b : ℝ, tsupport u ⊆ Ioo a b → ∀ n x,
        F n a x = 0 ∧ Fp n a x = 0 ∧ F n b x = 0 ∧ Fp n b x = 0) ∧
      ∀ a b : ℝ,
        (∀ n,
          IntegrableOn (fun t => ‖e n t‖ ^ 2) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (fun t => ‖ed n t‖ ^ 2) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (L n) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (Ld n) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (fun t => scalarMinimalEnergy g (e n t) (e n t))
            (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (fun t => scalarMinimalEnergy g (ed n t) (ed n t))
            (Icc a b) (volume : Measure ℝ)) ∧
        (∀ n,
          (∫ t in Icc a b, ‖e n t‖ ^ 2 ∂(volume : Measure ℝ)) =
            (∫ t in Icc a b, L n t ∂(volume : Measure ℝ)) +
            ∫ t in Icc a b, scalarMinimalEnergy g (e n t) (e n t) ∂(volume : Measure ℝ)) ∧
        (∀ n,
          (∫ t in Icc a b, ‖ed n t‖ ^ 2 ∂(volume : Measure ℝ)) =
            (∫ t in Icc a b, Ld n t ∂(volume : Measure ℝ)) +
            ∫ t in Icc a b, scalarMinimalEnergy g (ed n t) (ed n t) ∂(volume : Measure ℝ)) ∧
        Tendsto (fun n => ∫ t in Icc a b, ‖e n t‖ ^ 2 ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, ‖ed n t‖ ^ 2 ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, L n t ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, Ld n t ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, scalarMinimalEnergy g (e n t) (e n t)
          ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, scalarMinimalEnergy g (ed n t) (ed n t)
          ∂(volume : Measure ℝ)) atTop (𝓝 0)

private lemma complete_time_tests (g : SmoothRiemannianMetric I M) (D : Set M) :
    completeTimeTestsProp g D := by
  obtain ⟨v, hv, hdense, hunion, hfd, hmono, J, hJ, hmem, hi, hcoh, hcom, hclass,
    hm, hgrad, hinner, henergy, hnorm, hclosureC, hclosureF, happrox⟩ :=
    exists_dense_scalarRelativeCountableCore g D
  refine ⟨v, hv, hdense, hunion, hfd, hmono, J, hJ, hmem, hi, hcoh, hcom, hclass,
    hm, hgrad, hinner, henergy, hnorm, hclosureC, hclosureF, happrox, ?_⟩
  exact dense_time_properties g D v hv J hJ hmem hcom hclass hmono
    (fun A => (happrox A).2.2.2.1)


/-- Arbitrary supported families give finite time tests on literal prefix supports. -/
theorem exists_scalarRelativeFiniteTimeTests (g : SmoothRiemannianMetric I M) (D : Set M) :
  ∀ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D),
  let Q := scalarRelativeFormDomain g D
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P : ℕ → Submodule ℝ Q := fun n =>
    Submodule.span ℝ (Set.range (fun i : Fin n => a i))
  (∀ n, FiniteDimensional ℝ (P n)) ∧
  ∃ (hmono : Monotone P)
    (J : ∀ n, P n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : P n), MemLp (J n b) 2 (riemannianVolumeMeasure I M g)),
    (∀ n, Function.Injective (J n)) ∧
    (∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b)) ∧
    (∀ n (b : P n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n (b : P n), scalarH1ToL2 g ((b : Q) : TensorH1Compl g 0 0) =
      (hmem n b).toLp (J n b)) ∧
    (∀ n (b c : P n), Integrable (fun x => J n b x * J n c x)
      (riemannianVolumeMeasure I M g)) ∧
    (∀ n (b c : P n), Integrable
      (fun x => g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x))
      (riemannianVolumeMeasure I M g)) ∧
    (∀ n (b c : P n),
      ⟪((b : Q) : TensorH1Compl g 0 0), ((c : Q) : TensorH1Compl g 0 0)⟫_ℝ =
        (∫ x, J n b x * J n c x ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g) ∧
    (∀ n (b c : P n),
      scalarMinimalEnergy g ((b : Q) : TensorH1Compl g 0 0)
        ((c : Q) : TensorH1Compl g 0 0) =
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g) ∧
    (∀ n (b : P n), ‖((b : Q) : TensorH1Compl g 0 0)‖ ^ 2 =
      (∫ x, (J n b x) ^ 2 ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n b) x)
        ∂riemannianVolumeMeasure I M g) ∧
    (scalarRelativeTimeCompactSupport v 0 = ∅) ∧
    (∀ n, IsCompact (scalarRelativeTimeCompactSupport v n) ∧
      scalarRelativeTimeCompactSupport v n ⊆ D) ∧
    (∀ n (b : P n), tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    ∀ u : ℝ → Q, ContDiff ℝ 1 u →
      let q : ∀ n, ℝ → P n := fun n t => scalarRelativeCountableProjection g D v hv n (u t)
      let qd : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (deriv u t)
      let F : ℕ → ℝ → M → ℝ := fun n => scalarRelativeTimeStage g D v hv J n u
      let Fp : ℕ → ℝ → M → ℝ := fun n => scalarRelativeTimeStageDerivative g D v hv J n u
      let e : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
        (u t : TensorH1Compl g 0 0) - (((q n t) : Q) : TensorH1Compl g 0 0)
      let ed : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
        ((deriv u t : Q) : TensorH1Compl g 0 0) - (((qd n t) : Q) : TensorH1Compl g 0 0)
      let L : ℕ → ℝ → ℝ := fun n t =>
        ‖scalarH1ToL2 g (u t : TensorH1Compl g 0 0) -
          (hmem n (q n t)).toLp (F n t)‖ ^ 2
      let Ld : ℕ → ℝ → ℝ := fun n t =>
        ‖scalarH1ToL2 g ((deriv u t : Q) : TensorH1Compl g 0 0) -
          (hmem n (qd n t)).toLp (Fp n t)‖ ^ 2
      (∀ n, ContDiff ℝ 1 (fun t => ((q n t) : Q))) ∧
      (∀ n t, HasDerivAt (fun s => ((q n s) : Q)) ((qd n t) : Q) t) ∧
      (∀ n, Continuous (fun t => ((qd n t) : Q))) ∧
      (∀ n x, ContDiff ℝ 1 (fun t => F n t x)) ∧
      (∀ n x t, HasDerivAt (fun s => F n s x) (Fp n t x) t) ∧
      (∀ n x t, deriv (fun s => F n s x) t = Fp n t x) ∧
      (∀ n x, Continuous (fun t => Fp n t x)) ∧
      (∀ n, ContDiff ℝ 1 (fun t => (hmem n (q n t)).toLp (F n t))) ∧
      (∀ n t, HasDerivAt (fun s => (hmem n (q n s)).toLp (F n s))
        ((hmem n (qd n t)).toLp (Fp n t)) t) ∧
      (∀ n t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n t) ∧ HasCompactSupport (F n t) ∧
        tsupport (F n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
      (∀ n t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (Fp n t) ∧ HasCompactSupport (Fp n t) ∧
        tsupport (Fp n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
      (∀ n t, smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (F n t) (hJ n (q n t)).1 (hJ n (q n t)).2.1⟩ :
          SmoothCcTensorH1 g 0 0) = (((q n t) : Q) : TensorH1Compl g 0 0)) ∧
      (∀ n t, smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (Fp n t) (hJ n (qd n t)).1 (hJ n (qd n t)).2.1⟩ :
          SmoothCcTensorH1 g 0 0) = (((qd n t) : Q) : TensorH1Compl g 0 0)) ∧
      (∀ n t, scalarH1ToL2 g (((q n t) : Q) : TensorH1Compl g 0 0) =
        (hmem n (q n t)).toLp (F n t)) ∧
      (∀ n t, scalarH1ToL2 g (((qd n t) : Q) : TensorH1Compl g 0 0) =
        (hmem n (qd n t)).toLp (Fp n t)) ∧
      (∀ n t, 0 ≤ scalarMinimalEnergy g (e n t) (e n t)) ∧
      (∀ n t, 0 ≤ scalarMinimalEnergy g (ed n t) (ed n t)) ∧
      (∀ n t, ‖e n t‖ ^ 2 = L n t + scalarMinimalEnergy g (e n t) (e n t)) ∧
      (∀ n t, ‖ed n t‖ ^ 2 = Ld n t + scalarMinimalEnergy g (ed n t) (ed n t)) ∧
      (∀ n x, tsupport (fun t => F n t x) ⊆ tsupport u ∧
        tsupport (fun t => Fp n t x) ⊆ tsupport u) ∧
      (HasCompactSupport u → ∀ n x,
        HasCompactSupport (fun t => F n t x) ∧ HasCompactSupport (fun t => Fp n t x)) ∧
      (∀ a b : ℝ, tsupport u ⊆ Ioo a b → ∀ n x,
        F n a x = 0 ∧ Fp n a x = 0 ∧ F n b x = 0 ∧ Fp n b x = 0) ∧
      ∀ a b : ℝ,
        (∀ n,
          IntegrableOn (fun t => ‖e n t‖ ^ 2) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (fun t => ‖ed n t‖ ^ 2) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (L n) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (Ld n) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (fun t => scalarMinimalEnergy g (e n t) (e n t))
            (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (fun t => scalarMinimalEnergy g (ed n t) (ed n t))
            (Icc a b) (volume : Measure ℝ)) ∧
        (∀ n,
          (∫ t in Icc a b, ‖e n t‖ ^ 2 ∂(volume : Measure ℝ)) =
            (∫ t in Icc a b, L n t ∂(volume : Measure ℝ)) +
            ∫ t in Icc a b, scalarMinimalEnergy g (e n t) (e n t) ∂(volume : Measure ℝ)) ∧
        (∀ n,
          (∫ t in Icc a b, ‖ed n t‖ ^ 2 ∂(volume : Measure ℝ)) =
            (∫ t in Icc a b, Ld n t ∂(volume : Measure ℝ)) +
            ∫ t in Icc a b, scalarMinimalEnergy g (ed n t) (ed n t) ∂(volume : Measure ℝ)) := by
  intro v hv
  obtain ⟨hfd, hmono, J, hJ, hmem, hi, hcoh, hcom, hclass, hm, hgrad, hinner, henergy, hnorm⟩ :=
    exists_coherent_scalarRelativeCountableSpan_realization g D v hv
  refine ⟨hfd, hmono, J, hJ, hmem, hi, hcoh, hcom, hclass, hm, hgrad, hinner, henergy, hnorm, ?_⟩
  exact finite_time_properties g D v hv J hJ hmem hcom hclass

/-- One supported countable family gives whole compact-time native and physical approximation. -/
theorem exists_dense_scalarRelativeTimeTests (g : SmoothRiemannianMetric I M) (D : Set M) :
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D),
  let Q := scalarRelativeFormDomain g D
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P : ℕ → Submodule ℝ Q := fun n =>
    Submodule.span ℝ (Set.range (fun i : Fin n => a i))
  DenseRange a ∧
  Dense (⋃ n, (P n : Set Q)) ∧
  (∀ n, FiniteDimensional ℝ (P n)) ∧
  ∃ (hmono : Monotone P)
    (J : ∀ n, P n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : P n), MemLp (J n b) 2 (riemannianVolumeMeasure I M g)),
    (∀ n, Function.Injective (J n)) ∧
    (∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b)) ∧
    (∀ n (b : P n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n (b : P n), scalarH1ToL2 g ((b : Q) : TensorH1Compl g 0 0) =
      (hmem n b).toLp (J n b)) ∧
    (∀ n (b c : P n), Integrable (fun x => J n b x * J n c x)
      (riemannianVolumeMeasure I M g)) ∧
    (∀ n (b c : P n), Integrable
      (fun x => g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x))
      (riemannianVolumeMeasure I M g)) ∧
    (∀ n (b c : P n),
      ⟪((b : Q) : TensorH1Compl g 0 0), ((c : Q) : TensorH1Compl g 0 0)⟫_ℝ =
        (∫ x, J n b x * J n c x ∂riemannianVolumeMeasure I M g) +
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g) ∧
    (∀ n (b c : P n),
      scalarMinimalEnergy g ((b : Q) : TensorH1Compl g 0 0)
        ((c : Q) : TensorH1Compl g 0 0) =
        ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n c) x)
          ∂riemannianVolumeMeasure I M g) ∧
    (∀ n (b : P n), ‖((b : Q) : TensorH1Compl g 0 0)‖ ^ 2 =
      (∫ x, (J n b x) ^ 2 ∂riemannianVolumeMeasure I M g) +
      ∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n b) x)
        ∂riemannianVolumeMeasure I M g) ∧
    let C : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
      Set.range (fun i => scalarH1ToL2 g (a i : TensorH1Compl g 0 0))
    let F : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
      ⋃ n, Set.range (fun b : P n => (hmem n b).toLp (J n b))
    let R : Set (Lp ℝ 2 (riemannianVolumeMeasure I M g)) :=
      Set.range (fun A : Q => scalarH1ToL2 g (A : TensorH1Compl g 0 0))
    closure C = closure F ∧ closure F = closure R ∧
    (∀ A : Q,
      scalarH1ToL2 g (A : TensorH1Compl g 0 0) ∈ closure C ∧
      scalarH1ToL2 g (A : TensorH1Compl g 0 0) ∈ closure F ∧
      let q : ∀ n, P n := fun n => scalarRelativeCountableProjection g D v hv n A
      let w : ℕ → M → ℝ := fun n => J n (q n)
      let e : ℕ → TensorH1Compl g 0 0 := fun n =>
        (A : TensorH1Compl g 0 0) - (((q n) : Q) : TensorH1Compl g 0 0)
      (∀ n, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n) ∧ HasCompactSupport (w n) ∧ tsupport (w n) ⊆ D) ∧
      Tendsto (fun n => ((q n) : Q)) atTop (𝓝 A) ∧
      Tendsto (fun n => smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (w n) (hJ n (q n)).1 (hJ n (q n)).2.1⟩ :
          SmoothCcTensorH1 g 0 0)) atTop (𝓝 (A : TensorH1Compl g 0 0)) ∧
      Tendsto (fun n => scalarH1ToL2 g (((q n) : Q) : TensorH1Compl g 0 0))
        atTop (𝓝 (scalarH1ToL2 g (A : TensorH1Compl g 0 0))) ∧
      Tendsto (fun n => (hmem n (q n)).toLp (w n))
        atTop (𝓝 (scalarH1ToL2 g (A : TensorH1Compl g 0 0))) ∧
      (∀ n, 0 ≤ scalarMinimalEnergy g (e n) (e n)) ∧
      Tendsto (fun n => scalarMinimalEnergy g (e n) (e n)) atTop (𝓝 0)) ∧
    (scalarRelativeTimeCompactSupport v 0 = ∅) ∧
    (∀ n, IsCompact (scalarRelativeTimeCompactSupport v n) ∧
      scalarRelativeTimeCompactSupport v n ⊆ D) ∧
    (∀ n (b : P n), tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    ∀ u : ℝ → Q, ContDiff ℝ 1 u →
      let q : ∀ n, ℝ → P n := fun n t => scalarRelativeCountableProjection g D v hv n (u t)
      let qd : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (deriv u t)
      let F : ℕ → ℝ → M → ℝ := fun n => scalarRelativeTimeStage g D v hv J n u
      let Fp : ℕ → ℝ → M → ℝ := fun n => scalarRelativeTimeStageDerivative g D v hv J n u
      let e : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
        (u t : TensorH1Compl g 0 0) - (((q n t) : Q) : TensorH1Compl g 0 0)
      let ed : ℕ → ℝ → TensorH1Compl g 0 0 := fun n t =>
        ((deriv u t : Q) : TensorH1Compl g 0 0) - (((qd n t) : Q) : TensorH1Compl g 0 0)
      let L : ℕ → ℝ → ℝ := fun n t =>
        ‖scalarH1ToL2 g (u t : TensorH1Compl g 0 0) -
          (hmem n (q n t)).toLp (F n t)‖ ^ 2
      let Ld : ℕ → ℝ → ℝ := fun n t =>
        ‖scalarH1ToL2 g ((deriv u t : Q) : TensorH1Compl g 0 0) -
          (hmem n (qd n t)).toLp (Fp n t)‖ ^ 2
      (∀ n, ContDiff ℝ 1 (fun t => ((q n t) : Q))) ∧
      (∀ n t, HasDerivAt (fun s => ((q n s) : Q)) ((qd n t) : Q) t) ∧
      (∀ n, Continuous (fun t => ((qd n t) : Q))) ∧
      (∀ n x, ContDiff ℝ 1 (fun t => F n t x)) ∧
      (∀ n x t, HasDerivAt (fun s => F n s x) (Fp n t x) t) ∧
      (∀ n x t, deriv (fun s => F n s x) t = Fp n t x) ∧
      (∀ n x, Continuous (fun t => Fp n t x)) ∧
      (∀ n, ContDiff ℝ 1 (fun t => (hmem n (q n t)).toLp (F n t))) ∧
      (∀ n t, HasDerivAt (fun s => (hmem n (q n s)).toLp (F n s))
        ((hmem n (qd n t)).toLp (Fp n t)) t) ∧
      (∀ n t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (F n t) ∧ HasCompactSupport (F n t) ∧
        tsupport (F n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
      (∀ n t, ContMDiff I 𝓘(ℝ, ℝ) ∞ (Fp n t) ∧ HasCompactSupport (Fp n t) ∧
        tsupport (Fp n t) ⊆ scalarRelativeTimeCompactSupport v n) ∧
      (∀ n t, smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (F n t) (hJ n (q n t)).1 (hJ n (q n t)).2.1⟩ :
          SmoothCcTensorH1 g 0 0) = (((q n t) : Q) : TensorH1Compl g 0 0)) ∧
      (∀ n t, smoothToTensorH1Compl g 0 0
        (⟨SmoothCcTensor.ofScalar g (Fp n t) (hJ n (qd n t)).1 (hJ n (qd n t)).2.1⟩ :
          SmoothCcTensorH1 g 0 0) = (((qd n t) : Q) : TensorH1Compl g 0 0)) ∧
      (∀ n t, scalarH1ToL2 g (((q n t) : Q) : TensorH1Compl g 0 0) =
        (hmem n (q n t)).toLp (F n t)) ∧
      (∀ n t, scalarH1ToL2 g (((qd n t) : Q) : TensorH1Compl g 0 0) =
        (hmem n (qd n t)).toLp (Fp n t)) ∧
      (∀ n t, 0 ≤ scalarMinimalEnergy g (e n t) (e n t)) ∧
      (∀ n t, 0 ≤ scalarMinimalEnergy g (ed n t) (ed n t)) ∧
      (∀ n t, ‖e n t‖ ^ 2 = L n t + scalarMinimalEnergy g (e n t) (e n t)) ∧
      (∀ n t, ‖ed n t‖ ^ 2 = Ld n t + scalarMinimalEnergy g (ed n t) (ed n t)) ∧
      (∀ T : Set ℝ, IsCompact T →
        TendstoUniformlyOn (fun n t => ((q n t) : Q)) u atTop T ∧
        TendstoUniformlyOn (fun n t => ((qd n t) : Q)) (deriv u) atTop T ∧
        TendstoUniformlyOn (fun n t => (hmem n (q n t)).toLp (F n t))
          (fun t => scalarH1ToL2 g (u t : TensorH1Compl g 0 0)) atTop T ∧
        TendstoUniformlyOn (fun n t => (hmem n (qd n t)).toLp (Fp n t))
          (fun t => scalarH1ToL2 g ((deriv u t : Q) : TensorH1Compl g 0 0)) atTop T ∧
        TendstoUniformlyOn (fun n t => scalarMinimalEnergy g (e n t) (e n t))
          (fun _ => (0 : ℝ)) atTop T ∧
        TendstoUniformlyOn (fun n t => scalarMinimalEnergy g (ed n t) (ed n t))
          (fun _ => (0 : ℝ)) atTop T) ∧
      (∀ n x, tsupport (fun t => F n t x) ⊆ tsupport u ∧
        tsupport (fun t => Fp n t x) ⊆ tsupport u) ∧
      (HasCompactSupport u → ∀ n x,
        HasCompactSupport (fun t => F n t x) ∧ HasCompactSupport (fun t => Fp n t x)) ∧
      (∀ a b : ℝ, tsupport u ⊆ Ioo a b → ∀ n x,
        F n a x = 0 ∧ Fp n a x = 0 ∧ F n b x = 0 ∧ Fp n b x = 0) ∧
      ∀ a b : ℝ,
        (∀ n,
          IntegrableOn (fun t => ‖e n t‖ ^ 2) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (fun t => ‖ed n t‖ ^ 2) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (L n) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (Ld n) (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (fun t => scalarMinimalEnergy g (e n t) (e n t))
            (Icc a b) (volume : Measure ℝ) ∧
          IntegrableOn (fun t => scalarMinimalEnergy g (ed n t) (ed n t))
            (Icc a b) (volume : Measure ℝ)) ∧
        (∀ n,
          (∫ t in Icc a b, ‖e n t‖ ^ 2 ∂(volume : Measure ℝ)) =
            (∫ t in Icc a b, L n t ∂(volume : Measure ℝ)) +
            ∫ t in Icc a b, scalarMinimalEnergy g (e n t) (e n t) ∂(volume : Measure ℝ)) ∧
        (∀ n,
          (∫ t in Icc a b, ‖ed n t‖ ^ 2 ∂(volume : Measure ℝ)) =
            (∫ t in Icc a b, Ld n t ∂(volume : Measure ℝ)) +
            ∫ t in Icc a b, scalarMinimalEnergy g (ed n t) (ed n t) ∂(volume : Measure ℝ)) ∧
        Tendsto (fun n => ∫ t in Icc a b, ‖e n t‖ ^ 2 ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, ‖ed n t‖ ^ 2 ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, L n t ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, Ld n t ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, scalarMinimalEnergy g (e n t) (e n t)
          ∂(volume : Measure ℝ)) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ t in Icc a b, scalarMinimalEnergy g (ed n t) (ed n t)
          ∂(volume : Measure ℝ)) atTop (𝓝 0) :=
  complete_time_tests g D

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
