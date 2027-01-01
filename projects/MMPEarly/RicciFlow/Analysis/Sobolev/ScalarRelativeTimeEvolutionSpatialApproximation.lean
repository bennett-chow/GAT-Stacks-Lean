/-
Copyright (c) 2026 Yuan Liao. All rights reserved.
No license is granted by this file.
Authors: Yuan Liao (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarRelativeBoundedEvolutionWeakTests
import RicciFlow.Analysis.Sobolev.ScalarRelativeL2Energy
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!
# Supported spatial approximation of the native time evolution

One supported family retains every fixed-rate weak-test conclusion and approximates
the named time-H¹ realization of every datum in the actual closed scalar image.
Literal finite coefficients and raw compact scalar realizations have whole native
and scalar time-L² convergence, with physical mass and gradient-energy integrals.
The finite estimate bounds their sum; no separate energy contraction is asserted.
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


private lemma forcing_pairing
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : Lp ℝ 2 μ) (v : X → ℝ) (hv : MemLp v 2 μ) :
    Integrable (fun x => f x * v x) μ ∧
      (∫ x, f x * v x ∂μ) = ⟪f, hv.toLp v⟫_ℝ := by
  have hae : (fun x => f x * (hv.toLp v) x) =ᵐ[μ] (fun x => f x * v x) := by
    filter_upwards [hv.coeFn_toLp] with x hx
    rw [hx]
  have hi : Integrable (fun x => f x * (hv.toLp v) x) μ := by
    simpa only [Real.inner_apply] using L2.integrable_inner (𝕜 := ℝ) f (hv.toLp v)
  refine ⟨hi.congr hae, ?_⟩
  rw [L2.inner_def]
  simp only [Real.inner_apply]
  exact integral_congr_ae hae.symm

private lemma scalar_pairing
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f v : X → ℝ) (hf : MemLp f 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => f x * v x) μ ∧
      (∫ x, f x * v x ∂μ) = ⟪hf.toLp f, hv.toLp v⟫_ℝ := by
  have h := forcing_pairing μ (hf.toLp f) v hv
  have hae : (fun x => (hf.toLp f) x * v x) =ᵐ[μ] (fun x => f x * v x) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  exact ⟨h.1.congr hae, (integral_congr_ae hae).symm.trans h.2⟩

private lemma time_norm_sq {X V : Type*} [MeasurableSpace X] (ν : Measure X)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : Lp V 2 ν) :
    (∫ s, ‖u s‖ ^ 2 ∂ν) = ‖u‖ ^ 2 := by
  calc
    (∫ s, ‖u s‖ ^ 2 ∂ν) = ⟪u, u⟫_ℝ := by
      rw [L2.inner_def]
      simp_rw [real_inner_self_eq_norm_sq]
    _ = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u

private lemma projection_time_convergence
    {X V : Type*} [MeasurableSpace X] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ν : Measure X) (S : ℕ → V →L[ℝ] V)
    (hS : ∀ n x, ‖S n x‖ ≤ ‖x‖)
    (hlim : ∀ x, Tendsto (fun n => S n x) atTop (𝓝 x)) (u : Lp V 2 ν) :
    Tendsto (fun n => (S n).compLp u) atTop (𝓝 u) ∧
      Tendsto (fun n => ∫ s, ‖S n (u s) - u s‖ ^ 2 ∂ν) atTop (𝓝 0) := by
  have hi : Integrable (fun s => ‖u s‖ ^ 2) ν := (Lp.memLp u).integrable_norm_pow (by decide)
  have he n : AEStronglyMeasurable (fun s => ‖S n (u s) - u s‖ ^ 2) ν :=
    (((S n).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u)).sub
      (Lp.stronglyMeasurable u)).norm.pow 2 |>.aestronglyMeasurable
  have hb n : ∀ᵐ s ∂ν, ‖‖S n (u s) - u s‖ ^ 2‖ ≤ 4 * ‖u s‖ ^ 2 := by
    apply Eventually.of_forall
    intro s
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := (norm_sub_le (S n (u s)) (u s)).trans (add_le_add (hS n (u s)) le_rfl)
    nlinarith [norm_nonneg (u s), norm_nonneg (S n (u s) - u s)]
  have hl : Tendsto (fun n => ∫ s, ‖S n (u s) - u s‖ ^ 2 ∂ν) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
      (fun s => 4 * ‖u s‖ ^ 2) he (hi.const_mul 4) hb
      (Eventually.of_forall fun s => by
        simpa only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] using
          ((hlim (u s)).sub
            (tendsto_const_nhds : Tendsto (fun _ : ℕ => u s) atTop (𝓝 (u s)))).norm.pow 2)
  have hidentity n : ‖(S n).compLp u - u‖ ^ 2 = ∫ s, ‖S n (u s) - u s‖ ^ 2 ∂ν := by
    rw [← time_norm_sq ν]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((S n).compLp u) u, (S n).coeFn_compLp u] with s hs ht
    rw [hs]
    dsimp only [Pi.sub_apply]
    rw [ht]
  have hn : Tendsto (fun n => ‖(S n).compLp u - u‖) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n => ‖(S n).compLp u - u‖ ^ 2) atTop (𝓝 0) := by
      simpa only [hidentity] using hl
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  exact ⟨tendsto_iff_norm_sub_tendsto_zero.mpr hn, hl⟩

private lemma time_energy_pair (g : SmoothRiemannianMetric I M) (D : Set M)
    (ν : Measure ℝ) (u v : Lp (scalarRelativeFormDomain g D) 2 ν) :
    let j := (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
    Integrable (fun s => scalarMinimalEnergy g (u s) (v s)) ν ∧
      (∫ s, scalarMinimalEnergy g (u s) (v s) ∂ν) =
        ⟪u, v⟫_ℝ - ⟪j.compLp u, j.compLp v⟫_ℝ := by
  intro j
  have h := (L2.integrable_inner (𝕜 := ℝ) u v).sub
    (L2.integrable_inner (𝕜 := ℝ) (j.compLp u) (j.compLp v))
  have hae : (fun s => ⟪u s, v s⟫_ℝ - ⟪(j.compLp u) s, (j.compLp v) s⟫_ℝ) =ᵐ[ν]
      (fun s => scalarMinimalEnergy g (u s) (v s)) := by
    filter_upwards [j.coeFn_compLp u, j.coeFn_compLp v] with s hs ht
    rw [hs, ht]
    rfl
  refine ⟨h.congr hae, ?_⟩
  rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner u v)
    (L2.integrable_inner _ _)]
  exact integral_congr_ae hae.symm

private lemma compact_gradient_integrable (g : SmoothRiemannianMetric I M) (f : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hc : HasCompactSupport f) :
    Integrable (fun x => g.inner x (gradFun g f x) (gradFun g f x))
      (riemannianVolumeMeasure I M g) := by
  let : IsFiniteMeasureOnCompacts (riemannianVolumeMeasure I M g) :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hp : Continuous (fun x => g.inner x (gradFun g f x) (gradFun g f x)) :=
    TangentBundle.continuous_g_inner_of_smooth_sections g (gradG g ⟨f, hf⟩) (gradG g ⟨f, hf⟩)
  apply hp.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact hc
  intro x hx
  by_contra hnot
  have hz : gradFun g f x = 0 := by
    by_contra hne
    exact hnot (support_gradFun_subset g f hne)
  exact hx (by simp only [hz, map_zero])

private lemma projection_geometry (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (hmono : Monotone (scalarRelativeCountableSpan g D v hv))
    (hd : Dense (⋃ n, (scalarRelativeCountableSpan g D v hv n :
      Set (scalarRelativeFormDomain g D)))) :
    let P := scalarRelativeCountableSpan g D v hv
    let proj := scalarRelativeCountableProjection g D v hv
    let S := fun n => (P n).subtypeL.comp (proj n)
    (∀ n x, ‖S n x‖ ≤ ‖x‖) ∧
      ∀ x, Tendsto (fun n => S n x) atTop (𝓝 x) := by
  intro P proj S
  let : ∀ n, CompleteSpace (P n) := fun n => FiniteDimensional.complete ℝ (P n)
  let : ∀ n, (P n).HasOrthogonalProjection := fun n => .ofCompleteSpace (P n)
  have hS n x : ‖S n x‖ ≤ ‖x‖ := by
    change ‖(P n).orthogonalProjectionOnto x‖ ≤ ‖x‖
    exact (P n).norm_orthogonalProjectionOnto_apply_le x
  have hdSup : Dense ((iSup P : Submodule ℝ (scalarRelativeFormDomain g D)) :
      Set (scalarRelativeFormDomain g D)) := by
    apply hd.mono
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact (le_iSup P n) hn
  have htop : ⊤ ≤ (⨆ n, P n).topologicalClosure :=
    (Submodule.dense_iff_topologicalClosure_eq_top.mp hdSup).symm.le
  refine ⟨hS, ?_⟩
  intro x
  simpa only [S, proj, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    scalarRelativeCountableProjection, Submodule.coe_orthogonalProjectionOnto_apply] using
    Submodule.starProjection_tendsto_self P hmono x htop

private lemma finite_physical (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ) ∞ (J n b) ∧ HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g))
    (hcom : ∀ n (b : scalarRelativeCountableSpan g D v hv n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ : SmoothCcTensorH1 g 0 0) =
        ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0))
    (hclass : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem n b).toLp (J n b)) (n : ℕ) (b : scalarRelativeCountableSpan g D v hv n) :
    Integrable (fun x => (J n b x) ^ 2) (riemannianVolumeMeasure I M g) ∧
      (∫ x, (J n b x) ^ 2 ∂riemannianVolumeMeasure I M g) =
        ‖scalarH1ToL2 g (b : scalarRelativeFormDomain g D)‖ ^ 2 ∧
      (∫ x, g.inner x (gradFun g (J n b) x) (gradFun g (J n b) x)
        ∂riemannianVolumeMeasure I M g) =
          scalarMinimalEnergy g (b : scalarRelativeFormDomain g D)
            (b : scalarRelativeFormDomain g D) := by
  have h := scalar_pairing (riemannianVolumeMeasure I M g) (J n b) (J n b) (hmem n b) (hmem n b)
  refine ⟨by simpa only [pow_two] using h.1, ?_, ?_⟩
  · have he := h.2
    rw [← hclass, real_inner_self_eq_norm_sq] at he
    simpa only [pow_two] using he
  · have he := scalarMinimalEnergy_smoothToTensorH1Compl g
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ : SmoothCcTensorH1 g 0 0)
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ : SmoothCcTensorH1 g 0 0)
    simpa only [hcom, SmoothCcTensor.scalar0_ofScalar] using he.symm

private lemma time_evolution_sq_bound (g : SmoothRiemannianMetric I M) (D : Set M)
    (T : NNReal) (f : scalarRelativeL2Domain g D) :
    ‖scalarRelativeTimeEvolution g D T f‖ ^ 2 ≤ ((T : ℝ) + 1 / 2) * ‖f‖ ^ 2 := by
  have hn : ‖scalarRelativeTimeEvolution g D T f‖ ≤ Real.sqrt ((T : ℝ) + 1 / 2) * ‖f‖ :=
    ((scalarRelativeTimeEvolution g D T).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (norm_scalarRelativeTimeEvolution_le g D T) (norm_nonneg f))
  have hs := (sq_le_sq₀ (norm_nonneg (scalarRelativeTimeEvolution g D T f))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f))).2 hn
  rwa [mul_pow, Real.sq_sqrt (by positivity)] at hs

private def spatialProperties (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ) ∞ (J n b) ∧ HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g)) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ := (scalarH1ToL2 g).comp Q.subtypeL
  let P := scalarRelativeCountableSpan g D v hv
  let K := scalarRelativeL2Domain g D
     let F := scalarRelativeToL2 g D
     let Z := scalarRelativeL2Evolution g D
     ∀ (T : NNReal) (f : K),
       let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
       let u : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
       let proj : ∀ n, Q →L[ℝ] P n := fun n =>
         scalarRelativeCountableProjection g D v hv n
       let S : ℕ → Q →L[ℝ] Q := fun n => (P n).subtypeL.comp (proj n)
       let c : ∀ n, Lp (P n) 2 ν := fun n => (proj n).compLp u
       let un : ℕ → Lp Q 2 ν := fun n => (S n).compLp u
       let q : ∀ n, ℝ → P n := fun n s => proj n (u s)
       let w : ℕ → ℝ → M → ℝ := fun n s => J n (q n s)
       let massn : ℕ → ℝ → ℝ := fun n s => ∫ x, (w n s x) ^ 2 ∂μ
       let energyn : ℕ → ℝ → ℝ := fun n s =>
         ∫ x, g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x) ∂μ
       (∀ᵐ s ∂ν, F (u s) = Z (Real.toNNReal s) f) ∧
       (∀ n, StronglyMeasurable (q n) ∧ MemLp (q n) 2 ν ∧
         (∀ x, StronglyMeasurable (fun s => w n s x))) ∧
       (∀ n, ∀ᵐ s ∂ν, c n s = q n s ∧ un n s = (q n s : Q)) ∧
       (∀ n s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n s) ∧
         HasCompactSupport (w n s) ∧
         tsupport (w n s) ⊆ scalarRelativeTimeCompactSupport v n ∧
         tsupport (w n s) ⊆ D ∧
         MemLp (w n s) 2 μ ∧
         Integrable (fun x => (w n s x) ^ 2) μ ∧
         Integrable (fun x =>
           g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x)) μ) ∧
       (∀ n s, scalarRelativeCompactLift g D (w n s)
         (hJ n (q n s)).1 (hJ n (q n s)).2.1 (hJ n (q n s)).2.2 = (q n s : Q)) ∧
       (∀ n s, j (q n s : Q) = (hmem n (q n s)).toLp (w n s)) ∧
       (∀ n s, massn n s = ‖j (q n s : Q)‖ ^ 2 ∧
         energyn n s = scalarMinimalEnergy g (q n s : Q) (q n s : Q) ∧
         massn n s + energyn n s = ‖(q n s : Q)‖ ^ 2 ∧
         0 ≤ massn n s ∧ 0 ≤ energyn n s) ∧
       (∀ n, Integrable (massn n) ν ∧ Integrable (energyn n) ν ∧
         (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) = ‖un n‖ ^ 2 ∧
         ‖un n‖ ≤ ‖u‖ ∧
         (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) ≤
           ((T : ℝ) + 1 / 2) * ‖f‖ ^ 2) ∧
       Tendsto un atTop (𝓝 u) ∧
       Tendsto (fun n => j.compLp (un n)) atTop (𝓝 (j.compLp u)) ∧
       Tendsto (fun n => F.compLp (un n)) atTop (𝓝 (F.compLp u)) ∧
       Tendsto (fun n => ∫ s, ‖(q n s : Q) - u s‖ ^ 2 ∂ν) atTop (𝓝 0) ∧
       Integrable (fun s => ‖Z (Real.toNNReal s) f‖ ^ 2) ν ∧
       Integrable (fun s => scalarMinimalEnergy g (u s) (u s)) ν ∧
       Tendsto (fun n => ∫ s, massn n s ∂ν) atTop
         (𝓝 (∫ s, ‖Z (Real.toNNReal s) f‖ ^ 2 ∂ν)) ∧
       Tendsto (fun n => ∫ s, energyn n s ∂ν) atTop
         (𝓝 (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν)) ∧
       (‖Z T f‖ ^ 2 + 2 * (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν) = ‖f‖ ^ 2) ∧
       (∀ b : Q, F b = f → ∀ᵐ s ∂ν,
         u s = scalarRelativeEvolution g D (Real.toNNReal s) b) ∧
       (∀ u' : Lp Q 2 ν, (∀ᵐ s ∂ν, F (u' s) = Z (Real.toNNReal s) f) → u' = u) ∧
       (T = 0 → u = 0 ∧ ∀ n, un n = 0 ∧
         (∫ s, massn n s ∂ν) = 0 ∧ (∫ s, energyn n s ∂ν) = 0)

private lemma spatial_properties (g : SmoothRiemannianMetric I M) (D : Set M)
    (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (v i) ∧ HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D)
    (J : ∀ n, scalarRelativeCountableSpan g D v hv n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n b, ContMDiff I 𝓘(ℝ) ∞ (J n b) ∧ HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n b, MemLp (J n b) 2 (riemannianVolumeMeasure I M g))
    (hcom : ∀ n (b : scalarRelativeCountableSpan g D v hv n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ : SmoothCcTensorH1 g 0 0) =
        ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0))
    (hclass : ∀ n (b : scalarRelativeCountableSpan g D v hv n),
      scalarH1ToL2 g ((b : scalarRelativeFormDomain g D) : TensorH1Compl g 0 0) =
        (hmem n b).toLp (J n b))
    (hJs : ∀ n b, tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n)
    (hmono : Monotone (scalarRelativeCountableSpan g D v hv))
    (hd : Dense (⋃ n, (scalarRelativeCountableSpan g D v hv n :
      Set (scalarRelativeFormDomain g D)))) : spatialProperties g D v hv J hJ hmem := by
  intro T f
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let K := scalarRelativeL2Domain g D
  let F := scalarRelativeToL2 g D
  let Z := scalarRelativeL2Evolution g D
  let P := scalarRelativeCountableSpan g D v hv
  let j : Q →L[ℝ] Lp ℝ 2 μ := (scalarH1ToL2 g).comp Q.subtypeL
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
  let u : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
  let proj := scalarRelativeCountableProjection g D v hv
  let S : ℕ → Q →L[ℝ] Q := fun n => (P n).subtypeL.comp (proj n)
  let c : ∀ n, Lp (P n) 2 ν := fun n => (proj n).compLp u
  let un : ℕ → Lp Q 2 ν := fun n => (S n).compLp u
  let q : ∀ n, ℝ → P n := fun n s => proj n (u s)
  let w : ℕ → ℝ → M → ℝ := fun n s => J n (q n s)
  let massn : ℕ → ℝ → ℝ := fun n s => ∫ x, (w n s x) ^ 2 ∂μ
  let energyn : ℕ → ℝ → ℝ := fun n s =>
    ∫ x, g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x) ∂μ
  obtain ⟨hS, hlim⟩ := projection_geometry g D v hv hmono hd
  have htime := projection_time_convergence ν S hS hlim u
  have hUn : Tendsto un atTop (𝓝 u) := htime.1
  have hjUn : Tendsto (fun n => j.compLp (un n)) atTop (𝓝 (j.compLp u)) :=
    ((j.compLpL 2 ν).continuous.tendsto u).comp hUn
  have hFUn : Tendsto (fun n => F.compLp (un n)) atTop (𝓝 (F.compLp u)) :=
    ((F.compLpL 2 ν).continuous.tendsto u).comp hUn
  have hrep n : ∀ᵐ s ∂ν, c n s = q n s ∧ un n s = (q n s : Q) := by
    filter_upwards [(proj n).coeFn_compLp u, (S n).coeFn_compLp u] with s hs ht
    exact ⟨hs, ht⟩
  have hmeas n : StronglyMeasurable (q n) :=
    (proj n).continuous.comp_stronglyMeasurable (Lp.stronglyMeasurable u)
  have hmemq n : MemLp (q n) 2 ν := (proj n).comp_memLp u
  have hcore n s := finite_physical g D v hv J hJ hmem hcom hclass n (q n s)
  have hscalar n s : Integrable (fun x => (w n s x) ^ 2) μ ∧
      massn n s = ‖j (q n s : Q)‖ ^ 2 := ⟨(hcore n s).1, (hcore n s).2.1⟩
  have henergy n s : energyn n s = scalarMinimalEnergy g (q n s : Q) (q n s : Q) :=
    (hcore n s).2.2
  have hnorm n s : massn n s + energyn n s = ‖(q n s : Q)‖ ^ 2 := by
    rw [(hscalar n s).2, henergy]
    exact norm_scalarH1ToL2_sq_add_scalarMinimalEnergy g (q n s : Q)
  have hMrep n : (fun s => massn n s) =ᵐ[ν] (fun s => ‖(j.compLp (un n)) s‖ ^ 2) := by
    filter_upwards [hrep n, j.coeFn_compLp (un n)] with s hs ht
    rw [ht, hs.2]
    exact (hscalar n s).2
  have hErep n : (fun s => energyn n s) =ᵐ[ν]
      (fun s => scalarMinimalEnergy g (un n s) (un n s)) := by
    filter_upwards [hrep n] with s hs
    rw [hs.2]
    exact henergy n s
  have hiM n : Integrable (massn n) ν :=
    ((Lp.memLp (j.compLp (un n))).integrable_norm_pow (by decide)).congr (hMrep n).symm
  have hiE n : Integrable (energyn n) ν :=
    (time_energy_pair g D ν (un n) (un n)).1.congr (hErep n).symm
  have hIM n : (∫ s, massn n s ∂ν) = ‖j.compLp (un n)‖ ^ 2 :=
    (integral_congr_ae (hMrep n)).trans (time_norm_sq ν _)
  have hIE n : (∫ s, energyn n s ∂ν) = ‖un n‖ ^ 2 - ‖j.compLp (un n)‖ ^ 2 := by
    rw [integral_congr_ae (hErep n), (time_energy_pair g D ν (un n) (un n)).2,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hSum n : (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) = ‖un n‖ ^ 2 := by
    rw [hIM, hIE]
    ring
  have hUnbound n : ‖un n‖ ≤ ‖u‖ := by
    have hs : ‖S n‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound (S n) (by norm_num)
      (fun x => by simpa only [one_mul] using hS n x)
    exact ((S n).norm_compLp_le u).trans (mul_le_of_le_one_left (norm_nonneg u) hs)
  have huBound := time_evolution_sq_bound g D T f
  have hSumBound n : (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) ≤
      ((T : ℝ) + 1 / 2) * ‖f‖ ^ 2 := by
    rw [hSum]
    exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 (hUnbound n)).trans huBound
  have hreal : ∀ᵐ s ∂ν, F (u s) = Z (Real.toNNReal s) f :=
    scalarRelativeTimeEvolution_realizes g D T f
  have hFj (b : Q) : (F b : Lp ℝ 2 μ) = j b := rfl
  have hZrep : (fun s => ‖(j.compLp u) s‖ ^ 2) =ᵐ[ν]
      (fun s => ‖Z (Real.toNNReal s) f‖ ^ 2) := by
    filter_upwards [j.coeFn_compLp u, hreal] with s hs ht
    rw [hs]
    have h := congrArg (fun b : K => ‖b‖ ^ 2) ht
    change ‖(F (u s) : Lp ℝ 2 μ)‖ ^ 2 = ‖Z (Real.toNNReal s) f‖ ^ 2 at h
    rw [hFj] at h
    exact h
  have hIZ : (∫ s, ‖Z (Real.toNNReal s) f‖ ^ 2 ∂ν) = ‖j.compLp u‖ ^ 2 :=
    (integral_congr_ae hZrep.symm).trans (time_norm_sq ν _)
  have hIEu : (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν) =
      ‖u‖ ^ 2 - ‖j.compLp u‖ ^ 2 := by
    rw [(time_energy_pair g D ν u u).2, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hMassLimit : Tendsto (fun n => ∫ s, massn n s ∂ν) atTop
      (𝓝 (∫ s, ‖Z (Real.toNNReal s) f‖ ^ 2 ∂ν)) := by
    simp only [hIM, hIZ]
    exact hjUn.norm.pow 2
  have hEnergyLimit : Tendsto (fun n => ∫ s, energyn n s ∂ν) atTop
      (𝓝 (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν)) := by
    simp only [hIE, hIEu]
    exact (hUn.norm.pow 2).sub (hjUn.norm.pow 2)
  have hEnonneg n s : 0 ≤ energyn n s := by
    rw [henergy]
    exact scalarMinimalEnergy_nonneg g (q n s : Q)
  refine ⟨hreal, ?_, hrep, ?_, ?_, (fun n s => hclass n (q n s)),
    (fun n s => ⟨(hscalar n s).2, henergy n s, hnorm n s,
      integral_nonneg (fun x => sq_nonneg _), hEnonneg n s⟩),
    (fun n => ⟨hiM n, hiE n, hSum n, hUnbound n, hSumBound n⟩),
    hUn, hjUn, hFUn, htime.2,
    ((Lp.memLp (j.compLp u)).integrable_norm_pow (by decide)).congr hZrep,
    (time_energy_pair g D ν u u).1, hMassLimit, hEnergyLimit,
    (scalarRelativeTimeEvolution_energy_identity g D T f).2, ?_,
    (fun u' hu' => scalarRelativeTimeEvolution_unique g D T f u' hu'), ?_⟩
  · intro n
    refine ⟨hmeas n, hmemq n, ?_⟩
    intro x
    exact (scalarRelativeTimeEval g D v hv n (J n) x).continuous.comp_stronglyMeasurable (hmeas n)
  · intro n s
    exact ⟨(hJ n (q n s)).1, (hJ n (q n s)).2.1, hJs n (q n s),
      (hJ n (q n s)).2.2, hmem n (q n s), (hscalar n s).1,
      compact_gradient_integrable g (w n s) (hJ n (q n s)).1 (hJ n (q n s)).2.1⟩
  · intro n s
    apply Subtype.ext
    exact hcom n (q n s)
  · intro b hb
    rw [← hb]
    exact scalarRelativeTimeEvolution_ae_native g D T b
  · intro hT
    have hν : ν = 0 := by simp [ν, hT]
    have hbot : ae ν = ⊥ := by simp [hν]
    have hu : u = 0 := by
      apply Lp.ext
      rw [hbot]
      exact Filter.eventually_bot
    refine ⟨hu, ?_⟩
    intro n
    refine ⟨?_, ?_, ?_⟩
    · change (S n).compLpL 2 ν u = 0
      rw [hu, map_zero]
    · exact integral_eq_zero_of_ae (by rw [hbot]; exact Filter.eventually_bot)
    · exact integral_eq_zero_of_ae (by rw [hbot]; exact Filter.eventually_bot)

private def completeJointProp
    (g : SmoothRiemannianMetric I M) (D : Set M) : Prop :=
  let μ := riemannianVolumeMeasure I M g
  let Q := scalarRelativeFormDomain g D
  let j : Q →L[ℝ] Lp ℝ 2 μ :=
    (scalarH1ToL2 g).comp (scalarRelativeFormDomain g D).subtypeL
  ∃ (v : ℕ → M → ℝ)
    (hv : ∀ i, ContMDiff I 𝓘(ℝ, ℝ) ∞ (v i) ∧
      HasCompactSupport (v i) ∧ tsupport (v i) ⊆ D),
  let a : ℕ → Q := fun i =>
    scalarRelativeCompactLift g D (v i) (hv i).1 (hv i).2.1 (hv i).2.2
  let P := scalarRelativeCountableSpan g D v hv
  DenseRange a ∧ Dense (⋃ n, (P n : Set Q)) ∧
  (∀ n, FiniteDimensional ℝ (P n)) ∧
  ∃ (hmono : Monotone P)
    (J : ∀ n, P n →ₗ[ℝ] (M → ℝ))
    (hJ : ∀ n (b : P n), ContMDiff I 𝓘(ℝ, ℝ) ∞ (J n b) ∧
      HasCompactSupport (J n b) ∧ tsupport (J n b) ⊆ D)
    (hmem : ∀ n (b : P n), MemLp (J n b) 2 μ),
    (∀ n, Function.Injective (J n)) ∧
    (∀ m n (hmn : m ≤ n) (b : P m),
      J m b = J n (Submodule.inclusion (hmono hmn) b)) ∧
    (∀ n (b : P n), smoothToTensorH1Compl g 0 0
      (⟨SmoothCcTensor.ofScalar g (J n b) (hJ n b).1 (hJ n b).2.1⟩ :
        SmoothCcTensorH1 g 0 0) = ((b : Q) : TensorH1Compl g 0 0)) ∧
    (∀ n (b : P n), j (b : Q) = (hmem n b).toLp (J n b)) ∧
    (scalarRelativeTimeCompactSupport v 0 = ∅) ∧
    (∀ n, IsCompact (scalarRelativeTimeCompactSupport v n) ∧
      scalarRelativeTimeCompactSupport v n ⊆ D) ∧
    (∀ n (b : P n), tsupport (J n b) ⊆ scalarRelativeTimeCompactSupport v n) ∧
    (
    ∀ (r : ℝ) (hr : 0 < r) (b : Q) (φ : ℝ → Q), ContDiff ℝ 1 φ →
      let B := scalarRelativeBoundedGenerator g D r hr
      let Z : ℝ → Q := fun t => scalarRelativeBoundedEvolution g D r hr t b
      let Zd : ℝ → Q := fun t => -(B (Z t))
      let F : ℝ → Lp ℝ 2 μ := fun t => r • j (Z t)
      let Y : ℝ → Q := fun t => scalarRelativeVariationalSolution g D r hr (F t)
      let p : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (Y t)
      let q : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (φ t)
      let qd : ∀ n, ℝ → P n := fun n t =>
        scalarRelativeCountableProjection g D v hv n (deriv φ t)
      let w : ℕ → ℝ → M → ℝ := fun n t => J n (p n t)
      let z : ℕ → ℝ → M → ℝ := fun n t => J n (q n t)
      let zp : ℕ → ℝ → M → ℝ := fun n t => J n (qd n t)
      let mass : ℝ → ℝ := fun t => ⟪j (Z t), j (φ t)⟫_ℝ
      let test : ℝ → ℝ := fun t => ⟪j (Z t), j (deriv φ t)⟫_ℝ
      let energy : ℝ → ℝ := fun t => scalarMinimalEnergy g (Y t) (φ t)
      let massd : ℝ → ℝ := fun t => test t - energy t
      let massn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * z n t x ∂μ
      let testn : ℕ → ℝ → ℝ := fun n t => ∫ x, (j (Z t)) x * zp n t x ∂μ
      let massdn : ℕ → ℝ → ℝ := fun n t =>
        (∫ x, (j (Zd t)) x * z n t x ∂μ) + testn n t
      let energyn : ℕ → ℝ → ℝ := fun n t =>
        ∫ x, g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x) ∂μ
      let residual : ℕ → ℝ → ℝ := fun n t =>
        massdn n t + energyn n t - testn n t
      Z 0 = b ∧ ContDiff ℝ 1 Z ∧ Continuous Zd ∧
      ContDiff ℝ 1 F ∧ ContDiff ℝ 1 Y ∧
      (∀ t, HasDerivAt Z (Zd t) t ∧ deriv Z t = Zd t) ∧
      (∀ t (c : Q), scalarMinimalEnergy g (Y t) c = -⟪j (Zd t), j c⟫_ℝ) ∧
      (∀ n t, w n t = scalarRelativeTimeStage g D v hv J n Y t ∧
        z n t = scalarRelativeTimeStage g D v hv J n φ t ∧
        zp n t = scalarRelativeTimeStageDerivative g D v hv J n φ t) ∧
      (∀ n x, ContDiff ℝ 1 (fun t => w n t x) ∧
        ContDiff ℝ 1 (fun t => z n t x) ∧ Continuous (fun t => zp n t x)) ∧
      (∀ n x t, HasDerivAt (fun s => z n s x) (zp n t x) t) ∧
      (∀ n t,
        Integrable (fun x => (j (Z t)) x * z n t x) μ ∧
        Integrable (fun x => (j (Zd t)) x * z n t x) μ ∧
        Integrable (fun x => (j (Z t)) x * zp n t x) μ ∧
        Integrable (fun x =>
          g.inner x (gradFun g (w n t) x) (gradFun g (z n t) x)) μ) ∧
      (∀ n t,
        massn n t = ⟪j (Z t), j (q n t : Q)⟫_ℝ ∧
        testn n t = ⟪j (Z t), j (qd n t : Q)⟫_ℝ ∧
        massdn n t = ⟪j (Zd t), j (q n t : Q)⟫_ℝ +
          ⟪j (Z t), j (qd n t : Q)⟫_ℝ ∧
        energyn n t = scalarMinimalEnergy g (p n t : Q) (q n t : Q)) ∧
      (∀ n t, massdn n t + scalarMinimalEnergy g (Y t) (q n t : Q) -
        testn n t = 0) ∧
      ContDiff ℝ 1 mass ∧ Continuous massd ∧
      Continuous energy ∧ Continuous test ∧
      (∀ t, HasDerivAt mass (massd t) t) ∧
      (∀ n, ContDiff ℝ 1 (massn n) ∧ Continuous (massdn n) ∧
        Continuous (energyn n) ∧ Continuous (testn n) ∧ Continuous (residual n)) ∧
      (∀ n t, HasDerivAt (massn n) (massdn n t) t) ∧
      (∀ T : Set ℝ, IsCompact T →
        TendstoUniformlyOn massn mass atTop T ∧
        TendstoUniformlyOn massdn massd atTop T ∧
        TendstoUniformlyOn energyn energy atTop T ∧
        TendstoUniformlyOn testn test atTop T ∧
        TendstoUniformlyOn residual (fun _ => (0 : ℝ)) atTop T) ∧
      (∀ n x, tsupport (fun t => z n t x) ⊆ tsupport φ ∧
        tsupport (fun t => zp n t x) ⊆ tsupport φ) ∧
      ∀ s t : ℝ,
        IntervalIntegrable mass volume s t ∧
        IntervalIntegrable massd volume s t ∧
        IntervalIntegrable energy volume s t ∧
        IntervalIntegrable test volume s t ∧
        (∀ n,
          IntervalIntegrable (massn n) volume s t ∧
          IntervalIntegrable (massdn n) volume s t ∧
          IntervalIntegrable (energyn n) volume s t ∧
          IntervalIntegrable (testn n) volume s t ∧
          IntervalIntegrable (residual n) volume s t ∧
          IntegrableOn (fun τ => |residual n τ|) (Icc s t) (volume : Measure ℝ)) ∧
        (∀ n, (∫ τ in s..t, massdn n τ) = massn n t - massn n s) ∧
        ((∫ τ in s..t, massd τ) = mass t - mass s) ∧
        (mass t - mass s + (∫ τ in s..t, energy τ) -
          (∫ τ in s..t, test τ) = 0) ∧
        (∀ n, (∫ τ in s..t, residual n τ) = massn n t - massn n s +
          (∫ τ in s..t, energyn n τ) - (∫ τ in s..t, testn n τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massn n τ) atTop
          (𝓝 (∫ τ in s..t, mass τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, massdn n τ) atTop
          (𝓝 (∫ τ in s..t, massd τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, energyn n τ) atTop
          (𝓝 (∫ τ in s..t, energy τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, testn n τ) atTop
          (𝓝 (∫ τ in s..t, test τ)) ∧
        Tendsto (fun n => ∫ τ in s..t, residual n τ) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ τ in Icc s t, |residual n τ| ∂(volume : Measure ℝ))
          atTop (𝓝 0) ∧
        (tsupport φ ⊆ Ioo s t →
          mass s = 0 ∧ mass t = 0 ∧
          (∫ τ in s..t, energy τ) = (∫ τ in s..t, test τ) ∧
          (∀ n, massn n s = 0 ∧ massn n t = 0) ∧
          Tendsto (fun n => (∫ τ in s..t, energyn n τ) -
            (∫ τ in s..t, testn n τ)) atTop (𝓝 0))
    ) ∧
    (let K := scalarRelativeL2Domain g D
     let F := scalarRelativeToL2 g D
     let Z := scalarRelativeL2Evolution g D
     ∀ (T : NNReal) (f : K),
       let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
       let u : Lp Q 2 ν := scalarRelativeTimeEvolution g D T f
       let proj : ∀ n, Q →L[ℝ] P n := fun n =>
         scalarRelativeCountableProjection g D v hv n
       let S : ℕ → Q →L[ℝ] Q := fun n => (P n).subtypeL.comp (proj n)
       let c : ∀ n, Lp (P n) 2 ν := fun n => (proj n).compLp u
       let un : ℕ → Lp Q 2 ν := fun n => (S n).compLp u
       let q : ∀ n, ℝ → P n := fun n s => proj n (u s)
       let w : ℕ → ℝ → M → ℝ := fun n s => J n (q n s)
       let massn : ℕ → ℝ → ℝ := fun n s => ∫ x, (w n s x) ^ 2 ∂μ
       let energyn : ℕ → ℝ → ℝ := fun n s =>
         ∫ x, g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x) ∂μ
       (∀ᵐ s ∂ν, F (u s) = Z (Real.toNNReal s) f) ∧
       (∀ n, StronglyMeasurable (q n) ∧ MemLp (q n) 2 ν ∧
         (∀ x, StronglyMeasurable (fun s => w n s x))) ∧
       (∀ n, ∀ᵐ s ∂ν, c n s = q n s ∧ un n s = (q n s : Q)) ∧
       (∀ n s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (w n s) ∧
         HasCompactSupport (w n s) ∧
         tsupport (w n s) ⊆ scalarRelativeTimeCompactSupport v n ∧
         tsupport (w n s) ⊆ D ∧
         MemLp (w n s) 2 μ ∧
         Integrable (fun x => (w n s x) ^ 2) μ ∧
         Integrable (fun x =>
           g.inner x (gradFun g (w n s) x) (gradFun g (w n s) x)) μ) ∧
       (∀ n s, scalarRelativeCompactLift g D (w n s)
         (hJ n (q n s)).1 (hJ n (q n s)).2.1 (hJ n (q n s)).2.2 = (q n s : Q)) ∧
       (∀ n s, j (q n s : Q) = (hmem n (q n s)).toLp (w n s)) ∧
       (∀ n s, massn n s = ‖j (q n s : Q)‖ ^ 2 ∧
         energyn n s = scalarMinimalEnergy g (q n s : Q) (q n s : Q) ∧
         massn n s + energyn n s = ‖(q n s : Q)‖ ^ 2 ∧
         0 ≤ massn n s ∧ 0 ≤ energyn n s) ∧
       (∀ n, Integrable (massn n) ν ∧ Integrable (energyn n) ν ∧
         (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) = ‖un n‖ ^ 2 ∧
         ‖un n‖ ≤ ‖u‖ ∧
         (∫ s, massn n s ∂ν) + (∫ s, energyn n s ∂ν) ≤
           ((T : ℝ) + 1 / 2) * ‖f‖ ^ 2) ∧
       Tendsto un atTop (𝓝 u) ∧
       Tendsto (fun n => j.compLp (un n)) atTop (𝓝 (j.compLp u)) ∧
       Tendsto (fun n => F.compLp (un n)) atTop (𝓝 (F.compLp u)) ∧
       Tendsto (fun n => ∫ s, ‖(q n s : Q) - u s‖ ^ 2 ∂ν) atTop (𝓝 0) ∧
       Integrable (fun s => ‖Z (Real.toNNReal s) f‖ ^ 2) ν ∧
       Integrable (fun s => scalarMinimalEnergy g (u s) (u s)) ν ∧
       Tendsto (fun n => ∫ s, massn n s ∂ν) atTop
         (𝓝 (∫ s, ‖Z (Real.toNNReal s) f‖ ^ 2 ∂ν)) ∧
       Tendsto (fun n => ∫ s, energyn n s ∂ν) atTop
         (𝓝 (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν)) ∧
       (‖Z T f‖ ^ 2 + 2 * (∫ s, scalarMinimalEnergy g (u s) (u s) ∂ν) = ‖f‖ ^ 2) ∧
       (∀ b : Q, F b = f → ∀ᵐ s ∂ν,
         u s = scalarRelativeEvolution g D (Real.toNNReal s) b) ∧
       (∀ u' : Lp Q 2 ν, (∀ᵐ s ∂ν, F (u' s) = Z (Real.toNNReal s) f) → u' = u) ∧
       (T = 0 → u = 0 ∧ ∀ n, un n = 0 ∧
         (∫ s, massn n s ∂ν) = 0 ∧ (∫ s, energyn n s ∂ν) = 0)
    )

private lemma complete_joint (g : SmoothRiemannianMetric I M) (D : Set M) :
    completeJointProp g D := by
  obtain ⟨v, hv, hd, hunion, hfd, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass,
    hK0, hK, hJs, hrate⟩ := exists_dense_scalarRelativeBoundedEvolutionWeakTests g D
  refine ⟨v, hv, hd, hunion, hfd, hmono, J, hJ, hmem, hinj, hcoh, hcom, hclass,
    hK0, hK, hJs, hrate, ?_⟩
  exact spatial_properties g D v hv J hJ hmem hcom hclass hJs hmono hunion

/-- A single supported family retains the native fixed-rate weak tests and gives
physical spatial Bochner approximations of every named finite-time scalar evolution.
The transparent private predicate retains the entire approved joint statement. -/
theorem exists_dense_scalarRelativeTimeEvolutionSpatialApproximation
    (g : SmoothRiemannianMetric I M) (D : Set M) :
    completeJointProp g D := complete_joint g D

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
