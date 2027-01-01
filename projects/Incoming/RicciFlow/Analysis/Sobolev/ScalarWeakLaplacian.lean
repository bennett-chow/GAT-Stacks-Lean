/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarMinimalForm
import RicciFlow.Analysis.Sobolev.ScalarGlobalGradientEnergy
import RicciFlow.Analysis.Sobolev.ScalarGlobalWeakGradient
import RicciFlow.Analysis.Sobolev.ScalarH1Locality
import DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Green.Identities
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The native scalar weak Laplacian

The sign is `Δ = +div grad`. Compact smooth tests characterize the closed
relation defined by the existing minimal energy on the native H¹ completion.
The smooth identification uses local uniqueness, without ambient compactness
or a finite-energy exhaustion. Compact smooth inclusion is not graph-core density.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.DivergenceTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private lemma scalar_core_rep (g : SmoothRiemannianMetric I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hc : HasCompactSupport u) :
    u =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => scalarH1ToL2 g
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g u hu hc⟩) x) := by
  rw [scalarH1ToL2_smoothToTensorH1Compl]
  simpa only [SmoothCcTensor.scalar0_ofScalar] using
    (SmoothCcTensor.memLp_scalar0 g (SmoothCcTensor.ofScalar g u hu hc) 2).coeFn_toLp.symm

private lemma scalar_core_grad (g : SmoothRiemannianMetric I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hc : HasCompactSupport u) :
    (fun x => (scalarGlobalGradient g
      (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g u hu hc⟩) x : E))
      =ᵐ[riemannianVolumeMeasure I M g] (fun x => (gradFun g u x : E)) := by
  simpa only [SmoothCcTensor.scalar0_ofScalar] using
    scalarGlobalGradient_apply_core g ⟨SmoothCcTensor.ofScalar g u hu hc⟩

/-- The actual metric pairing realizes the existing minimal energy. -/
theorem scalarMinimalEnergy_eq_integral_globalGradient (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
      (riemannianVolumeMeasure I M g) ∧
    scalarMinimalEnergy g a b = (∫ x,
      g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
      ∂riemannianVolumeMeasure I M g) := by
  obtain ⟨hi, he⟩ := scalarGlobalGradient_pairing g a b
  refine ⟨hi, ?_⟩
  change ⟪a, b⟫_ℝ - ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ = _
  linarith

/-- A smooth scalar representative has its actual smooth gradient. The metric L²
premise is retained for the weak-pair interface; native H¹ locality already forces
this identification on every compact set. No global compactness is used. -/
theorem scalarGlobalGradient_eq_gradFun_of_smooth_rep (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hrep : u =ᵐ[riemannianVolumeMeasure I M g] (fun x => scalarH1ToL2 g a x))
    (_hgrad : MemLp (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)))
      2 (riemannianVolumeMeasure I M g)) :
    (fun x => (scalarGlobalGradient g a x : E)) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => (gradFun g u x : E)) := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let K := CompactExhaustion.choice M
  have hlocal (n : ℕ) :
      (fun x => (scalarGlobalGradient g a x : E))
        =ᵐ[(riemannianVolumeMeasure I M g).restrict (K n)]
        (fun x => (gradFun g u x : E)) := by
    obtain ⟨χ, hχ, hχzero, _⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior I
        (K.isCompact n).isClosed (K.subset_interior_succ n) (n := ⊤)
    have hχc : HasCompactSupport (χ : M → ℝ) := by
      apply HasCompactSupport.of_support_subset_isCompact (K.isCompact (n + 1))
      intro x hx
      by_contra hnot
      exact hx (hχzero x hnot)
    let v : M → ℝ := fun x => χ x * u x
    have hv : ContMDiff I 𝓘(ℝ) ∞ v := χ.contMDiff.mul hu
    have hvc : HasCompactSupport v := hχc.mul_right
    let b := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g v hv hvc⟩
    have hvnear (x : M) (hx : x ∈ K n) : v =ᶠ[𝓝 x] u := by
      filter_upwards [hχ.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp only [v, hy, one_mul]
    have huv : u =ᵐ[(riemannianVolumeMeasure I M g).restrict (K n)] v := by
      filter_upwards [ae_restrict_mem (K.isCompact n).measurableSet] with x hx
      exact ((hvnear x hx).self_of_nhds).symm
    have hg := scalarGlobalGradient_congr_restrict_of_representatives g (K n)
      a b u v hrep (scalar_core_rep g v hv hvc) huv
    filter_upwards [hg, ae_restrict_of_ae (scalar_core_grad g v hv hvc),
      ae_restrict_mem (K.isCompact n).measurableSet] with x hx hy hxK
    rw [hx, hy]
    change gradFun g v x = gradFun g u x
    simp only [gradFun_def, (hvnear x hxK).mfderiv_eq]
    rfl
  have h := (ae_eq_restrict_iUnion_iff (fun n => K n) _ _).mpr hlocal
  simpa only [K.iUnion_eq, Measure.restrict_univ] using h


/-- The weak Laplacian has the sign `+div grad`, tested against actual compact
smooth scalar functions and the physical Riemannian volume. -/
def HasScalarWeakLaplacian (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : Prop :=
  ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ →
    (∫ x, g.inner x (scalarGlobalGradient g a x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, f x * φ x ∂riemannianVolumeMeasure I M g)

private lemma scalar_pair_core (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hc : HasCompactSupport u) :
    scalarMinimalEnergy g a
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g u hu hc⟩) =
      ∫ x, g.inner x (scalarGlobalGradient g a x) (gradFun g u x)
        ∂riemannianVolumeMeasure I M g := by
  rw [(scalarMinimalEnergy_eq_integral_globalGradient g a _).2]
  apply integral_congr_ae
  filter_upwards [scalar_core_grad g u hu hc] with x hx
  rw [hx]

omit [I.Boundaryless] in
private lemma scalar_inner_mul (g : SmoothRiemannianMetric I M)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    ⟪f, h⟫_ℝ = ∫ x, f x * h x ∂riemannianVolumeMeasure I M g := by
  simp only [L2.inner_def, Real.inner_apply]

private lemma scalar_inner_core (g : SmoothRiemannianMetric I M)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hc : HasCompactSupport u) :
    ⟪f, scalarH1ToL2 g
      (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g u hu hc⟩)⟫_ℝ =
      ∫ x, f x * u x ∂riemannianVolumeMeasure I M g := by
  rw [scalar_inner_mul]
  apply integral_congr_ae
  filter_upwards [scalar_core_rep g u hu hc] with x hx
  rw [← hx]

/-- Both physical compact-test products are integrable for every native pair. -/
theorem scalarWeakLaplacian_compact_test_integrable (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => f x * φ x) (riemannianVolumeMeasure I M g) := by
  let b := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g φ hφ hc⟩
  constructor
  · apply (scalarGlobalGradient_pairing g a b).1.congr
    filter_upwards [scalar_core_grad g φ hφ hc] with x hx
    exact congrArg (g.inner x (scalarGlobalGradient g a x)) hx
  · apply ((Lp.memLp f).integrable_mul (Lp.memLp (scalarH1ToL2 g b))).congr
    filter_upwards [scalar_core_rep g φ hφ hc] with x hx
    exact congrArg (f x * ·) hx.symm

/-- Compact smooth testing is equivalent to the original minimal-energy equation
against every native H¹ element, by actual compact-core density. -/
theorem hasScalarWeakLaplacian_iff_energy (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    HasScalarWeakLaplacian g a f ↔
      ∀ b : TensorH1Compl g 0 0, scalarMinimalEnergy g a b = -⟪f, scalarH1ToL2 g b⟫_ℝ := by
  constructor
  · intro h b
    refine (dense_scalar_lifts_tensorH1Compl g).induction
      (P := fun c => scalarMinimalEnergy g a c = -⟪f, scalarH1ToL2 g c⟫_ℝ) ?_ ?_ b
    · rintro c ⟨φ, hφ, hc, rfl⟩
      rw [scalar_pair_core, scalar_inner_core]
      exact h φ hφ hc
    · exact isClosed_eq (scalarMinimalEnergy g a).continuous
        (continuous_const.inner (scalarH1ToL2 g).continuous).neg
  · intro h φ hφ hc
    have he := h (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g φ hφ hc⟩)
    rwa [scalar_pair_core, scalar_inner_core] at he

/-- The compact-test equation extends to a global physical Green identity for
all native H¹ tests, with integrability of both displayed products. -/
theorem hasScalarWeakLaplacian_green (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (h : HasScalarWeakLaplacian g a f) (b : TensorH1Compl g 0 0) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => f x * scalarH1ToL2 g b x) (riemannianVolumeMeasure I M g) ∧
    (∫ x, g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, f x * scalarH1ToL2 g b x ∂riemannianVolumeMeasure I M g) := by
  refine ⟨(scalarGlobalGradient_pairing g a b).1,
    (Lp.memLp f).integrable_mul (Lp.memLp (scalarH1ToL2 g b)), ?_⟩
  rw [← (scalarMinimalEnergy_eq_integral_globalGradient g a b).2,
    (hasScalarWeakLaplacian_iff_energy g a f).mp h b, scalar_inner_mul]

/-- The actual dense range of the scalar realization makes the Laplacian unique. -/
theorem hasScalarWeakLaplacian_unique (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : HasScalarWeakLaplacian g a f) (hh : HasScalarWeakLaplacian g a h) : f = h := by
  apply ext_inner_right ℝ
  intro v
  refine (scalarH1ToL2_denseRange g).induction_on
    (p := fun w => ⟪f, w⟫_ℝ = ⟪h, w⟫_ℝ) v
    (isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)) ?_
  intro b
  have hf' := (hasScalarWeakLaplacian_iff_energy g a f).mp hf b
  have hh' := (hasScalarWeakLaplacian_iff_energy g a h).mp hh b
  linarith

/-- Zero is a native weak-Laplacian graph pair. -/
theorem hasScalarWeakLaplacian_zero (g : SmoothRiemannianMetric I M) :
    HasScalarWeakLaplacian g 0 0 := by
  rw [hasScalarWeakLaplacian_iff_energy]
  intro b
  simp

/-- Native graph pairs are closed under real linear combinations. -/
theorem hasScalarWeakLaplacian_linear_combination (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (r s : ℝ) (ha : HasScalarWeakLaplacian g a f) (hb : HasScalarWeakLaplacian g b h) :
    HasScalarWeakLaplacian g (r • a + s • b) (r • f + s • h) := by
  rw [hasScalarWeakLaplacian_iff_energy] at ha hb ⊢
  intro c
  simp only [map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real, ha c, hb c]
  ring

/-- The canonical weak-Laplacian relation inside native H¹ × scalar L². -/
def scalarWeakLaplacianGraph (g : SmoothRiemannianMetric I M) :
    Submodule ℝ (TensorH1Compl g 0 0 × Lp ℝ 2 (riemannianVolumeMeasure I M g)) where
  carrier := {p | HasScalarWeakLaplacian g p.1 p.2}
  zero_mem' := hasScalarWeakLaplacian_zero g
  add_mem' := by
    intro p q hp hq
    change HasScalarWeakLaplacian g (p.1 + q.1) (p.2 + q.2)
    simpa only [one_smul] using
      hasScalarWeakLaplacian_linear_combination g p.1 q.1 p.2 q.2 1 1 hp hq
  smul_mem' := by
    intro r p hp
    change HasScalarWeakLaplacian g (r • p.1) (r • p.2)
    simpa only [zero_smul, add_zero] using
      hasScalarWeakLaplacian_linear_combination g p.1 0 p.2 0 r 0 hp
        (hasScalarWeakLaplacian_zero g)

/-- Membership is exactly the physical compact-test equation. -/
theorem mem_scalarWeakLaplacianGraph (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    (a, f) ∈ scalarWeakLaplacianGraph g ↔ HasScalarWeakLaplacian g a f := Iff.rfl

/-- The canonical relation is closed in the native H¹ × scalar L² topology. -/
theorem isClosed_scalarWeakLaplacianGraph (g : SmoothRiemannianMetric I M) :
    IsClosed (scalarWeakLaplacianGraph g :
      Set (TensorH1Compl g 0 0 × Lp ℝ 2 (riemannianVolumeMeasure I M g))) := by
  change IsClosed {p : TensorH1Compl g 0 0 × Lp ℝ 2 (riemannianVolumeMeasure I M g) |
    HasScalarWeakLaplacian g p.1 p.2}
  simp_rw [hasScalarWeakLaplacian_iff_energy, ofPred_forall]
  apply isClosed_iInter
  intro b
  apply isClosed_eq
  · exact (((scalarMinimalEnergy g).continuous.comp continuous_fst).clm_apply continuous_const)
  · exact (continuous_snd.inner continuous_const).neg

/-- Strong convergence of both native components preserves the weak Laplacian. -/
theorem hasScalarWeakLaplacian_tendsto (g : SmoothRiemannianMetric I M)
    (a : ℕ → TensorH1Compl g 0 0) (f : ℕ → Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (b : TensorH1Compl g 0 0) (h : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (he : ∀ n, HasScalarWeakLaplacian g (a n) (f n))
    (ha : Tendsto a atTop (𝓝 b)) (hf : Tendsto f atTop (𝓝 h)) :
    HasScalarWeakLaplacian g b h := by
  exact (isClosed_scalarWeakLaplacianGraph g).mem_of_tendsto
    (ha.prodMk_nhds hf) (Eventually.of_forall he)

/-- Two graph pairs satisfy symmetry with the physical scalar L² pairing. -/
theorem hasScalarWeakLaplacian_symm (g : SmoothRiemannianMetric I M)
    (a b : TensorH1Compl g 0 0) (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (ha : HasScalarWeakLaplacian g a f) (hb : HasScalarWeakLaplacian g b h) :
    ⟪f, scalarH1ToL2 g b⟫_ℝ = ⟪scalarH1ToL2 g a, h⟫_ℝ := by
  have h1 := (hasScalarWeakLaplacian_iff_energy g a f).mp ha b
  have h2 := (hasScalarWeakLaplacian_iff_energy g b h).mp hb a
  rw [scalarMinimalEnergy_symm g b a, real_inner_comm (scalarH1ToL2 g a) h] at h2
  linarith

/-- The `+div grad` generator has nonpositive self-pairing, equal to minus energy. -/
theorem hasScalarWeakLaplacian_nonpos (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (h : HasScalarWeakLaplacian g a f) :
    ⟪f, scalarH1ToL2 g a⟫_ℝ = -scalarMinimalEnergy g a a ∧
      ⟪f, scalarH1ToL2 g a⟫_ℝ ≤ 0 := by
  have he := (hasScalarWeakLaplacian_iff_energy g a f).mp h a
  have hn := scalarMinimalEnergy_nonneg g a
  constructor <;> linarith


private lemma smooth_compact_green (g : SmoothRiemannianMetric I M)
    {u φ : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hc : HasCompactSupport φ)
    (hp : Integrable (fun x => g.inner x (gradFun g u x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g)) :
    (∫ x, g.inner x (gradFun g u x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, ΔG g ⟨u, hu⟩ x * φ x ∂riemannianVolumeMeasure I M g) := by
  let X := gradG g ⟨u, hu⟩
  let Y := smoothSmul (I := I) φ hφ X
  have hy : HasCompactSupport Y := hc.smul_right
  have hzero := integral_divergence_eq_zero_of_hasCompactSupport g Y hy
  have hi : Integrable (fun x => ΔG g ⟨u, hu⟩ x * φ x)
      (riemannianVolumeMeasure I M g) :=
    Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
      ((Δ_g_contMDiff g ⟨u, hu⟩).continuous.mul hφ.continuous) hc.mul_left
  have heq (x : M) : divergenceG g Y x =
      ΔG g ⟨u, hu⟩ x * φ x + g.inner x (gradFun g u x) (gradFun g φ x) := by
    rw [divergence_g_smoothSmul]
    have ha : tangentSectionAction X φ x =
        g.inner x (X x) (gradFun g φ x) :=
      tangentSectionAction_eq_inner_grad_g g ⟨φ, hφ⟩ X x
    rw [ha]
    change φ x * ΔG g ⟨u, hu⟩ x + _ = _
    rw [mul_comm (φ x)]
    rfl
  simp_rw [heq] at hzero
  rw [integral_add hi hp] at hzero
  linarith

/-- A smooth representative with physical L² gradient and native L² Laplacian
belongs to the graph, and satisfies global physical Green against every native test. -/
theorem hasScalarWeakLaplacian_of_smooth_rep (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u)
    (hrep : u =ᵐ[riemannianVolumeMeasure I M g] (fun x => scalarH1ToL2 g a x))
    (hgrad : MemLp (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)))
      2 (riemannianVolumeMeasure I M g))
    (hΔ : MemLp (ΔG g ⟨u, hu⟩) 2 (riemannianVolumeMeasure I M g)) :
    HasScalarWeakLaplacian g a (hΔ.toLp (ΔG g ⟨u, hu⟩)) ∧
    ∀ b : TensorH1Compl g 0 0,
      Integrable (fun x => g.inner x (gradFun g u x) (scalarGlobalGradient g b x))
        (riemannianVolumeMeasure I M g) ∧
      Integrable (fun x => ΔG g ⟨u, hu⟩ x * scalarH1ToL2 g b x)
        (riemannianVolumeMeasure I M g) ∧
      scalarMinimalEnergy g a b = (∫ x,
        g.inner x (gradFun g u x) (scalarGlobalGradient g b x)
        ∂riemannianVolumeMeasure I M g) ∧
      (∫ x, g.inner x (gradFun g u x) (scalarGlobalGradient g b x)
        ∂riemannianVolumeMeasure I M g) =
        -(∫ x, ΔG g ⟨u, hu⟩ x * scalarH1ToL2 g b x ∂riemannianVolumeMeasure I M g) := by
  let f := hΔ.toLp (ΔG g ⟨u, hu⟩)
  have hg := scalarGlobalGradient_eq_gradFun_of_smooth_rep g a u hu hrep hgrad
  have he : HasScalarWeakLaplacian g a f := by
    intro φ hφ hc
    have hpair : (fun x => g.inner x (scalarGlobalGradient g a x) (gradFun g φ x))
        =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => g.inner x (gradFun g u x) (gradFun g φ x)) := by
      filter_upwards [hg] with x hx
      rw [hx]
    have hprod : (fun x => f x * φ x) =ᵐ[riemannianVolumeMeasure I M g]
        (fun x => ΔG g ⟨u, hu⟩ x * φ x) := by
      filter_upwards [hΔ.coeFn_toLp] with x hx
      rw [show f x = ΔG g ⟨u, hu⟩ x from hx]
    rw [integral_congr_ae hpair, integral_congr_ae hprod]
    exact smooth_compact_green g hu hφ hc
      ((scalarWeakLaplacian_compact_test_integrable g a f φ hφ hc).1.congr hpair)
  refine ⟨he, fun b => ?_⟩
  have hpair : (fun x => g.inner x (scalarGlobalGradient g a x) (scalarGlobalGradient g b x))
      =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => g.inner x (gradFun g u x) (scalarGlobalGradient g b x)) := by
    filter_upwards [hg] with x hx
    rw [hx]
  have hprod : (fun x => f x * scalarH1ToL2 g b x) =ᵐ[riemannianVolumeMeasure I M g]
      (fun x => ΔG g ⟨u, hu⟩ x * scalarH1ToL2 g b x) := by
    filter_upwards [hΔ.coeFn_toLp] with x hx
    rw [show f x = ΔG g ⟨u, hu⟩ x from hx]
  have hgreen := hasScalarWeakLaplacian_green g a f he b
  refine ⟨hgreen.1.congr hpair, hgreen.2.1.congr hprod,
    (scalarMinimalEnergy_eq_integral_globalGradient g a b).2.trans
      (integral_congr_ae hpair), ?_⟩
  rw [← integral_congr_ae hpair, ← integral_congr_ae hprod]
  exact hgreen.2.2

/-- Every compact smooth scalar lift has its actual native `+div grad` Laplacian
in scalar L² and in the canonical weak graph. This asserts inclusion, not graph density. -/
theorem hasScalarWeakLaplacian_smoothCc (g : SmoothRiemannianMetric I M)
    (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) ∞ u) (hc : HasCompactSupport u) :
    ∃ hΔ : MemLp (ΔG g ⟨u, hu⟩) 2 (riemannianVolumeMeasure I M g),
      HasScalarWeakLaplacian g
        (smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g u hu hc⟩)
        (hΔ.toLp (ΔG g ⟨u, hu⟩)) := by
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hΔ : MemLp (ΔG g ⟨u, hu⟩) 2 (riemannianVolumeMeasure I M g) :=
    (Δ_g_contMDiff g ⟨u, hu⟩).continuous.memLp_of_hasCompactSupport
      (hasCompactSupport_divergence_g g (hasCompactSupport_grad_g g ⟨u, hu⟩ hc))
  let a := smoothToTensorH1Compl g 0 0 ⟨SmoothCcTensor.ofScalar g u hu hc⟩
  have hgrad : MemLp (fun x => Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)))
      2 (riemannianVolumeMeasure I M g) := by
    apply (scalarGlobalGradient_energy g a).2.1.ae_eq
    filter_upwards [scalar_core_grad g u hu hc] with x hx
    rw [hx]
  exact ⟨hΔ, (hasScalarWeakLaplacian_of_smooth_rep g a u hu
    (scalar_core_rep g u hu hc) hgrad hΔ).1⟩

/-- A later variational solution satisfies exactly the differential equation
`Δ a = rate * J a - F`. This identifies an equation without constructing a resolvent. -/
theorem variational_eq_iff_hasScalarWeakLaplacian (g : SmoothRiemannianMetric I M)
    (rate : ℝ) (F : Lp ℝ 2 (riemannianVolumeMeasure I M g)) (a : TensorH1Compl g 0 0) :
    (∀ b : TensorH1Compl g 0 0,
      scalarMinimalEnergy g a b + rate * ⟪scalarH1ToL2 g a, scalarH1ToL2 g b⟫_ℝ =
        ⟪F, scalarH1ToL2 g b⟫_ℝ) ↔
    HasScalarWeakLaplacian g a (rate • scalarH1ToL2 g a - F) := by
  rw [hasScalarWeakLaplacian_iff_energy]
  simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  constructor <;> intro h b <;> have hb := h b <;> linarith

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
