/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.ScalarWeakLaplacian
import RicciFlow.Analysis.Sobolev.ScalarH1Locality
import RicciFlow.Analysis.Sobolev.OpenDomainTests
import DifferentialGeometry.Topology.PartitionOfUnity.CompactSupport

/-!
# Locality of the native scalar weak Laplacian

The local equation uses actual compact ambient tests, native scalar H¹/L²
carriers, and the physical Riemannian volume with the plus div-grad sign.
-/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
open scoped InnerProductSpace RealInnerProductSpace
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.L2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The native local weak Laplacian, tested against actual compact smooth functions
whose topological support lies in the specified set. -/
def HasScalarWeakLaplacianOn (g : SmoothRiemannianMetric I M) (D : Set M)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : Prop :=
  ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
    (∫ x, g.inner x (scalarGlobalGradient g a x) (gradFun g φ x)
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, f x * φ x ∂riemannianVolumeMeasure I M g)

/-- Both physical compact-test integrands are integrable globally and on every
restriction, without assuming a local weak equation. -/
theorem scalarWeakLaplacianOn_test_integrable (g : SmoothRiemannianMetric I M)
    (D : Set M) (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (gradFun g φ x))
      (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => f x * φ x) (riemannianVolumeMeasure I M g) ∧
    Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (gradFun g φ x))
      ((riemannianVolumeMeasure I M g).restrict D) ∧
    Integrable (fun x => f x * φ x) ((riemannianVolumeMeasure I M g).restrict D) := by
  have hi := scalarWeakLaplacian_compact_test_integrable g a f φ hφ hφc
  exact ⟨hi.1, hi.2, hi.1.mono_measure Measure.restrict_le_self,
    hi.2.mono_measure Measure.restrict_le_self⟩

/-- The local relation on the whole manifold is the original native weak graph. -/
theorem hasScalarWeakLaplacianOn_univ (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    HasScalarWeakLaplacianOn g univ a f ↔ HasScalarWeakLaplacian g a f := by
  constructor
  · intro h φ hφ hφc
    exact h φ hφ hφc (subset_univ _)
  · intro h φ hφ hφc _
    exact h φ hφ hφc

/-- A local native equation restricts to every smaller set. -/
theorem HasScalarWeakLaplacianOn.mono (g : SmoothRiemannianMetric I M)
    {D V : Set M} (hVD : V ⊆ D) {a : TensorH1Compl g 0 0}
    {f : Lp ℝ 2 (riemannianVolumeMeasure I M g)}
    (h : HasScalarWeakLaplacianOn g D a f) : HasScalarWeakLaplacianOn g V a f := by
  intro φ hφ hφc hφV
  exact h φ hφ hφc (hφV.trans hVD)

/-- Every native pair satisfies the local equation on the empty set. -/
theorem hasScalarWeakLaplacianOn_empty (g : SmoothRiemannianMetric I M)
    (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    HasScalarWeakLaplacianOn g ∅ a f := by
  intro φ _ _ hφD
  have hz : φ = fun _ => 0 := by
    funext x
    exact image_eq_zero_of_notMem_tsupport (fun hx => hφD hx)
  rw [hz]
  simp only [gradFun_const, map_zero, mul_zero, integral_zero, neg_zero]

private lemma compact_test_congr (g : SmoothRiemannianMetric I M)
    (D : Set M) (hD : IsOpen D) (a b : TensorH1Compl g 0 0)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hab : (fun x => scalarH1ToL2 g a x) =ᵐ[(riemannianVolumeMeasure I M g).restrict D]
      (fun x => scalarH1ToL2 g b x))
    (hfh : (fun x => f x) =ᵐ[(riemannianVolumeMeasure I M g).restrict D] (fun x => h x))
    (φ : M → ℝ) (hφD : tsupport φ ⊆ D) :
    (fun x => g.inner x (scalarGlobalGradient g a x) (gradFun g φ x)) =ᵐ[
      riemannianVolumeMeasure I M g]
      (fun x => g.inner x (scalarGlobalGradient g b x) (gradFun g φ x)) ∧
    (fun x => f x * φ x) =ᵐ[riemannianVolumeMeasure I M g] (fun x => h x * φ x) := by
  have hgrad := scalarGlobalGradient_congr_restrict g D a b hab
  have hg := (ae_restrict_iff' hD.measurableSet).mp hgrad
  have hf := (ae_restrict_iff' hD.measurableSet).mp hfh
  constructor
  · filter_upwards [hg] with x hx
    by_cases hmem : x ∈ D
    · rw [hx hmem]
    · have hz : gradFun g φ x = 0 := by
        by_contra hn
        exact hmem (hφD (support_gradFun_subset g φ hn))
      simp only [hz, map_zero]
  · filter_upwards [hf] with x hx
    by_cases hmem : x ∈ D
    · rw [hx hmem]
    · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hmem (hφD hs))
      simp only [hz, mul_zero]

/-- The local relation depends only on the actual scalar and RHS representatives
on the open domain; native locality produces the needed gradient equality. -/
theorem hasScalarWeakLaplacianOn_congr (g : SmoothRiemannianMetric I M)
    (D : Set M) (hD : IsOpen D) (a b : TensorH1Compl g 0 0)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hab : (fun x => scalarH1ToL2 g a x) =ᵐ[(riemannianVolumeMeasure I M g).restrict D]
      (fun x => scalarH1ToL2 g b x))
    (hfh : (fun x => f x) =ᵐ[(riemannianVolumeMeasure I M g).restrict D] (fun x => h x)) :
    HasScalarWeakLaplacianOn g D a f ↔ HasScalarWeakLaplacianOn g D b h := by
  constructor
  · intro he φ hφ hφc hφD
    obtain ⟨hG, hR⟩ := compact_test_congr g D hD a b f h hab hfh φ hφD
    rw [← integral_congr_ae hG, ← integral_congr_ae hR]
    exact he φ hφ hφc hφD
  · intro he φ hφ hφc hφD
    obtain ⟨hG, hR⟩ := compact_test_congr g D hD a b f h hab hfh φ hφD
    rw [integral_congr_ae hG, integral_congr_ae hR]
    exact he φ hφ hφc hφD

omit [I.Boundaryless] in
private lemma finite_test_partition (D : Set M) (U : M → Set M)
    (hU : ∀ x ∈ D, IsOpen (U x)) (hcover : ∀ x ∈ D, x ∈ U x)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ D) :
    ∃ (s : Finset M) (ψ : M → M → ℝ),
      (∀ i ∈ s, i ∈ D ∧ ContMDiff I 𝓘(ℝ) ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ U i) ∧ (∀ x, φ x = ∑ i ∈ s, ψ i x) := by
  classical
  let V : M → Set M := fun x => if x ∈ D then U x else ∅
  have hV : ∀ x, IsOpen (V x) := by
    intro x
    dsimp only [V]
    split_ifs with hx
    · exact hU x hx
    · exact isOpen_empty
  have hcov : tsupport φ ⊆ ⋃ x, V x := by
    intro x hx
    apply mem_iUnion.mpr
    exact ⟨x, by simpa only [V, ite_eq_left (hφD hx)] using hcover x (hφD hx)⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
    (isClosed_tsupport φ) V hV hcov
  let s := ρ.toPartitionOfUnity.fintsupportOn (tsupport φ) hφc
  let ψ : M → M → ℝ := fun i x => ρ i x * φ x
  refine ⟨s, ψ, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, hx, _⟩ := (ρ.toPartitionOfUnity.mem_fintsupportOn _ hφc i).mp hi
    have hiD : i ∈ D := by
      by_contra hn
      have hv := hρ i hx
      simp only [V, ite_eq_right hn, Set.mem_empty_iff_false] at hv
    refine ⟨hiD, (ρ i).contMDiff.mul hφ, hφc.mul_left, ?_⟩
    have hsub : tsupport (ψ i) ⊆ V i := tsupport_mul_subset_left.trans (hρ i)
    simpa only [V, ite_eq_left hiD] using hsub
  · intro x
    symm
    have hh := ρ.toPartitionOfUnity.sum_fintsupportOn_smul hφc
      (subset_closure : Function.support φ ⊆ tsupport φ)
      (subset_closure : Function.support φ ⊆ tsupport φ) x
    change (∑ i ∈ s, ρ i x • φ x) = φ x at hh
    simpa only [smul_eq_mul] using hh

/-- An actual compact smooth test is a finite sum of compact smooth tests in an
open neighborhood cover, with both physical integrabilities and integral splits. -/
theorem scalarWeakLaplacianOn_finite_localization (g : SmoothRiemannianMetric I M)
    (D : Set M) (U : M → Set M)
    (hU : ∀ x ∈ D, IsOpen (U x)) (hcover : ∀ x ∈ D, x ∈ U x)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (hφc : HasCompactSupport φ)
    (hφD : tsupport φ ⊆ D) :
    ∃ (s : Finset M) (ψ : M → M → ℝ),
      (∀ i ∈ s, i ∈ D ∧ ContMDiff I 𝓘(ℝ) ∞ (ψ i) ∧ HasCompactSupport (ψ i) ∧
        tsupport (ψ i) ⊆ U i) ∧
      (∀ x, φ x = ∑ i ∈ s, ψ i x) ∧
      ∀ (a : TensorH1Compl g 0 0) (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)),
        (∀ i ∈ s,
          Integrable (fun x => g.inner x (scalarGlobalGradient g a x) (gradFun g (ψ i) x))
            (riemannianVolumeMeasure I M g) ∧
          Integrable (fun x => f x * ψ i x) (riemannianVolumeMeasure I M g)) ∧
        (∫ x, g.inner x (scalarGlobalGradient g a x) (gradFun g φ x)
          ∂riemannianVolumeMeasure I M g) =
          ∑ i ∈ s, ∫ x, g.inner x (scalarGlobalGradient g a x) (gradFun g (ψ i) x)
            ∂riemannianVolumeMeasure I M g ∧
        (∫ x, f x * φ x ∂riemannianVolumeMeasure I M g) =
          ∑ i ∈ s, ∫ x, f x * ψ i x ∂riemannianVolumeMeasure I M g := by
  obtain ⟨s, ψ, hψ, hsum⟩ := finite_test_partition D U hU hcover φ hφ hφc hφD
  refine ⟨s, ψ, hψ, hsum, ?_⟩
  intro a f
  have hi (i : M) (hi : i ∈ s) :=
    scalarWeakLaplacian_compact_test_integrable g a f (ψ i) (hψ i hi).2.1 (hψ i hi).2.2.1
  refine ⟨hi, ?_, ?_⟩
  · have hfun : φ = ∑ i ∈ s, ψ i := by
      funext x
      simpa only [Finset.sum_apply] using hsum x
    have hg (x : M) : gradFun g φ x = ∑ i ∈ s, gradFun g (ψ i) x := by
      rw [hfun]
      exact gradientFun_sum g s (fun i hi => (hψ i hi).2.1.mdifferentiable (by simp) x)
    simp_rw [hg, map_sum]
    exact integral_finsetSum s (fun i hi' => (hi i hi').1)
  · simp_rw [hsum, Finset.mul_sum]
    exact integral_finsetSum s (fun i hi' => (hi i hi').2)

/-- The native weak-Laplacian equation is local on an open cover, for one fixed
global H¹ element and one fixed actual L² RHS. -/
theorem hasScalarWeakLaplacianOn_iff_locally (g : SmoothRiemannianMetric I M)
    (D : Set M) (hD : IsOpen D) (a : TensorH1Compl g 0 0)
    (f : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
    HasScalarWeakLaplacianOn g D a f ↔
      ∀ x ∈ D, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧ HasScalarWeakLaplacianOn g U a f := by
  classical
  constructor
  · intro h x hx
    exact ⟨D, hD, hx, Subset.rfl, h⟩
  · intro h φ hφ hφc hφD
    choose U hU using (fun x : D => h x x.property)
    let V : M → Set M := fun x => if hx : x ∈ D then U ⟨x, hx⟩ else ∅
    have hVo : ∀ x ∈ D, IsOpen (V x) := by
      intro x hx
      simpa only [V, dite_eq_left hx] using (hU ⟨x, hx⟩).1
    have hVx : ∀ x ∈ D, x ∈ V x := by
      intro x hx
      simpa only [V, dite_eq_left hx] using (hU ⟨x, hx⟩).2.1
    obtain ⟨s, ψ, hψ, _, hsplit⟩ :=
      scalarWeakLaplacianOn_finite_localization g D V hVo hVx φ hφ hφc hφD
    obtain ⟨_, hG, hR⟩ := hsplit a f
    rw [hG, hR, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hlocal : HasScalarWeakLaplacianOn g (V i) a f := by
      simpa only [V, dite_eq_left (hψ i hi).1] using (hU ⟨i, (hψ i hi).1⟩).2.2.2
    exact hlocal (ψ i) (hψ i hi).2.1 (hψ i hi).2.2.1 (hψ i hi).2.2.2

/-- Actual compact smooth tests on an open domain separate native scalar L²
representatives there, by smooth-test density on the inherited open manifold. -/
theorem scalarL2_ae_eq_on_of_compact_tests (g : SmoothRiemannianMetric I M)
    (D : Set M) (hD : IsOpen D) (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (htest : ∀ φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ x, f x * φ x ∂riemannianVolumeMeasure I M g) =
        (∫ x, h x * φ x ∂riemannianVolumeMeasure I M g)) :
    (fun x => f x) =ᵐ[(riemannianVolumeMeasure I M g).restrict D] (fun x => h x) := by
  let U : TopologicalSpace.Opens M := ⟨D, hD⟩
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  let μU := riemannianVolumeMeasure I U (g.restrictOpen U)
  have hmap : Measure.map (Subtype.val : U → M) μU =
      (riemannianVolumeMeasure I M g).restrict D := map_riemannianVolumeMeasure_restrictOpen g U
  have hEmb : MeasurableEmbedding (Subtype.val : U → M) := U.isOpenEmbedding'.measurableEmbedding
  have hp (v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) : MemLp (fun x : U => v x) 2 μU := by
    have hm : MemLp (fun x => v x) 2 (Measure.map (Subtype.val : U → M) μU) := by
      rw [hmap]
      exact (Lp.memLp v).restrict D
    exact hm.comp_of_map hEmb.measurable.aemeasurable
  let F : Lp ℝ 2 μU := (hp f).toLp (fun x : U => f x)
  let H : Lp ℝ 2 μU := (hp h).toLp (fun x : U => h x)
  have heq : F = H := by
    apply ext_inner_right ℝ
    intro w
    have hd := compactlySupportedSmoothFunctions_dense_image_in_Lp
      (p := 2) (g.restrictOpen U) (by norm_num)
    refine DenseRange.induction_on hd (p := fun v => ⟪F, v⟫_ℝ = ⟪H, v⟫_ℝ) w
      (isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)) ?_
    intro ψ
    let z : M → ℝ := (Subtype.val : U → M).extend (fun x => ψ.1 x) 0
    obtain ⟨hz, hzc, hzs, hzu, hzo, _, _⟩ :=
      DifferentialGeometry.Analysis.Sobolev.zeroExtend_compactTest g U
        (fun x => ψ.1 x) ψ.1.contMDiff ψ.2
    have hzD : tsupport z ⊆ D := by
      rw [hzs]
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    have hi (v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
        (∫ x, v x * z x ∂riemannianVolumeMeasure I M g) = ∫ x : U, v x * ψ.1 x ∂μU := by
      calc
        _ = ∫ x, v x * z x ∂(riemannianVolumeMeasure I M g).restrict D := by
          symm
          apply setIntegral_eq_integral_of_forall_compl_eq_zero
          intro x hx
          rw [show z x = 0 from hzo x hx, mul_zero]
        _ = ∫ x : U, v x * z x ∂μU := by
          rw [← hmap]
          exact hEmb.integral_map _
        _ = _ := by
          apply integral_congr_ae
          filter_upwards with x
          rw [show z x = ψ.1 x from hzu x]
    have hinner (v : Lp ℝ 2 (riemannianVolumeMeasure I M g)) :
        ⟪(hp v).toLp (fun x : U => v x),
          (compactlySupportedSmoothFunctions_memLp (p := 2) (g.restrictOpen U) ψ.2).toLp
            (fun x => ψ.1 x)⟫_ℝ = ∫ x : U, v x * ψ.1 x ∂μU := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(hp v).coeFn_toLp,
        (compactlySupportedSmoothFunctions_memLp (p := 2) (g.restrictOpen U) ψ.2).coeFn_toLp]
        with x hx hy
      rw [hx, hy, Real.inner_apply, mul_comm]
    change ⟪(hp f).toLp (fun x : U => f x), _⟫_ℝ =
      ⟪(hp h).toLp (fun x : U => h x), _⟫_ℝ
    rw [hinner f, hinner h, ← hi f, ← hi h]
    exact htest z hz hzc hzD
  rw [← hmap]
  apply hEmb.ae_map_iff.mpr
  filter_upwards [(hp f).coeFn_toLp, (hp h).coeFn_toLp] with x hx hy
  change F x = f x at hx
  change H x = h x at hy
  rw [← hx, ← hy, heq]

/-- A local native weak Laplacian has a unique RHS almost everywhere on its open
 domain; no equality outside the domain is asserted. -/
theorem hasScalarWeakLaplacianOn_unique (g : SmoothRiemannianMetric I M)
    (D : Set M) (hD : IsOpen D) (a : TensorH1Compl g 0 0)
    (f h : Lp ℝ 2 (riemannianVolumeMeasure I M g))
    (hf : HasScalarWeakLaplacianOn g D a f) (hh : HasScalarWeakLaplacianOn g D a h) :
    (fun x => f x) =ᵐ[(riemannianVolumeMeasure I M g).restrict D] (fun x => h x) := by
  apply scalarL2_ae_eq_on_of_compact_tests g D hD f h
  intro φ hφ hφc hφD
  exact neg_injective ((hf φ hφ hφc hφD).symm.trans (hh φ hφ hφc hφD))

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
