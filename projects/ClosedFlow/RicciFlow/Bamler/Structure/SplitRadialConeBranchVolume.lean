/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SplitRadialConeStructureProof
import RicciFlow.Analysis.Integration.Measure.EuclideanStrip
import DifferentialGeometry.Topology.Manifold.InverseFunction
import DifferentialGeometry.Topology.Manifold.InjectiveLocalDiffeomorph
import DifferentialGeometry.Analysis.Integration.Measure.PullbackCross
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # The volume of an isometric cone branch

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Thm_limit_from_almost_cone`
(lines 5838–5850). This file proves `coneBranchVolume : ConeBranchVolumeStatement`.

Proof. Precompose `F` with the linear isometry `e : ℝ^{k+1} → ℝ × ℝ^k`, `x ↦ (x₀, (x₁, …))`,
which also preserves Lebesgue measure. The map `G = F ∘ e` is smooth, injective and isometric
for the Euclidean metric on `V = e⁻¹{s > 0}`, so its differential is invertible; by the inverse
function theorem it is a local diffeomorphism, hence (being injective) a partial
diffeomorphism of `V` onto the open set `F({s > 0})`. A partial isometry carries Riemannian
volume to Riemannian volume (`riemannianVolumeMeasure_partialIsometry`), and the Riemannian
volume of the Euclidean metric is Lebesgue measure.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure.SplitRadialCone

/-- Euclidean space `ℝ^n`. -/
local notation:max "𝔼" n:max => EuclideanSpace ℝ (Fin n)

section Generic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- **Volume of an isometric open branch.** A smooth injective map `G` of an open subset `V` of
a Euclidean space into a Riemannian manifold of the same model, isometric for the Euclidean
metric, has open image, and integrals over the image pull back to Lebesgue integrals over
`V`. -/
theorem isOpen_image_and_setLIntegral_image_of_isometry (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {G : E → N} {V : Set E} (hV : IsOpen V) (hG : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ G V)
    (hinj : InjOn G V)
    (hiso : ∀ y ∈ V, ∀ v w : E, g.inner (G y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G y v)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G y w) = inner ℝ v w) :
    IsOpen (G '' V) ∧ ∀ φ : N → ℝ≥0∞, Continuous φ →
      ∫⁻ x in G '' V, φ x ∂riemannianVolumeMeasure 𝓘(ℝ, E) N g =
        ∫⁻ y in V, φ (G y) ∂(volume : Measure E) := by
  have hinjD : ∀ y ∈ V, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G y) := by
    intro y hy
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h := hiso y hy v v
    rw [hv, map_zero] at h
    exact (inner_self_eq_zero (𝕜 := ℝ) (E := E)).mp h.symm
  have hinv : ∀ y ∈ V, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G y).IsInvertible := by
    intro y hy
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) y) := inferInstanceAs (FiniteDimensional ℝ E)
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) (G y)) :=
      inferInstanceAs (FiniteDimensional ℝ E)
    let L : TangentSpace 𝓘(ℝ, E) y →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (G y) :=
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) G y).toLinearMap
    have hL : Function.Injective L := hinjD y hy
    have hS : Function.Surjective L :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hL
    exact ⟨(LinearEquiv.ofBijective L ⟨hL, hS⟩).toContinuousLinearEquiv, by ext; rfl⟩
  have hloc : IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) 1 G V := by
    intro y
    obtain ⟨Φ, hx, heq⟩ :=
      DifferentialGeometry.Topology.isLocalDiffeomorphAt_of_contMDiffOn_of_isInvertible_mfderiv
        hV y.2 hG (hinv y y.2)
    have hn : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
    exact ⟨{ toPartialEquiv := Φ.toPartialEquiv
             open_source := Φ.open_source
             open_target := Φ.open_target
             contMDiffOn_toFun := Φ.contMDiffOn_toFun.of_le hn
             contMDiffOn_invFun := Φ.contMDiffOn_invFun.of_le hn }, hx, heq⟩
  obtain ⟨d, hds, hdt, hdG⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_partialDiffeomorph_of_injOn hV hloc hinj
  refine ⟨hdt ▸ d.open_target, fun φ hφ => ?_⟩
  have hmetric : ∀ x ∈ d.source, ∀ v w,
      (euclideanMetric (E := E)).inner x v w =
        g.inner (d x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d x v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) d x w) := by
    intro x hx v w
    rw [hdG, euclideanMetric_inner]
    exact (hiso x (hds ▸ hx) v w).symm
  have hv := riemannianVolumeMeasure_partialIsometry (euclideanMetric (E := E)) g d hmetric
  rw [riemannianVolumeMeasure_euclideanMetric, hds, hdt] at hv
  have hT : MeasurableSet (G '' V) := hdt ▸ d.open_target.measurableSet
  have hsymm : AEMeasurable d.symm
      ((riemannianVolumeMeasure 𝓘(ℝ, E) N g).restrict (G '' V)) := by
    rw [← hdt]
    exact d.contMDiffOn_invFun.continuousOn.aemeasurable d.open_target.measurableSet
  have hφG : AEMeasurable (fun y => φ (G y))
      (Measure.map d.symm ((riemannianVolumeMeasure 𝓘(ℝ, E) N g).restrict (G '' V))) := by
    rw [← hv]
    exact (hφ.comp_continuousOn hG.continuousOn).aemeasurable hV.measurableSet
  rw [hv, lintegral_map' hφG hsymm]
  refine setLIntegral_congr_fun hT fun x hx => ?_
  have hxt : x ∈ d.target := hdt ▸ hx
  rw [← hdG]
  exact (congrArg φ (d.toPartialEquiv.right_inv hxt)).symm

end Generic

/-! ## The coordinate split `ℝ^{k+1} ≅ ℝ × ℝ^k` -/

/-- The coordinate split `x ↦ (x₀, (x₁, …, x_k))` as a continuous linear equivalence. -/
def coneSplitEquiv (k : ℕ) : 𝔼(k + 1) ≃L[ℝ] ConeHalfModel k :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := RicciFlow.Analysis.Integration.Measure.euclideanHeadTailL2
      invFun := fun p => WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2) : Fin (k + 1) → ℝ)
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      left_inv := fun x => by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      right_inv := fun p => rfl }

theorem coneSplitEquiv_apply (k : ℕ) (x : 𝔼(k + 1)) :
    coneSplitEquiv k x = RicciFlow.Analysis.Integration.Measure.euclideanHeadTailL2 x := rfl

theorem measurePreserving_coneSplitEquiv (k : ℕ) :
    MeasurePreserving (coneSplitEquiv k) (volume : Measure (𝔼(k + 1)))
      (volume : Measure (ConeHalfModel k)) :=
  RicciFlow.Analysis.Integration.Measure.measurePreserving_euclideanHeadTailL2

theorem coneEuclideanMetricCoord_coneSplitEquiv (k : ℕ) (z : ConeHalfModel k)
    (v w : 𝔼(k + 1)) :
    coneEuclideanMetricCoord k (z, coneSplitEquiv k v, coneSplitEquiv k w) = inner ℝ v w := by
  simp only [coneEuclideanMetricCoord, coneSplitEquiv_apply,
    RicciFlow.Analysis.Integration.Measure.euclideanHeadTailL2, PiLp.inner_apply,
    Fin.sum_univ_succ, RCLike.inner_apply, conj_trivial]
  ring

/-- Lebesgue integrals over Euclidean space do not depend on which Borel `σ`-algebra
instance carries the canonical volume. -/
theorem setLIntegral_volume_innerProduct_congr {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (m m' : MeasurableSpace V)
    (hb : @BorelSpace V _ m) (hb' : @BorelSpace V _ m') (s : Set V) (φ : V → ℝ≥0∞) :
    @lintegral V m (@Measure.restrict V m
        (@volume V (@measureSpaceOfInnerProductSpace V _ _ _ m hb)) s) φ =
      @lintegral V m' (@Measure.restrict V m'
        (@volume V (@measureSpaceOfInnerProductSpace V _ _ _ m' hb')) s) φ := by
  have h : m = m' := hb.measurable_eq.trans hb'.measurable_eq.symm
  subst h
  rfl

/-- **`ConeBranchVolumeStatement`.** -/
theorem coneBranchVolume : ConeBranchVolumeStatement.{u} := by
  intro n k hkn N _ _ _ _ _ g F hF hinj hiso
  subst hkn
  set U : Set (ConeHalfModel k) := {z | 0 < z.1} with hU_def
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst
  set e := coneSplitEquiv k with he_def
  set V : Set (𝔼(k + 1)) := e ⁻¹' U with hV_def
  have hV : IsOpen V := hU.preimage e.continuous
  have hes : ContMDiff (𝓡 (k + 1)) 𝓘(ℝ, ConeHalfModel k) ∞ e := e.contDiff.contMDiff
  have hGs : ContMDiffOn (𝓡 (k + 1)) (𝓡 (k + 1)) ∞ (F ∘ e) V :=
    hF.comp hes.contMDiffOn (fun y hy => hy)
  have hderiv : ∀ y ∈ V, ∀ v : TangentSpace (𝓡 (k + 1)) y,
      mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (F ∘ e) y v =
        mfderiv 𝓘(ℝ, ConeHalfModel k) (𝓡 (k + 1)) F (e y) (e v) := by
    intro y hy v
    have hFd : MDifferentiableAt 𝓘(ℝ, ConeHalfModel k) (𝓡 (k + 1)) F (e y) :=
      ((hF (e y) hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have he' : mfderiv (𝓡 (k + 1)) 𝓘(ℝ, ConeHalfModel k) e y v = e v := by
      rw [mfderiv_eq_fderiv, e.fderiv]
      rfl
    rw [mfderiv_comp y hFd ((hes y).mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, he']
  have hiso' : ∀ y ∈ V, ∀ v w : TangentSpace (𝓡 (k + 1)) y,
      g.inner ((F ∘ e) y) (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (F ∘ e) y v)
        (mfderiv (𝓡 (k + 1)) (𝓡 (k + 1)) (F ∘ e) y w) =
        @inner ℝ 𝔼(k + 1) _ v w := by
    intro y hy v w
    rw [hderiv y hy v, hderiv y hy w]
    exact (hiso (e y) hy (e v) (e w)).trans (coneEuclideanMetricCoord_coneSplitEquiv k (e y) v w)
  have hinj' : InjOn (F ∘ e) V := fun a ha b hb hab => e.injective (hinj ha hb hab)
  have himage : (F ∘ e) '' V = F '' U := by
    rw [image_comp, hV_def, image_preimage_eq U e.surjective]
  obtain ⟨hopen, hint⟩ :=
    isOpen_image_and_setLIntegral_image_of_isometry g hV hGs hinj' hiso'
  refine ⟨himage ▸ hopen, fun h hh => ?_⟩
  rw [← himage, hint h hh, setLIntegral_volume_innerProduct_congr _ inferInstance _
    inferInstance]
  exact (measurePreserving_coneSplitEquiv k).setLIntegral_comp_preimage_emb
    e.toHomeomorph.measurableEmbedding (fun z => h (F z)) U

end RicciFlow.Bamler.Structure.SplitRadialCone
