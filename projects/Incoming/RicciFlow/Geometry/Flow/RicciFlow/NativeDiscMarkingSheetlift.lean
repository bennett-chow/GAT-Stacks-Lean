/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSheetmass

/-! # From graph partitions to sheets on the original piece -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open DifferentialGeometry.Geometry

/-- The inclusion splits holomorphically near every included point.
At missing points only the original graph partition in the ambient chart is used. -/
def nativeDiscPartitionPiece {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    {X : Type*} [TopologicalSpace X]
    (S : Set X) (ι : X → Y) {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F) (n : ℕ) : Prop :=
  let N := EuclideanSpace ℂ (Fin (n + 1))
  ∃ C : ChartedSpace N S, letI : ChartedSpace N S := C
  ∃ H : IsManifold 𝓘(ℂ, N) ∞ S, letI : IsManifold 𝓘(ℂ, N) ∞ S := H
  ∃ K : SigmaCompactSpace S, letI : SigmaCompactSpace S := K
  let j : S → Y := ι ∘ Subtype.val
  ContMDiff 𝓘(ℂ, N) 𝓘(ℂ, F) ∞ j ∧
  ∃ (d : ℕ) (P : EuclideanSpace ℂ (Fin k) → ℂ), ContDiff ℂ ∞ P ∧
    (∀ (r : ℂ) z, P (r • z) = r ^ d * P z) ∧
    (∀ x ∈ closure S, x ∈ S ↔ P (V (ι x)) ≠ 0) ∧
    (∀ a : S, ∃ r : Y → S, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, N) ∞ r (j a) ∧
      ∀ᶠ b in 𝓝 a, r (j b) = b) ∧
    ∀ x ∈ closure S, x ∉ S →
      let y := ι x
      nativeDiscMarkingPartition (U y ∩ (c y).symm ⁻¹' (ι '' S)) (U y) (c y y)

/-- Apply the partition with its own parameter dimension and obtain the lifts. -/
def nativeDiscMarkingSheetliftContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    {X : Type*} [TopologicalSpace X] {k : ℕ} (V : Y → EuclideanSpace ℂ (Fin k))
    (c : Y → OpenPartialHomeomorph Y F) (U : Y → Set F),
    (∀ y, c y ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y) →
    (∀ y, y ∈ (c y).source ∧ IsOpen (U y) ∧ U y ⊆ (c y).target ∧ c y y ∈ U y) →
    (∀ y, ∃ Z : F → EuclideanSpace ℂ (Fin k), ∀ z ∈ U y,
      ContDiffAt ℂ 2 Z z ∧ 1 ≤ ‖Z z‖ ∧ ∃ r : ℂ, V ((c y).symm z) = r • Z z) →
    ∀ (S : Set X) (ι : X → Y) (n : ℕ), Topology.IsEmbedding ι →
      nativeDiscPartitionPiece (F := F) S ι V c U n → nativeDiscSheetPiece (F := F) S ι V n

open Metric

section Cauchy

variable {D A : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup A] [NormedSpace ℂ A] [CompleteSpace A]
open Real

omit [CompleteSpace A] in
private lemma lift_integral (f : D → ℝ → A) (g : D → ℝ → D →L[ℂ] A)
    (U : Set D) (hu : IsOpen U)
    (hf : ∀ x ∈ U, Continuous (f x))
    (hg : ∀ x ∈ U, ∀ t, ContinuousAt (Function.uncurry g) (x, t))
    (hd : ∀ x ∈ U, ∀ t, HasFDerivAt (fun z => f z t) (g x t) x) :
    ContDiffOn ℂ 1 (fun x => ∫ t in (0 : ℝ)..2 * π, f x t) U := by
  let J := Ioc 0 (2 * π)
  let μ := (volume : Measure ℝ).restrict J
  let F := fun x => ∫ t, f x t ∂μ
  let G := fun x => ∫ t, g x t ∂μ
  have he : (fun x => ∫ t in (0 : ℝ)..2 * π, f x t) = F :=
    funext fun x => intervalIntegral.integral_of_le (by positivity)
  rw [he]
  have hgc (x) (hx : x ∈ U) : Continuous (g x) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hg x hx t).comp (f := fun s => (x, s)) (by fun_prop)
  have hpair (x) (hx : x ∈ U) : HasFDerivAt F (G x) x ∧ ContinuousAt G x := by
    obtain ⟨K, hK, hk', hs⟩ := exists_compact_subset hu hx
    have hk := mem_interior_iff_mem_nhds.mp hk'
    have hcmp : IsCompact (K ×ˢ Icc 0 (2 * π)) := hK.prod isCompact_Icc
    obtain ⟨M, hm⟩ := hcmp.exists_bound_of_continuousOn (f := Function.uncurry g)
      (fun z hz => (hg z.1 (hs hz.1) z.2).continuousWithinAt)
    have hbound : ∀ᵐ t ∂μ, ∀ y ∈ K, ‖g y t‖ ≤ M := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet J)] with t ht y hy
      exact hm (y, t) ⟨hy, Ioc_subset_Icc_self ht⟩
    have hint : Integrable (fun _ => M) μ := integrableOn_const measure_Ioc_lt_top.ne
    constructor
    · exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := f) (F' := g) hk
        ((hu.eventually_mem hx).mono fun y hy => (hf y hy).aestronglyMeasurable)
        ((hf x hx).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        (hgc x hx).aestronglyMeasurable hbound hint
        (Eventually.of_forall fun t y hy => hd y (hs hy) t)
    · apply continuousAt_of_dominated (bound := fun _ => M)
      · exact (hu.eventually_mem hx).mono fun y hy => (hgc y hy).aestronglyMeasurable
      · exact (show ∀ᶠ y in 𝓝 x, y ∈ K from hk).mono fun y hy => hbound.mono fun _ h => h y hy
      · exact hint
      · exact Eventually.of_forall fun t => (hg x hx t).comp (f := fun z => (z, t)) (by fun_prop)
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hu).mpr
  refine ⟨fun x hx => (hpair x hx).1.differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact contDiffOn_zero.mpr ((show ContinuousOn G U from fun x hx =>
    (hpair x hx).2.continuousWithinAt).congr (fun x hx => (hpair x hx).1.fderiv))

private lemma lift_direction (f : D → A) (U : Set D) (hu : IsOpen U)
    (hf : ContDiffOn ℂ 1 f U) (v : D) :
    ContDiffOn ℂ 1 (fun x => fderiv ℂ f x v) U := by
  intro x hx
  have ht : Continuous (fun p : D × ℂ => p.1 + p.2 • v) := by fun_prop
  have hub : {p : D × ℂ | p.1 + p.2 • v ∈ U} ∈ 𝓝 (x, (0 : ℂ)) :=
    ht.continuousAt.preimage_mem_nhds (hu.mem_nhds (by simpa))
  obtain ⟨V₀, hv₀, T, ht', hs⟩ := mem_nhds_prod_iff.mp hub
  obtain ⟨V, hv, ho, hx'⟩ := _root_.mem_nhds_iff.mp hv₀
  obtain ⟨r, hr, hT⟩ := nhds_basis_closedBall.mem_iff.mp ht'
  have hmem (y) (hy : y ∈ V) (z) (hz : z ∈ closedBall (0 : ℂ) r) :
      y + z • v ∈ U := hs (mk_mem_prod (hv hy) (hT hz))
  let a := circleMap 0 r
  let d := fun t => a t * Complex.I * (1 / (a t - 0) ^ 2)
  have ha : Continuous a := continuous_circleMap _ _
  have hne (t) : (a t - 0) ^ 2 ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (circleMap_ne_center hr.ne'))
  have hd : Continuous d :=
    (ha.mul continuous_const).mul
      (continuous_const.div ((ha.sub continuous_const).pow 2) hne)
  let w := fun t => a t • v
  have hw : Continuous w := ha.smul continuous_const
  have hinc (y) (hy : y ∈ V) (t) : y + w t ∈ U := by
    apply hmem y hy
    rw [mem_closedBall_zero_iff, show a t = circleMap 0 r t from rfl,
      norm_circleMap_zero, abs_of_pos hr]
  have hdiff (y) (hy : y ∈ U) : DifferentiableAt ℂ f y :=
    (hf.differentiableOn one_ne_zero).differentiableAt (hu.mem_nhds hy)
  let F := fun y t => d t • f (y + w t)
  let G := fun y t => d t • fderiv ℂ f (y + w t)
  have hj : ContDiffOn ℂ 1 (fun y => ∫ t in (0 : ℝ)..2 * π, F y t) V := by
    apply lift_integral F G _ ho
    · intro y hy
      exact hd.smul (hf.continuousOn.comp_continuous (continuous_const.add hw) (hinc y hy))
    · intro y hy t
      have hder := (hf.continuousOn_fderiv_of_isOpen hu le_rfl).continuousAt
        (hu.mem_nhds (hinc y hy t))
      exact (hd.comp continuous_snd).continuousAt.smul
        (hder.comp (f := fun p : D × ℝ => p.1 + w p.2)
          (continuous_fst.add (hw.comp continuous_snd)).continuousAt)
    · intro y hy t
      exact (((hdiff _ (hinc y hy t)).hasFDerivAt.comp y
        ((hasFDerivAt_id (𝕜 := ℂ) y).add_const (w t))).const_smul (d t))
  let c := (2 * π * Complex.I : ℂ)
  have hc : c ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
      Complex.I_ne_zero
  have he : (fun y => fderiv ℂ f y v) =ᶠ[𝓝 x]
      fun y => c⁻¹ • ∫ t in (0 : ℝ)..2 * π, F y t := by
    filter_upwards [ho.mem_nhds hx'] with y hy
    let L := fun z : ℂ => y + z • v
    have hL (z) : HasDerivAt L v z := by
      simpa only [one_smul] using ((hasDerivAt_id' z).smul_const v).const_add y
    have hl : DifferentiableOn ℂ (f ∘ L) (closedBall 0 r) :=
      fun z hz => ((hdiff _ (hmem y hy z hz)).comp z (hL z).differentiableAt).differentiableWithinAt
    have hz := hl.deriv_eq_smul_circleIntegral hr
    have hd₀ : HasDerivAt (f ∘ L) (fderiv ℂ f y v) 0 := by
      have h₀ : L 0 = y := by simp [L]
      have hy' : y ∈ U := h₀ ▸ (show L 0 ∈ U from hmem y hy _ (mem_closedBall_self hr.le))
      exact (hdiff y hy').hasFDerivAt.comp_hasDerivAt_of_eq 0 (hL 0) h₀.symm
    rw [hd₀.deriv] at hz
    simp only [circleIntegral, deriv_circleMap, Function.comp_apply, smul_smul] at hz
    exact (inv_smul_eq_iff₀ hc).mpr hz |>.symm
  exact ((contDiffAt_const.smul (hj.contDiffAt (ho.mem_nhds hx'))).congr_of_eventuallyEq
    he).contDiffWithinAt

private lemma lift_smooth (f : D → A) (U : Set D) (hu : IsOpen U)
    (hf : ∀ x ∈ U, ContDiffAt ℂ 2 f x) : ∀ x ∈ U, ContDiffAt ℂ ∞ f x := by
  have hall (n : ℕ) (g : D → A) (hg : ContDiffOn ℂ 1 g U) : ContDiffOn ℂ n g U := by
    induction n generalizing g with
    | zero => exact hg.of_le (by simp)
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hu, contDiffOn_clm_apply]
      exact ⟨hg.differentiableOn one_ne_zero, by simp, fun v => ih _ (lift_direction g U hu hg v)⟩
  have hs : ContDiffOn ℂ ∞ f U :=
    contDiffOn_infty.mpr fun n => hall n f fun x hx =>
      ((hf _ hx).of_le (by decide : (1 : ℕ∞ω) ≤ 2)).contDiffWithinAt
  exact fun x hx => hs.contDiffAt (hu.mem_nhds hx)

end Cauchy

private lemma lift_injective {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S Y : Type*} [TopologicalSpace S] [ChartedSpace D S]
    [TopologicalSpace Y] [ChartedSpace F Y] (J : S → Y) (r : Y → S) (a : S)
    (hj : MDifferentiableAt 𝓘(ℝ, D) 𝓘(ℝ, F) J a)
    (hr : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, D) r (J a))
    (he : ∀ᶠ b in 𝓝 a, r (J b) = b) :
    Function.Injective (mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) J a) := by
  have h : r ∘ J =ᶠ[𝓝 a] id := he
  have hd := h.mfderiv_eq (I := 𝓘(ℝ, D)) (I' := 𝓘(ℝ, D))
  rw [mfderiv_comp a hr hj, mfderiv_id] at hd
  intro v w hvw
  apply (tangentSpaceCast 𝓘(ℝ, D) a (r (J a))).injective
  exact (DFunLike.congr_fun hd v).symm.trans
    ((congrArg (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, D) r (J a)) hvw).trans (DFunLike.congr_fun hd w))

private lemma lift_rank {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {S Y : Type*} [TopologicalSpace S] [ChartedSpace D S]
    [TopologicalSpace Y] [ChartedSpace F Y] (J : S → Y) (r : Y → S) (a : S)
    (hj : ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, F) ∞ J a)
    (hr : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, D) ∞ r (J a))
    (he : ∀ᶠ b in 𝓝 a, r (J b) = b) :
    Module.finrank ℂ D ≤ Module.finrank ℂ F := by
  have hinj := lift_injective J r a
    (mdifferentiableAt_real_of_complex (hj.mdifferentiableAt (by simp)))
    (mdifferentiableAt_real_of_complex (hr.mdifferentiableAt (by simp))) he
  let L : D →L[ℝ] F := mfderiv 𝓘(ℝ, D) 𝓘(ℝ, F) J a
  have h : Module.finrank ℝ D ≤ Module.finrank ℝ F :=
    LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) hinj
  rw [finrank_real_of_complex, finrank_real_of_complex] at h
  omega

section Graphs

variable {D N F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup N] [NormedSpace ℂ N] [FiniteDimensional ℂ N]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {S Y : Type*} [TopologicalSpace S] [ChartedSpace N S]
  [TopologicalSpace Y] [ChartedSpace F Y]

private lemma lift_graph [Nonempty S] (J : S → Y) (hj : Topology.IsEmbedding J)
    (hs : ContMDiff 𝓘(ℂ, N) 𝓘(ℂ, F) ∞ J)
    (hr : ∀ a : S, ∃ r : Y → S, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, N) ∞ r (J a) ∧
      ∀ᶠ b in 𝓝 a, r (J b) = b)
    (c : OpenPartialHomeomorph Y F) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y)
    (U O : Set F) (hu : IsOpen U) (ht : U ⊆ c.target)
    (W : Set D) (G : D → F) (P : F → D)
    (ho : IsOpen O) (hw : IsOpen W)
    (he : G '' W = (U ∩ c.symm ⁻¹' range J) ∩ O)
    (hp : ∀ z ∈ O, ContDiffAt ℂ 2 P z)
    (hg : ∀ b ∈ W, ContDiffAt ℂ 2 G b ∧ ‖fderiv ℂ G b‖ ≤ 3 ∧ P (G b) = b) :
    ∃ γ : D → S, (∀ b ∈ W, ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, N) ∞ γ b ∧
      J (γ b) = c.symm (G b)) ∧
      (W.Nonempty → Module.finrank ℂ D = Module.finrank ℂ N) := by
  let : CompleteSpace F := FiniteDimensional.complete ℂ F
  let : CompleteSpace D := FiniteDimensional.complete ℂ D
  let γ := Function.invFun J ∘ c.symm ∘ G
  let proj := P ∘ c ∘ J
  have hmem (b) (hb : b ∈ W) : G b ∈ (U ∩ c.symm ⁻¹' range J) ∩ O :=
    he ▸ mem_image_of_mem G hb
  have hγ (b) (hb : b ∈ W) : J (γ b) = c.symm (G b) :=
    Function.invFun_eq (hmem b hb).1.2
  have hreg (b) (hb : b ∈ W) : ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, N) ∞ γ b := by
    have hG := lift_smooth G W hw (fun z hz => (hg z hz).1) b hb
    have hcG : ContMDiffAt 𝓘(ℂ, D) 𝓘(ℂ, F) ∞ (J ∘ γ) b := by
      apply ((contMDiffAt_symm_of_mem_maximalAtlas hc (ht (hmem b hb).1.1)).comp b
        hG.contMDiffAt).congr_of_eventuallyEq
      exact (hw.eventually_mem hb).mono hγ
    obtain ⟨r, hr', hr''⟩ := hr (γ b)
    have hct : ContinuousAt γ b := hj.isInducing.continuousAt_iff.mpr hcG.continuousAt
    apply (hr'.comp b hcG).congr_of_eventuallyEq
    exact (hct.eventually hr'').mono fun _ h => h.symm
  refine ⟨γ, fun b hb => ⟨hreg b hb, hγ b hb⟩, ?_⟩
  rintro ⟨b, hb⟩
  have hval (d) (hd : d ∈ W) : c (J (γ d)) = G d := by
    rw [hγ d hd, c.right_inv (ht (hmem d hd).1.1)]
  have hx : J (γ b) ∈ c.source := by rw [hγ b hb]; exact c.map_target (ht (hmem b hb).1.1)
  have hproj : proj (γ b) = b := by simp only [proj, Function.comp_apply, hval b hb, (hg b hb).2.2]
  have hz := (contMDiffAt_of_mem_maximalAtlas hc hx).comp (γ b) (hs (γ b))
  have hO : c (J (γ b)) ∈ O := by rw [hval b hb]; exact (hmem b hb).2
  have hU : c (J (γ b)) ∈ U := by rw [hval b hb]; exact (hmem b hb).1.1
  have hdproj : ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, D) ∞ proj (γ b) :=
    (lift_smooth P O ho hp ((c ∘ J) (γ b)) hO).contMDiffAt.comp (γ b) hz
  refine le_antisymm (lift_rank γ proj b (hreg b hb) hdproj ?_)
    (lift_rank proj γ (γ b) hdproj (by rw [hproj]; exact hreg b hb) ?_)
  · filter_upwards [hw.mem_nhds hb] with d hd
    simp only [proj, Function.comp_apply, hval d hd, (hg d hd).2.2]
  · filter_upwards [hj.continuous.continuousAt (c.open_source.mem_nhds hx),
      hz.continuousAt (hu.mem_nhds hU), hz.continuousAt (ho.mem_nhds hO)] with y hy h₁ h₂
    have h₃ : c (J y) ∈ G '' W := by
      rw [he]
      exact ⟨⟨h₁, y, (c.left_inv hy).symm⟩, h₂⟩
    obtain ⟨d, hd, hgd⟩ := h₃
    have hpd : proj y = d := by
      change P (c (J y)) = d
      rw [← hgd, (hg d hd).2.2]
    apply hj.injective
    rw [hpd, hγ d hd, hgd, c.left_inv hy]

end Graphs

private lemma lift_partition {k n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Y S : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℂ (Fin (n + 1))) S]
    (J : S → Y) (hj : Topology.IsEmbedding J)
    (V : Y → EuclideanSpace ℂ (Fin k)) (y : Y) (hy : y ∈ closure (range J))
    (c : OpenPartialHomeomorph Y F) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, F) ∞ Y)
    (U : Set F) (hyc : y ∈ c.source) (hu : IsOpen U) (ht : U ⊆ c.target)
    (Z : F → EuclideanSpace ℂ (Fin k))
    (hz : ∀ z ∈ U, ContDiffAt ℂ 2 Z z ∧ 1 ≤ ‖Z z‖ ∧ ∃ r : ℂ, V (c.symm z) = r • Z z)
    (hp : nativeDiscMarkingPartition (U ∩ c.symm ⁻¹' range J) U (c y)) :
    let N := EuclideanSpace ℂ (Fin (n + 1))
    ContMDiff 𝓘(ℂ, N) 𝓘(ℂ, F) ∞ J →
    (∀ a : S, ∃ r : Y → S, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, N) ∞ r (J a) ∧
      ∀ᶠ b in 𝓝 a, r (J b) = b) →
    ∃ (L : Set Y) (t : Set F) (C : Set N) (m : ℕ) (R : ℝ),
      L ∈ 𝓝 y ∧ t.Countable ∧ IsCompact C ∧ 0 < R ∧
      ∃ (B W : t → Set N) (γ : t → N → S),
        J ⁻¹' L ⊆ ⋃ i, γ i '' B i ∧
        (∀ b, {i | b ∈ B i}.Finite ∧ {i | b ∈ B i}.ncard ≤ m) ∧
        ∀ i, MeasurableSet (B i) ∧ B i ⊆ C ∧ IsOpen (W i) ∧ B i ⊆ W i ∧
          (∀ b ∈ W i, ContMDiffAt 𝓘(ℂ, N) 𝓘(ℂ, N) ∞ (γ i) b) ∧
          ∀ b ∈ B i, ∃ Q : N → EuclideanSpace ℂ (Fin k),
            ContDiffAt ℂ 2 Q b ∧ 1 ≤ ‖Q b‖ ∧ ‖fderiv ℂ Q b‖ ≤ R ∧
            ∀ᶠ z in 𝓝 b, ∃ r : ℂ, V (J (γ i z)) = r • Q z := by
  intro N hs hr
  obtain ⟨j, m, K, t, _, hK, hk, hky, ht', O, T, W, B, G, P, C, hC, he, _, hg, hcnt⟩ := hp
  let L := c.source ∩ c ⁻¹' K
  have hl : L ∈ 𝓝 y := inter_mem (c.open_source.mem_nhds hyc) (c.continuousAt hyc hky)
  have hcov (z : S) (h : J z ∈ L) :
      ∃ i, ∃ b ∈ W i, G i b = c (J z) ∧ b ∈ B i := by
    have h₀ : c (J z) ∈ (U ∩ c.symm ⁻¹' range J) := ⟨hk h.2, z, (c.left_inv h.1).symm⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (he.symm ▸
      (show c (J z) ∈ K ∩ (U ∩ c.symm ⁻¹' range J) from ⟨h.2, h₀⟩))
    obtain ⟨_, _, hgi, _, _, _, _, _, hsub, _, heq, _⟩ := hg i
    obtain ⟨b, hb, hb'⟩ := (show c (J z) ∈ G i '' W i by rw [hgi]; exact ⟨h₀, hsub hi⟩)
    refine ⟨i, b, hb, hb', ?_⟩
    rw [heq]
    exact ⟨hb, show G i b ∈ T i by rwa [hb']⟩
  obtain ⟨_, hL, a, rfl⟩ := mem_closure_iff_nhds.mp hy L hl
  let : Nonempty S := ⟨a⟩
  have hgraphs (i : t) := by
    obtain ⟨ho, hw, heq, _, _, hP, hG, _⟩ := hg i
    exact lift_graph J hj hs hr c hc U (O i) hu ht (W i) (G i) (P i) ho hw heq hP hG
  choose γ hγ hdim using hgraphs
  have hjn : j = n + 1 := by
    obtain ⟨i, b, hb, _⟩ := hcov a hL
    simpa only [N, finrank_euclideanSpace, Fintype.card_fin] using hdim i ⟨b, hb⟩
  subst j
  have hcont : ContinuousOn (fderiv ℂ Z) K :=
    fun z h => ((hz z (hk h)).1.continuousAt_fderiv (by decide)).continuousWithinAt
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨L, t, C, m, (|A| + 1) * 3, hl, ht', hC, by positivity, B, W, γ, ?_, hcnt, ?_⟩
  · intro z hz'
    obtain ⟨i, b, hb, hgb, hbi⟩ := hcov z hz'
    refine mem_iUnion.mpr ⟨i, b, hbi, hj.injective ?_⟩
    rw [(hγ i b hb).2, hgb, c.left_inv hz'.1]
  intro i
  obtain ⟨_, hw, hgi, _, _, _, hG, _, _, hm, heq, hbc⟩ := hg i
  have hsub : B i ⊆ W i := by rw [heq]; exact inter_subset_left
  refine ⟨hm, hbc, hw, hsub, fun b hb => (hγ i b hb).1, ?_⟩
  intro b hb
  have hb' := hsub hb
  have hT : G i b ∈ T i := (show b ∈ W i ∩ G i ⁻¹' T i from heq ▸ hb).2
  have hK' : G i b ∈ K := ((he ▸ (mem_iUnion.mpr ⟨i, hT⟩)) :
    G i b ∈ K ∩ (U ∩ c.symm ⁻¹' range J)).1
  have h₁ := hz _ (hk hK')
  have h₂ := hG b hb'
  refine ⟨Z ∘ G i, h₁.1.comp b h₂.1, h₁.2.1, ?_, ?_⟩
  · rw [fderiv_comp b (h₁.1.differentiableAt (by decide)) (h₂.1.differentiableAt (by decide))]
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    exact mul_le_mul ((hA _ hK').trans ((le_abs_self _).trans (by linarith)))
      h₂.2.1 (norm_nonneg _) (by positivity)
  · filter_upwards [hw.mem_nhds hb'] with z h
    rw [(hγ i z h).2]
    have hz' : G i z ∈ (U ∩ c.symm ⁻¹' range J) ∩ O i := hgi ▸ mem_image_of_mem _ h
    exact (hz _ hz'.1.1).2.2

/-- The same embedded piece carries the lifted sheets and their uniform bounds. -/
theorem native_disc_marking_sheetlift : nativeDiscMarkingSheetliftContract := by
  intro F _ _ _ Y _ _ _ X _ k V c U hc hu hz S ι n hi hp
  obtain ⟨A, H, K, hs, d, P, hP, hd, hb, hr, ht⟩ := hp
  let J : S → Y := ι ∘ Subtype.val
  have hj : Topology.IsEmbedding J := hi.comp Topology.IsEmbedding.subtypeVal
  refine ⟨A, H, K, hs, d, P, hP, hd, hb, ?_, ?_⟩
  · intro a
    obtain ⟨r, h₀, h₁⟩ := hr a
    exact lift_injective J r a
      (mdifferentiableAt_real_of_complex ((hs a).mdifferentiableAt (by simp)))
      (mdifferentiableAt_real_of_complex (h₀.mdifferentiableAt (by simp))) h₁
  intro x hx hx'
  have he : range J = ι '' S := by rw [show J = ι ∘ Subtype.val from rfl, range_comp,
    Subtype.range_val]
  have hy : ι x ∈ closure (range J) := by
    rw [he]
    exact image_closure_subset_closure_image hi.continuous (mem_image_of_mem _ hx)
  obtain ⟨Z, hZ⟩ := hz (ι x)
  obtain ⟨hyc, ho, htt, _⟩ := hu (ι x)
  have ht' := ht x hx hx'
  rw [← he] at ht'
  obtain ⟨L, t, C, m, R, hl, ht'', hC, hR, B, W, γ, hcov, hc', hrest⟩ :=
    lift_partition (n := n) J hj V _ hy _ (hc (ι x)) _ hyc ho htt Z hZ ht' hs hr
  exact ⟨ι ⁻¹' L, t, C, m, R, hi.continuous.continuousAt hl, ht'', hC, hR,
    B, W, γ, hcov, hc', hrest⟩

end DifferentialGeometry.PDE.RicciFlow
end
