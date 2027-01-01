/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.ImmersionDistance
import HarmonicMaps.Geometry.NormalGraphTangent
import DifferentialGeometry.Geometry.Metric.ChartLipschitz.DistanceComparison
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! # Physical tangent comparison and local chords for the same chart graph

Source: Chow--Jiang--Naber, working revision V200, Chapter2,
p:spherical:embedded_c1_image, and Chapter6,
c:reifenberg:intrinsic_old_spherical_image.
The exact maps, original metric and arbitrary queried subsets are retained.
-/

noncomputable section

open Bundle Filter Manifold Set DifferentialGeometry
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem injective_fderiv_normalGraph
    (P : Submodule ℝ E) (c : E) {u : P → Pᗮ} {a : P}
    (hu : DifferentiableAt ℝ u a) :
    Function.Injective (fderiv ℝ (fun x : P => c + (x : E) + (u x : E)) a) := by
  have hleft (v : P) : P.orthogonalProjectionOnto
      (fderiv ℝ (fun x : P => c + (x : E) + (u x : E)) a v) = v := by
    rw [(P.hasFDerivAt_normalGraph c hu).fderiv]
    change P.orthogonalProjectionOnto ((v : E) + (fderiv ℝ u a v : E)) = v
    rw [map_add, P.orthogonalProjectionOnto_mem_subspace_eq_self,
      P.orthogonalProjectionOnto_apply_of_mem_orthogonal (fderiv ℝ u a v).property,
      add_zero]
  exact Function.LeftInverse.injective hleft

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The actual graph parametrization and full chart-conjugated update are
C1 at the queried point, the old physical differential is injective, and
its original metric norm controls the updated differential with the exact
chart/tangent ratio. This is a pointwise statement without RegularSpace. -/
theorem graph_immersion_and_physical_tangent_bound
    (g : SmoothRiemannianMetric I M)
    (Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (Q : M → M)
    (P : Submodule ℝ E) (c : E) (u : P → Pᗮ) (a : P)
    (hu : ContDiffAt ℝ 1 u a) :
    let R : P → E := fun x => c + (x : E) + (u x : E)
    let z := R a
    let Sb : E → E := fun w => Fb.symm (Q (Fb w))
    let Tang := LinearMap.range (fderiv ℝ R a).toLinearMap
    z ∈ Fb.source → ContMDiffAt I I 1 Q (Fb z) → Q (Fb z) ∈ Fb.target →
    (∀ v : E,
      (mfderiv 𝓘(ℝ, E) I Fb (Sb z) (fderiv ℝ Sb z v) : E) =
        mfderiv I I Q (Fb z) (mfderiv 𝓘(ℝ, E) I Fb z v)) →
    ∀ (δ omega : ℝ), 0 ≤ δ → δ < 1 → 0 ≤ omega →
    (∀ v : Tang, |‖fderiv ℝ Sb z v‖ - ‖(v : E)‖| ≤ omega * ‖(v : E)‖) →
    (∀ v : E, (1 - δ) * ‖v‖ ≤
      Real.sqrt (g.inner (Fb z) (mfderiv 𝓘(ℝ, E) I Fb z v)
        (mfderiv 𝓘(ℝ, E) I Fb z v))) →
    (∀ v : E,
      Real.sqrt (g.inner (Fb (Sb z)) (mfderiv 𝓘(ℝ, E) I Fb (Sb z) v)
        (mfderiv 𝓘(ℝ, E) I Fb (Sb z) v)) ≤ (1 + δ) * ‖v‖) →
    let F : P → M := fun x => Fb (R x)
    let G : P → M := fun x => Q (Fb (R x))
    let Λ : ℝ := (1 + δ) * (1 + omega) / (1 - δ)
    ContMDiffAt 𝓘(ℝ, P) I 1 F a ∧
      ContMDiffAt 𝓘(ℝ, P) I 1 G a ∧
      Function.Injective (mfderiv 𝓘(ℝ, P) I F a) ∧
      ∀ v : P,
        Real.sqrt (g.inner (G a) (mfderiv 𝓘(ℝ, P) I G a v)
          (mfderiv 𝓘(ℝ, P) I G a v)) ≤
        Λ * Real.sqrt (g.inner (F a) (mfderiv 𝓘(ℝ, P) I F a v)
          (mfderiv 𝓘(ℝ, P) I F a v)) := by
  dsimp only
  let R : P → E := fun x => c + (x : E) + (u x : E)
  let z := R a
  let Sb : E → E := fun w => Fb.symm (Q (Fb w))
  let Tang := LinearMap.range (fderiv ℝ R a).toLinearMap
  intro hz hQ hout hchain δ omega hδ hδone homega hlength hlower hupper
  let F : P → M := fun x => Fb (R x)
  let G : P → M := fun x => Q (Fb (R x))
  have hR : ContDiffAt ℝ 1 R a :=
    (contDiffAt_const.add P.subtypeL.contDiff.contDiffAt).add
      (Pᗮ.subtypeL.contDiff.contDiffAt.comp a hu)
  have hFb : ContMDiffAt 𝓘(ℝ, E) I 1 Fb z :=
    (Fb.contMDiffOn.contMDiffAt (Fb.open_source.mem_nhds hz)).of_le (by norm_num)
  have hF : ContMDiffAt 𝓘(ℝ, P) I 1 F a := hFb.comp a hR.contMDiffAt
  have hG : ContMDiffAt 𝓘(ℝ, P) I 1 G a := hQ.comp a hF
  have hDF (v : P) : (mfderiv 𝓘(ℝ, P) I F a v : E) =
      mfderiv 𝓘(ℝ, E) I Fb z (fderiv ℝ R a v) := by
    have hc := mfderiv_comp_apply a (hFb.mdifferentiableAt one_ne_zero)
      (hR.contMDiffAt.mdifferentiableAt one_ne_zero) v
    rw [mfderiv_eq_fderiv] at hc
    exact hc
  have hRinj : Function.Injective (fderiv ℝ R a) :=
    injective_fderiv_normalGraph P c (hu.differentiableAt one_ne_zero)
  have hFbinj : Function.Injective (mfderiv 𝓘(ℝ, E) I Fb z) :=
    ((Fb.isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hz).mfderivToContinuousLinearEquiv
      (by norm_num)).injective
  have hFinj : Function.Injective (mfderiv 𝓘(ℝ, P) I F a) := by
    intro v w hvw
    apply hRinj
    apply hFbinj
    exact (hDF v).symm.trans (hvw.trans (hDF w))
  have hDG (v : P) : (mfderiv 𝓘(ℝ, P) I G a v : E) =
      mfderiv 𝓘(ℝ, E) I Fb (Sb z) (fderiv ℝ Sb z (fderiv ℝ R a v)) := by
    have hc := mfderiv_comp_apply a (hQ.mdifferentiableAt one_ne_zero)
      (hF.mdifferentiableAt one_ne_zero) v
    have hc' : (mfderiv 𝓘(ℝ, P) I G a v : E) =
        mfderiv I I Q (Fb z) (mfderiv 𝓘(ℝ, P) I F a v) := hc
    rw [hDF v] at hc'
    exact hc'.trans (hchain (fderiv ℝ R a v)).symm
  let Λ : ℝ := (1 + δ) * (1 + omega) / (1 - δ)
  have hden : 0 < 1 - δ := sub_pos.mpr hδone
  have hΛ : 0 ≤ Λ := div_nonneg (by positivity) hden.le
  have hcancel : Λ * (1 - δ) = (1 + δ) * (1 + omega) :=
    div_mul_cancel₀ _ hden.ne'
  have hphysical (v : P) :
      Real.sqrt (g.inner (G a) (mfderiv 𝓘(ℝ, P) I G a v)
        (mfderiv 𝓘(ℝ, P) I G a v)) ≤
      Λ * Real.sqrt (g.inner (F a) (mfderiv 𝓘(ℝ, P) I F a v)
        (mfderiv 𝓘(ℝ, P) I F a v)) := by
    let tv : Tang := ⟨fderiv ℝ R a v, ⟨v, rfl⟩⟩
    have hcoord : ‖fderiv ℝ Sb z (fderiv ℝ R a v)‖ ≤
        (1 + omega) * ‖fderiv ℝ R a v‖ := by
      have h := (abs_le.mp (hlength tv)).2
      change ‖fderiv ℝ Sb z (fderiv ℝ R a v)‖ - ‖fderiv ℝ R a v‖ ≤
        omega * ‖fderiv ℝ R a v‖ at h
      linarith
    let gi : M → E → E → ℝ := fun x v w => g.inner x v w
    have hin : (1 - δ) * ‖fderiv ℝ R a v‖ ≤
        Real.sqrt (gi (F a) (mfderiv 𝓘(ℝ, P) I F a v)
          (mfderiv 𝓘(ℝ, P) I F a v)) := by
      have hi := hlower (fderiv ℝ R a v)
      change (1 - δ) * ‖fderiv ℝ R a v‖ ≤
        Real.sqrt (gi (Fb z) (mfderiv 𝓘(ℝ, E) I Fb z (fderiv ℝ R a v))
          (mfderiv 𝓘(ℝ, E) I Fb z (fderiv ℝ R a v))) at hi
      change (1 - δ) * ‖fderiv ℝ R a v‖ ≤
        Real.sqrt (gi (Fb z) (mfderiv 𝓘(ℝ, P) I F a v)
          (mfderiv 𝓘(ℝ, P) I F a v))
      rw [hDF v]
      exact hi
    have ho := hupper (fderiv ℝ Sb z (fderiv ℝ R a v))
    change Real.sqrt (gi (Fb (Sb z))
      (mfderiv 𝓘(ℝ, E) I Fb (Sb z) (fderiv ℝ Sb z (fderiv ℝ R a v)))
      (mfderiv 𝓘(ℝ, E) I Fb (Sb z) (fderiv ℝ Sb z (fderiv ℝ R a v)))) ≤
        (1 + δ) * ‖fderiv ℝ Sb z (fderiv ℝ R a v)‖ at ho
    have hbase : Fb (Sb z) = G a := Fb.right_inv hout
    have heq : gi (Fb (Sb z))
        (mfderiv 𝓘(ℝ, E) I Fb (Sb z) (fderiv ℝ Sb z (fderiv ℝ R a v)))
        (mfderiv 𝓘(ℝ, E) I Fb (Sb z) (fderiv ℝ Sb z (fderiv ℝ R a v))) =
        gi (G a) (mfderiv 𝓘(ℝ, P) I G a v) (mfderiv 𝓘(ℝ, P) I G a v) := by
      calc
        _ = gi (Fb (Sb z)) (mfderiv 𝓘(ℝ, P) I G a v)
            (mfderiv 𝓘(ℝ, P) I G a v) :=
          congrArg (fun w : E => gi (Fb (Sb z)) w w) (hDG v).symm
        _ = _ := congrArg (fun x : M => gi x
          (mfderiv 𝓘(ℝ, P) I G a v) (mfderiv 𝓘(ℝ, P) I G a v)) hbase
    change Real.sqrt (gi (G a) (mfderiv 𝓘(ℝ, P) I G a v)
      (mfderiv 𝓘(ℝ, P) I G a v)) ≤ _
    calc
      _ ≤ (1 + δ) * ‖fderiv ℝ Sb z (fderiv ℝ R a v)‖ := by
        rw [heq] at ho
        exact ho
      _ ≤ (1 + δ) * ((1 + omega) * ‖fderiv ℝ R a v‖) :=
        mul_le_mul_of_nonneg_left hcoord (by positivity)
      _ = Λ * ((1 - δ) * ‖fderiv ℝ R a v‖) := by
        rw [← mul_assoc, ← hcancel, mul_assoc]
      _ ≤ Λ * Real.sqrt (gi (F a) (mfderiv 𝓘(ℝ, P) I F a v)
          (mfderiv 𝓘(ℝ, P) I F a v)) := mul_le_mul_of_nonneg_left hin hΛ
  exact ⟨hF, hG, hFinj, hphysical⟩

section LocalDistance

variable [RegularSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Pointwise tangent control of the same chart-conjugated update gives every
strictly larger local old/new physical chord constant. The input immersion
comes from the normal graph and the supplied chart inverse. The neighborhood
can be chosen inside any supplied parameter neighborhood, and retains both
actual chart domains. -/
theorem exists_open_graph_riemannianEDistOf_le_of_chart_tangent_bounds
    (g : SmoothRiemannianMetric I M)
    (Fb : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞) (Q : M → M)
    (P : Submodule ℝ E) (c : E) (u : P → Pᗮ) (a : P)
    (hu : ContDiffAt ℝ 1 u a) :
    let R : P → E := fun x => c + (x : E) + (u x : E)
    let z := R a
    let Sb : E → E := fun w => Fb.symm (Q (Fb w))
    let Tang := LinearMap.range (fderiv ℝ R a).toLinearMap
    z ∈ Fb.source → ContMDiffAt I I 1 Q (Fb z) → Q (Fb z) ∈ Fb.target →
    (∀ v : E,
      (mfderiv 𝓘(ℝ, E) I Fb (Sb z) (fderiv ℝ Sb z v) : E) =
        mfderiv I I Q (Fb z) (mfderiv 𝓘(ℝ, E) I Fb z v)) →
    ∀ (δ omega : ℝ), 0 ≤ δ → δ < 1 → 0 ≤ omega →
    (∀ v : Tang, |‖fderiv ℝ Sb z v‖ - ‖(v : E)‖| ≤ omega * ‖(v : E)‖) →
    (∀ v : E, (1 - δ) * ‖v‖ ≤
      Real.sqrt (g.inner (Fb z) (mfderiv 𝓘(ℝ, E) I Fb z v)
        (mfderiv 𝓘(ℝ, E) I Fb z v))) →
    (∀ v : E,
      Real.sqrt (g.inner (Fb (Sb z)) (mfderiv 𝓘(ℝ, E) I Fb (Sb z) v)
        (mfderiv 𝓘(ℝ, E) I Fb (Sb z) v)) ≤ (1 + δ) * ‖v‖) →
    ∀ (K : ℝ≥0), (1 + δ) * (1 + omega) / (1 - δ) < (K : ℝ) →
    ∀ W : Set P, W ∈ 𝓝 a →
    ∃ U : Set P, IsOpen U ∧ a ∈ U ∧ U ⊆ W ∧
      (∀ x ∈ U, R x ∈ Fb.source ∧ Q (Fb (R x)) ∈ Fb.target) ∧
      ∀ x ∈ U, ∀ y ∈ U,
        riemannianEDistOf g (Q (Fb (R x))) (Q (Fb (R y))) ≤
          (K : ℝ≥0∞) * riemannianEDistOf g (Fb (R x)) (Fb (R y)) := by
  dsimp only
  let R : P → E := fun x => c + (x : E) + (u x : E)
  intro hz hQ hout hchain δ omega hδ hδone homega hlength hlower hupper K hK W hW
  let G : P → M := fun x => Q (Fb (R x))
  obtain ⟨hF, hG, hFinj, hphysical⟩ :=
    graph_immersion_and_physical_tangent_bound g Fb Q P c u a hu
      hz hQ hout hchain δ omega hδ hδone homega hlength hlower hupper
  let Λ : ℝ := (1 + δ) * (1 + omega) / (1 - δ)
  have hΛ : 0 ≤ Λ := div_nonneg (by positivity) (sub_pos.mpr hδone).le
  let Λn : ℝ≥0 := ⟨Λ, hΛ⟩
  have hΛK : Λn < K := hK
  obtain ⟨U₀, hU₀, haU₀, hdist⟩ :=
    exists_open_riemannianEDistOf_le_of_tangent_bound g hF hG hFinj hΛK hphysical
  have hR : ContDiffAt ℝ 1 R a :=
    (contDiffAt_const.add P.subtypeL.contDiff.contDiffAt).add
      (Pᗮ.subtypeL.contDiff.contDiffAt.comp a hu)
  have hnear : U₀ ∩ (W ∩ (R ⁻¹' Fb.source ∩ G ⁻¹' Fb.target)) ∈ 𝓝 a :=
    inter_mem (hU₀.mem_nhds haU₀) (inter_mem hW
      (inter_mem (hR.continuousAt.preimage_mem_nhds (Fb.open_source.mem_nhds hz))
        (hG.continuousAt.preimage_mem_nhds (Fb.open_target.mem_nhds hout))))
  obtain ⟨U, hUsub, hUopen, haU⟩ := _root_.mem_nhds_iff.mp hnear
  refine ⟨U, hUopen, haU, fun x hx => (hUsub hx).2.1,
    fun x hx => (hUsub hx).2.2, ?_⟩
  intro x hx y hy
  exact hdist x (hUsub hx).1 y (hUsub hy).1

end LocalDistance

end DifferentialGeometry.Geometry.Metric
end
