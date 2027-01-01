/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldDistance.MinimizingLens
import DifferentialGeometry.Geometry.Metric.CompleteMetricExists

/-! # Lifting metric segments to the regular locus

Any regular-endpoint metric segment stays in the regular locus. Its variation
can be measured in a complete auxiliary Riemannian metric agreeing with the
physical metric on an open neighborhood of the full minimizing lens.
-/

noncomputable section
open Filter Set Metric Manifold Bundle
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
namespace BryantOrbifold.RiemannianMetric
variable {X : Type*} [MetricSpace X] {A : Atlas X} (g : RiemannianMetric A)

/-- Ambient unit-arclength minimizing segments, with no differentiability or
singular-locus restriction in their hypotheses. -/
def HasArclengthSegments (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ a ∈ Icc 0 (dist x y), ∀ b ∈ Icc 0 (dist x y), dist (γ a) (γ b) = |a - b|

theorem arms_of_segments (hseg : HasArclengthSegments X)
    (a b : X) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ dist a b) :
    ∃ w : X, dist a w = s ∧ dist w b = dist a b - s := by
  obtain ⟨γ,h0,hL,hd⟩ := hseg a b
  have hl := hd 0 (left_mem_Icc.mpr dist_nonneg) s ⟨hs,hs'⟩
  have hr := hd s ⟨hs,hs'⟩ (dist a b) (right_mem_Icc.mpr dist_nonneg)
  refine ⟨γ s,?_,?_⟩
  · simpa only [h0,zero_sub,abs_neg,abs_of_nonneg hs] using hl
  · rw [hL,abs_of_nonpos (sub_nonpos.mpr hs')] at hr
    linarith

private theorem exists_regular_segment (hd : ∀ u v, edist u v = g.lengthEDist u v)
    (hseg : HasArclengthSegments X) (x y : A.regularOpen) :
    ∃ γ : ℝ → A.regularOpen, γ 0 = x ∧ γ (dist x.val y.val) = y ∧
      ∀ a ∈ Icc 0 (dist x.val y.val), ∀ b ∈ Icc 0 (dist x.val y.val),
        dist (γ a).val (γ b).val = |a - b| := by
  classical
  let L := dist x.val y.val
  obtain ⟨η,h0,hL,hi⟩ := hseg x.val y.val
  have hlens (s : ℝ) (hs : s ∈ Icc 0 L) : η s ∈ minimizingLens x.val y.val := by
    have ha := hi 0 (left_mem_Icc.mpr dist_nonneg) s hs
    have hb := hi s hs L (right_mem_Icc.mpr dist_nonneg)
    rw [h0,zero_sub,abs_neg,abs_of_nonneg hs.1] at ha
    change η L = y.val at hL
    rw [hL,abs_of_nonpos (sub_nonpos.mpr hs.2)] at hb
    change dist x.val (η s) + dist (η s) y.val = L
    linarith
  have hr (s : ℝ) (hs : s ∈ Icc 0 L) : A.Regular (η s) :=
    g.regular_of_mem_minimizingLens hd (arms_of_segments hseg) x.2 y.2 (hlens s hs)
  let γ (s : ℝ) : A.regularOpen := if h : s ∈ Icc 0 L then ⟨η s,hr s h⟩ else x
  have he (s : ℝ) (hs : s ∈ Icc 0 L) : (γ s).val = η s := by simp only [γ,dite_eq_left hs]
  exact ⟨γ,Subtype.ext ((he 0 (left_mem_Icc.mpr dist_nonneg)).trans h0),
    Subtype.ext ((he L (right_mem_Icc.mpr dist_nonneg)).trans hL),
    fun a ha b hb => by rw [he a ha,he b hb,hi a ha b hb]⟩

/-- The regular locus of a geodesic orbifold metric is connected if nonempty. -/
theorem connectedSpace_regularOpen_of_segments [Nonempty A.regularOpen]
    (hd : ∀ u v, edist u v = g.lengthEDist u v) (hseg : HasArclengthSegments X) :
    ConnectedSpace A.regularOpen := by
  apply connectedSpace_iff_univ.mpr
  refine ⟨univ_nonempty,isPreconnected_of_forall_pair ?_⟩
  intro x _ y _
  obtain ⟨γ,h0,hL,hi⟩ := g.exists_regular_segment hd hseg x y
  have hc : ContinuousOn γ (Icc 0 (dist x.val y.val)) := by
    apply LipschitzOnWith.continuousOn (K := 1)
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    change dist (γ a).val (γ b).val ≤ _; simp [hi a ha b hb,Real.dist_eq]
  exact ⟨γ '' Icc 0 (dist x.val y.val),subset_univ _,⟨0,left_mem_Icc.mpr dist_nonneg,h0⟩,
    ⟨_,right_mem_Icc.mpr dist_nonneg,hL⟩,isPreconnected_Icc.image γ hc⟩

variable [SecondCountableTopology X]

/-- The inclusion of the full smooth regular locus contracts intrinsic distance. -/
theorem edist_val_le_regularEDist (hd : ∀ u v, edist u v = g.lengthEDist u v)
    (u v : A.regularOpen) : edist u.val v.val ≤ riemannianEDistOf g.regularMetric u v := by
  apply RicciFlow.Metric.edist_le_riemannianEDistOf_of_local g.regularMetric Subtype.val _ u v
  intro p
  obtain ⟨W,hW,h⟩ := g.exists_nhds_regularEDist_eq p
  exact ⟨W,hW,fun a ha b hb => ((hd _ _).trans (h _ ha _ hb)).le⟩

omit [SecondCountableTopology X] in
/-- Two metrics agreeing on an open set have locally equal unrestricted
distances at each point of that set. -/
private theorem aux_local (G : SmoothRiemannianMetric model A.regularOpen) {W : Set A.regularOpen}
    (hW : IsOpen W) (he : ∀ z ∈ W, G.inner z = g.regularMetric.inner z)
    (z : A.regularOpen) (hz : z ∈ W) : ∃ U ∈ 𝓝 z, ∀ u ∈ U, ∀ v ∈ U,
      riemannianEDistOf G u v = riemannianEDistOf g.regularMetric u v := by
  let O : TopologicalSpace.Opens A.regularOpen := ⟨W,hW⟩
  let z' : O := ⟨z,hz⟩
  obtain ⟨P,hP,h⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq G O z'
  obtain ⟨Q,hQ,h'⟩ := exists_mem_nhds_riemannianEDistOf_restrictOpen_eq g.regularMetric O z'
  have hEq : G.restrictOpen O = g.regularMetric.restrictOpen O := by
    apply SmoothRiemannianMetric.ext_inner
    intro a v w
    change G.inner a.val v w = g.regularMetric.inner a.val v w
    rw [he a.val a.2]
  refine ⟨P ∩ Q ∩ W,inter_mem (inter_mem hP hQ) (hW.mem_nhds hz),?_⟩
  intro u hu v hv
  let u' : O := ⟨u,hu.2⟩
  let v' : O := ⟨v,hv.2⟩
  rw [← h u' v' hu.1.1 hv.1.1,hEq,h' u' v' hu.1.2 hv.1.2]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Any auxiliary smooth metric agreeing with the physical metric on an open
neighborhood of the lens attains at most the physical endpoint distance. -/
theorem auxEDist_le_of_eqOn_minimizingLens
    (hd : ∀ u v, edist u v = g.lengthEDist u v) (hseg : HasArclengthSegments X)
    (x y : A.regularOpen) (G : SmoothRiemannianMetric model A.regularOpen)
    {W : Set A.regularOpen} (hW : IsOpen W)
    (hKW : (Subtype.val : A.regularOpen → X) ⁻¹' minimizingLens x.val y.val ⊆ W)
    (he : ∀ z ∈ W, G.inner z = g.regularMetric.inner z) :
    riemannianEDistOf G x y ≤ edist x.val y.val := by
  classical
  let L := dist x.val y.val
  obtain ⟨γ,h0,hL,hi⟩ := g.exists_regular_segment hd hseg x y
  let η (t : ℝ) := (γ t).val
  have hη : LipschitzOnWith 1 η (Icc 0 L) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb
    simp [η,hi a ha b hb,Real.dist_eq]
  let F (z : X) : A.regularOpen := if h : A.Regular z then ⟨z,h⟩ else x
  have hF (z : A.regularOpen) : F z.val = z := by
    simp only [F,dite_eq_left (show A.Regular z.val from z.2)]
  have hσ (t : ℝ) : F (η t) = γ t := hF (γ t)
  let : RiemannianBundle (TangentSpace model : A.regularOpen → Type _) := ⟨G.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle V (TangentSpace model : A.regularOpen → Type _) :=
    ⟨G.inner,G.contMDiff.continuous,fun _ _ _ => rfl⟩
  let : PseudoEMetricSpace A.regularOpen := .ofRiemannianMetric model _
  let : WeakPseudoEMetricSpace A.regularOpen := PseudoEMetricSpace.toWeakPseudoEMetricSpace _
  have hvar := DifferentialGeometry.Topology.eVariationOn_comp_le_of_locally_lipschitzOn
    (f := F) (C := 1) hη.continuousOn (fun z hz => by
      obtain ⟨t,ht,rfl⟩ := hz
      have hm : γ t ∈ W := by
        apply hKW
        have hA := hi 0 (left_mem_Icc.mpr dist_nonneg) t ht
        have hB := hi t ht L (right_mem_Icc.mpr dist_nonneg)
        change γ L = y at hL
        rw [h0,zero_sub,abs_neg,abs_of_nonneg ht.1] at hA
        rw [hL,abs_of_nonpos (sub_nonpos.mpr ht.2)] at hB
        change dist x.val (γ t).val + dist (γ t).val y.val = L
        linarith
      obtain ⟨P,hP,haux⟩ := g.aux_local G hW he _ hm
      obtain ⟨Q,hQ,hreg⟩ := g.exists_nhds_regularEDist_eq (γ t)
      refine ⟨Subtype.val '' (P ∩ Q),A.regularOpen.isOpen.isOpenMap_subtype_val.image_mem_nhds
        (inter_mem hP hQ),?_⟩
      rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
      rw [hF,hF,ENNReal.coe_one,one_mul,hd]
      change riemannianEDistOf G a b ≤ _
      rw [haux _ ha.1 _ hb.1, hreg _ ha.2 _ hb.2])
  have hupper := riemannianEDistOf_le_riemannianCurveVariation G (F ∘ η)
    (show 0 ≤ L from dist_nonneg)
  have hEL := hη.comp_eVariationOn_le (mapsTo_id (Icc 0 L))
  rw [Function.comp_id,eVariationOn_id_Icc,ENNReal.coe_one,one_mul] at hEL
  rw [Function.comp_apply,Function.comp_apply,hσ,hσ,h0,hL] at hupper
  rw [ENNReal.coe_one,one_mul] at hvar
  rw [edist_dist]
  rw [sub_zero] at hEL
  exact hupper.trans (hvar.trans hEL)

/-- The regular inclusion is globally distance-preserving whenever the ambient
orbifold metric admits arclength-minimizing segments. -/
theorem edist_val_eq_regularEDist (hd : ∀ u v, edist u v = g.lengthEDist u v)
    (hseg : HasArclengthSegments X) (x y : A.regularOpen) :
    edist x.val y.val = riemannianEDistOf g.regularMetric x y := by
  exact le_antisymm (g.edist_val_le_regularEDist hd x y)
    (g.auxEDist_le_of_eqOn_minimizingLens hd hseg x y g.regularMetric isOpen_univ
      (subset_univ _) (fun _ _ => rfl))

end BryantOrbifold.RiemannianMetric
