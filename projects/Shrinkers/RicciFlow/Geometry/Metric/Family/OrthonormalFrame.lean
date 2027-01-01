/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Bundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Pullback
import DifferentialGeometry.Bundle.OrthonormalFrame
import DifferentialGeometry.Geometry.Coordinates.Frame.ChangeOfBasis

/-!
# Local orthonormal frames for smooth metric families

The actual coefficient section is transported to the tangent bundle pulled back
by a smooth base map. The pinned smooth Gram–Schmidt theorem then supplies a
full local orthonormal frame. The metric-dependent norm structures occur only
inside the proof, indexed by the full parameter, and preserve the original
fiber topology. Zero-dimensional fibers are permitted.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Manifold
open scoped Manifold ContDiff Topology Bundle
namespace DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

variable (f : C^∞⟮IP, P; I, M⟯)
/-- The canonical pullback tangent total-space topology. -/
private local instance pullbackTangentTopology :
    TopologicalSpace (TotalSpace E (fun p : P => TangentSpace I (f p))) :=
  inferInstanceAs (TopologicalSpace (TotalSpace E (f *ᵖ (TangentSpace I))))
/-- The canonical pullback tangent local trivializations. -/
private local instance pullbackTangentFiberBundle :
    FiberBundle E (fun p : P => TangentSpace I (f p)) :=
  inferInstanceAs (FiberBundle E (f *ᵖ (TangentSpace I)))
private local instance pullbackTangentVectorBundle :
    VectorBundle ℝ E (fun p : P => TangentSpace I (f p)) :=
  inferInstanceAs (VectorBundle ℝ E (f *ᵖ (TangentSpace I)))
private local instance pullbackTangentSmoothBundle :
    ContMDiffVectorBundle ∞ E (fun p : P => TangentSpace I (f p)) IP :=
  inferInstanceAs (ContMDiffVectorBundle ∞ E (f *ᵖ (TangentSpace I)) IP)

omit [IsManifold IP ∞ P] in
private theorem contMDiff_metric_pullback
     (g : P → SmoothRiemannianMetric I M)
    (hg : ContMDiff IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => (⟨f p, (g p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))) :
    ContMDiff IP (IP.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => (⟨p, (g p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun p => TangentSpace I (f p) →L[ℝ]
          TangentSpace I (f p) →L[ℝ] ℝ))) := by
  intro p
  have h := hg p
  rw [contMDiffAt_hom_bundle] at h ⊢
  refine ⟨contMDiffAt_id, ?_⟩
  convert h.2 using 1
  funext q
  ext v w
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply]
  let t := trivializationAt E (TangentSpace I) (f p)
  by_cases hq : f q ∈ t.baseSet
  · have hqp : q ∈ (trivializationAt E (fun b => TangentSpace I (f b)) p).baseSet := hq
    have hqd : f q ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun b => TangentSpace I b →L[ℝ] ℝ) (f p)).baseSet := ⟨hq, Set.mem_univ _⟩
    have hqpd : q ∈ (trivializationAt (E →L[ℝ] ℝ)
        (fun b => TangentSpace I (f b) →L[ℝ] ℝ) p).baseSet := ⟨hqp, Set.mem_univ _⟩
    rw [Trivialization.coe_linearMapAt_of_mem _ hqpd,
      Trivialization.coe_linearMapAt_of_mem _ hqd]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply, Trivialization.continuousLinearMapAt_apply]
    have hs (u : E) :
        (Trivialization.symmL ℝ (trivializationAt E (fun b => TangentSpace I (f b)) p) q) u =
        (Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) (f p)) (f q)) u := by
      change (t.pullback f).symmL ℝ q u = t.symmL ℝ (f q) u
      rw [Trivialization.symmL_apply _ (show q ∈ (t.pullback f).baseSet from hq),
        Trivialization.symmL_apply _ hq]
      rw [Trivialization.symm_apply _ (show q ∈ (t.pullback f).baseSet from hq)]
      rfl
    rw [hs v, hs w]
    rfl
  · have hqd : f q ∉ (trivializationAt (E →L[ℝ] ℝ)
        (fun b => TangentSpace I b →L[ℝ] ℝ) (f p)).baseSet := fun h => hq h.1
    have hqpd : q ∉ (trivializationAt (E →L[ℝ] ℝ)
        (fun b => TangentSpace I (f b) →L[ℝ] ℝ) p).baseSet := fun h => hq h.1
    rw [Trivialization.linearMapAt_def_of_notMem _ hqpd,
      Trivialization.linearMapAt_def_of_notMem _ hqd]
    rfl


/-- The actual varying metric on the tangent bundle pulled back by the smooth base map. -/
private def pullbackMetric
    (g : P → SmoothRiemannianMetric I M)
    (hg : ContMDiff IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => (⟨f p, (g p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))) :
    ContMDiffRiemannianMetric IP ∞ E (fun p : P => TangentSpace I (f p)) where
  inner p := (g p).inner (f p)
  symm p := (g p).symm (f p)
  pos p := (g p).pos (f p)
  isVonNBounded p := (g p).isVonNBounded (f p)
  contMDiff := contMDiff_metric_pullback f g hg

omit [IsManifold IP ∞ P] in
private theorem exists_orthonormal_sections
    (g : P → SmoothRiemannianMetric I M)
    (hg : ContMDiff IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => (⟨f p, (g p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))))
    (p₀ : P) {n : ℕ} (v : Fin n → TangentSpace I (f p₀))
    (hv : ∀ i j, (g p₀).inner (f p₀) (v i) (v j) = if i = j then 1 else 0) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
      ∃ e : Fin n → ∀ p, TangentSpace I (f p),
        (∀ i, ContMDiffOn IP I.tangent ∞
          (fun p => (⟨f p, e i p⟩ : TangentBundle I M)) U) ∧
        (∀ p ∈ U, ∀ i j, (g p).inner (f p) (e i p) (e j p) = if i = j then 1 else 0) ∧
        ∀ i, e i p₀ = v i := by
  let G := pullbackMetric f g hg
  let : ∀ p : P, NormedAddCommGroup (TangentSpace I (f p)) := fun p =>
    (G.toRiemannianMetric.toCore p).toNormedAddCommGroupOfTopology
      (G.toRiemannianMetric.continuousAt p) (G.isVonNBounded p)
  let : ∀ p : P, InnerProductSpace ℝ (TangentSpace I (f p)) := fun p =>
    .ofCoreOfTopology (G.toRiemannianMetric.toCore p)
      (G.toRiemannianMetric.continuousAt p) (G.isVonNBounded p)
  let : IsContMDiffRiemannianBundle IP ∞ E (fun p : P => TangentSpace I (f p)) :=
    ⟨G.inner, G.contMDiff, fun _ _ _ => rfl⟩
  have hv' : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    exact hv
  obtain ⟨U, hU, hp, e, he, horth, heq⟩ :=
    exists_contMDiff_orthonormal_sections (I := IP) (F := E) (m := ∞)
      (V := fun p : P => TangentSpace I (f p)) p₀ v hv'
  refine ⟨U, hU, hp, e, ?_, ?_, heq⟩
  · intro i p hp
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨(f.contMDiff p).contMDiffWithinAt, ?_⟩
    exact Bundle.contMDiffWithinAt_section.mp (he i p hp)
  · intro p hp
    exact orthonormal_iff_ite.mp (horth p hp)

omit [IsManifold IP ∞ P] in
private theorem exists_orthonormal_frame [FiniteDimensional ℝ E]
    (g : P → SmoothRiemannianMetric I M)
    (hg : ContMDiff IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => (⟨f p, (g p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))))
    (p₀ : P) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧
      ∃ e : Fin (Module.finrank ℝ E) → ∀ p, TangentSpace I (f p),
        (∀ i, ContMDiffOn IP I.tangent ∞
          (fun p => (⟨f p, e i p⟩ : TangentBundle I M)) U) ∧
        (∀ p ∈ U, ∀ i j, (g p).inner (f p) (e i p) (e j p) = if i = j then 1 else 0) := by
  let G := pullbackMetric f g hg
  let : ∀ p : P, NormedAddCommGroup (TangentSpace I (f p)) := fun p =>
    (G.toRiemannianMetric.toCore p).toNormedAddCommGroupOfTopology
      (G.toRiemannianMetric.continuousAt p) (G.isVonNBounded p)
  let : ∀ p : P, InnerProductSpace ℝ (TangentSpace I (f p)) := fun p =>
    .ofCoreOfTopology (G.toRiemannianMetric.toCore p)
      (G.toRiemannianMetric.continuousAt p) (G.isVonNBounded p)
  let b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I (f p₀)) :=
    stdOrthonormalBasis ℝ (TangentSpace I (f p₀))
  have hb : ∀ i j, (g p₀).inner (f p₀) (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  obtain ⟨U, hU, hp, e, he, horth, _⟩ := exists_orthonormal_sections f g hg p₀ b hb
  exact ⟨U, hU, hp, e, he, horth⟩

omit [IsManifold IP ∞ P] in
/-- A smooth family of actual metric coefficients has a local full orthonormal
frame along any smooth base map. Smoothness is required only on the specified
open parameter set; the returned neighborhood stays inside that set. The metric
remains explicit and no common family-wide metric norm is assumed. -/
theorem exists_contMDiffOn_metric_family_orthonormal_frame [FiniteDimensional ℝ E]
    (g : P → SmoothRiemannianMetric I M) {A : Set P} (hA : IsOpen A)
    (hg : ContMDiffOn IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => (⟨f p, (g p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) A)
    (p₀ : P) (hp₀ : p₀ ∈ A) :
    ∃ U : Set P, IsOpen U ∧ p₀ ∈ U ∧ U ⊆ A ∧
      ∃ e : Fin (Module.finrank ℝ E) → ∀ p, TangentSpace I (f p),
        (∀ i, ContMDiffOn IP I.tangent ∞
          (fun p => (⟨f p, e i p⟩ : TangentBundle I M)) U) ∧
        (∀ p ∈ U, ∀ i j, (g p).inner (f p) (e i p) (e j p) = if i = j then 1 else 0) := by
  classical
  let O : TopologicalSpace.Opens P := ⟨A, hA⟩
  let fO : C^∞⟮IP, O; I, M⟯ := ⟨fun p => f p, f.contMDiff.comp contMDiff_subtype_val⟩
  have hgO : ContMDiff IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : O => (⟨fO p, (g p).inner (fO p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) := by
    intro p
    exact contMDiffAt_subtype_iff.mpr ((hg p p.property).contMDiffAt (hA.mem_nhds p.property))
  obtain ⟨V, hV, hp, e, he, horth⟩ := exists_orthonormal_frame fO (fun p : O => g p) hgO ⟨p₀, hp₀⟩
  let U : Set P := Subtype.val '' V
  have hU : IsOpen U := hA.isOpenMap_subtype_val V hV
  let e' : Fin (Module.finrank ℝ E) → ∀ p, TangentSpace I (f p) :=
    fun i p => if hp : p ∈ A then e i ⟨p, hp⟩ else 0
  have hUA : U ⊆ A := fun p hp => by
    obtain ⟨q, _, rfl⟩ := hp
    exact q.property
  refine ⟨U, hU, ⟨⟨p₀, hp₀⟩, hp, rfl⟩, hUA, e', ?_, ?_⟩
  · intro i p hp
    obtain ⟨q, hq, rfl⟩ := hp
    have hh := (he i q hq).contMDiffAt (hV.mem_nhds hq)
    have heq : (fun z : O => (⟨f z, e' i z⟩ : TangentBundle I M)) =
        (fun z : O => (⟨fO z, e i z⟩ : TangentBundle I M)) := by
      funext z
      have hz : (z : P) ∈ A := z.property
      simp only [e', dite_eq_left hz]
      rfl
    apply ContMDiffAt.contMDiffWithinAt
    apply (contMDiffAt_subtype_iff (x := q)).mp
    rw [heq]
    exact hh
  · intro p hp i j
    obtain ⟨q, hq, rfl⟩ := hp
    have hqA : (q : P) ∈ A := q.property
    simp only [e', dite_eq_left hqA]
    exact horth q hq i j

/-- Gram–Schmidt using the actual metric at the specified point. The norm
instances are local and induce the unchanged tangent topology. -/
def metricGramSchmidtNormed (g : SmoothRiemannianMetric I M) (x : M)
    {n : ℕ} (raw : Fin n → TangentSpace I x) : Fin n → TangentSpace I x :=
  letI : NormedAddCommGroup (TangentSpace I x) :=
    (g.toRiemannianMetric.toCore x).toNormedAddCommGroupOfTopology
      (g.toRiemannianMetric.continuousAt x) (g.isVonNBounded x)
  letI : InnerProductSpace ℝ (TangentSpace I x) :=
    .ofCoreOfTopology (g.toRiemannianMetric.toCore x)
      (g.toRiemannianMetric.continuousAt x) (g.isVonNBounded x)
  InnerProductSpace.gramSchmidtNormed ℝ raw

omit [IsManifold IP ∞ P] in
private theorem contMDiff_metricGramSchmidtNormed
    (g : P → SmoothRiemannianMetric I M)
    (hg : ContMDiff IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => (⟨f p, (g p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))))
    {n : ℕ} (raw : Fin n → ∀ p, TangentSpace I (f p))
    (hraw : ∀ i, ContMDiff IP I.tangent ∞
      (fun p => (⟨f p, raw i p⟩ : TangentBundle I M)))
    (hlin : ∀ p, LinearIndependent ℝ (fun i => raw i p)) :
    (∀ i, ContMDiff IP I.tangent ∞
      (fun p => (⟨f p, metricGramSchmidtNormed (g p) (f p)
        (fun j => raw j p) i⟩ : TangentBundle I M))) ∧
    (∀ p i j, (g p).inner (f p)
      (metricGramSchmidtNormed (g p) (f p) (fun j => raw j p) i)
      (metricGramSchmidtNormed (g p) (f p) (fun j => raw j p) j) =
        if i = j then 1 else 0) := by
  let G := pullbackMetric f g hg
  let metricNorm : ∀ p : P, NormedAddCommGroup (TangentSpace I (f p)) := fun p =>
    ((g p).toRiemannianMetric.toCore (f p)).toNormedAddCommGroupOfTopology
      ((g p).toRiemannianMetric.continuousAt (f p)) ((g p).isVonNBounded (f p))
  let := metricNorm
  let metricInner : ∀ p : P, InnerProductSpace ℝ (TangentSpace I (f p)) := fun p =>
    .ofCoreOfTopology ((g p).toRiemannianMetric.toCore (f p))
      ((g p).toRiemannianMetric.continuousAt (f p)) ((g p).isVonNBounded (f p))
  let := metricInner
  let metricBundle : IsContMDiffRiemannianBundle IP ∞ E (fun p : P => TangentSpace I (f p)) :=
    ⟨G.inner, G.contMDiff, fun _ _ _ => rfl⟩
  let := metricBundle
  have hraw' (i : Fin n) : ContMDiff IP (IP.prod 𝓘(ℝ, E)) ∞
      (fun p => (⟨p, raw i p⟩ : TotalSpace E (fun p => TangentSpace I (f p)))) := by
    intro p
    rw [Bundle.contMDiffAt_section]
    exact (Bundle.contMDiffAt_totalSpace.mp (hraw i p)).2
  constructor
  · intro i p
    have he : ContMDiffAt IP (IP.prod 𝓘(ℝ, E)) ∞
        (fun q => (⟨q, InnerProductSpace.gramSchmidtNormed ℝ
          (fun j => raw j q) i⟩ : TotalSpace E (fun q => TangentSpace I (f q)))) p := by
      apply contMDiffAt_gramSchmidtNormed_bundle
        (I := IP) (F := E) (V := fun p => TangentSpace I (f p)) (m := ∞)
      · exact fun j => hraw' j p
      · simpa only [linearIndependent_iff'] using hlin p
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨f.contMDiff p, ?_⟩
    rw [Bundle.contMDiffAt_section] at he
    exact he
  · intro p i j
    have hlin' : LinearIndependent ℝ (fun i => raw i p) := by
      simpa only [linearIndependent_iff'] using hlin p
    exact orthonormal_iff_ite.mp
      (InnerProductSpace.gramSchmidtNormed_orthonormal hlin') i j

omit [IsManifold IP ∞ P] in
/-- Actual Gram–Schmidt of supplied smooth independent sections is smooth and
orthonormal on the entire specified open parameter set. No shrinking occurs. -/
theorem contMDiffOn_metricGramSchmidtNormed
    (g : P → SmoothRiemannianMetric I M) {A : Set P} (hA : IsOpen A)
    (hg : ContMDiffOn IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p => (⟨f p, (g p).inner (f p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) A)
    {n : ℕ} (raw : Fin n → ∀ p, TangentSpace I (f p))
    (hraw : ∀ i, ContMDiffOn IP I.tangent ∞
      (fun p => (⟨f p, raw i p⟩ : TangentBundle I M)) A)
    (hlin : ∀ p ∈ A, LinearIndependent ℝ (fun i => raw i p)) :
    (∀ i, ContMDiffOn IP I.tangent ∞
      (fun p => (⟨f p, metricGramSchmidtNormed (g p) (f p)
        (fun j => raw j p) i⟩ : TangentBundle I M)) A) ∧
    (∀ p ∈ A, ∀ i j, (g p).inner (f p)
      (metricGramSchmidtNormed (g p) (f p) (fun j => raw j p) i)
      (metricGramSchmidtNormed (g p) (f p) (fun j => raw j p) j) =
        if i = j then 1 else 0) := by
  let O : TopologicalSpace.Opens P := ⟨A, hA⟩
  let fO : C^∞⟮IP, O; I, M⟯ := ⟨fun p => f p, f.contMDiff.comp contMDiff_subtype_val⟩
  have hgO : ContMDiff IP (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : O => (⟨fO p, (g p).inner (fO p)⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) := by
    intro p
    exact contMDiffAt_subtype_iff.mpr ((hg p p.property).contMDiffAt (hA.mem_nhds p.property))
  have hrawO (i : Fin n) : ContMDiff IP I.tangent ∞
      (fun p : O => (⟨fO p, raw i p⟩ : TangentBundle I M)) := by
    intro p
    exact contMDiffAt_subtype_iff.mpr
      ((hraw i p p.property).contMDiffAt (hA.mem_nhds p.property))
  obtain ⟨hsmooth, horth⟩ := contMDiff_metricGramSchmidtNormed
    fO (fun p : O => g p) hgO (fun i p => raw i p) hrawO
    (fun p => hlin p p.property)
  constructor
  · intro i p hp
    exact ((contMDiffAt_subtype_iff (x := (⟨p, hp⟩ : O))).mp
      (hsmooth i ⟨p, hp⟩)).contMDiffWithinAt
  · intro p hp i j
    exact horth ⟨p, hp⟩ i j

/-- The actual orthonormalization of the fixed coordinate basis for a metric family. -/
def coordinateMetricFrame [FiniteDimensional ℝ E]
    (g : ℝ → SmoothRiemannianMetric I M) (α : M)
    (i : Fin (Module.finrank ℝ E)) (p : ℝ × M) : TangentSpace I p.2 :=
  metricGramSchmidtNormed (g p.1) p.2
    (fun j => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j p.2) i

/-- The actual coordinate frame supplies one coherent orthonormal frame on the
whole time-by-chart rectangle. The time family may be nonconstant; its only
regularity input is its actual jointly smooth metric coefficient graph. -/
theorem contMDiffOn_coordinateMetricFrame [FiniteDimensional ℝ E]
    (g : ℝ → SmoothRiemannianMetric I M) (α : M) {J : Set ℝ} (hJ : IsOpen J)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ)) :
    (∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M => (⟨p.2, coordinateMetricFrame g α i p⟩ : TangentBundle I M))
        (J ×ˢ (chartAt H α).source)) ∧
    (∀ p ∈ J ×ˢ (chartAt H α).source, ∀ i j,
      (g p.1).inner p.2 (coordinateMetricFrame g α i p) (coordinateMetricFrame g α j p) =
        if i = j then 1 else 0) := by
  have hraw (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent ∞
        (fun p : ℝ × M => (⟨p.2,
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i p.2⟩ :
            TangentBundle I M)) (J ×ˢ (chartAt H α).source) :=
    (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) α i).comp
      contMDiff_snd.contMDiffOn (fun _ hp => hp.2)
  have hlin (p : ℝ × M) (hp : p ∈ J ×ˢ (chartAt H α).source) :
      LinearIndependent ℝ (fun i =>
        DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i p.2) := by
    have hf := DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber_isLocalFrame (I := I) α
    exact hf.linearIndependent hp.2
  exact contMDiffOn_metricGramSchmidtNormed
    (ContMDiffMap.snd : C^∞⟮𝓘(ℝ, ℝ).prod I, ℝ × M; I, M⟯)
    (fun p : ℝ × M => g p.1) (hJ.prod (chartAt H α).open_source)
    (hg.mono (prod_mono_right (subset_univ _)))
    (fun i p => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i p.2)
    hraw hlin

end DifferentialGeometry.Geometry.Riemannian
