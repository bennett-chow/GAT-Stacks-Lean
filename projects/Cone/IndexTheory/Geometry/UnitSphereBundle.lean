import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit
import DifferentialGeometry.Topology.Manifold.SubmersionFiber
import DifferentialGeometry.Bundle.TangentSpace
import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-!
# Smooth structure on the metric unit tangent bundle

The existing `MetricUnitTangent g` is the regular level one of the actual
fiberwise squared metric norm. Its regularity follows from vertical scaling,
whose squared norm has derivative two at every unit vector.
-/

open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem contMDiff_metricNormSq (g : SmoothRiemannianMetric I M) :
    ContMDiff I.tangent 𝓘(ℝ) ∞
      (fun p : TangentBundle I M => g.inner p.proj p.2 p.2) := by
  have hg := g.contMDiff.comp (contMDiff_proj (F := E) (TangentSpace I))
  have ht : ContMDiff I.tangent (I.prod 𝓘(ℝ)) ∞
      (fun p : TangentBundle I M =>
        TotalSpace.mk' ℝ (E := fun _ : M => ℝ) p.proj (g.inner p.proj p.2 p.2)) :=
    ContMDiff.clm_bundle_apply₂ (E₁ := TangentSpace I) (E₂ := TangentSpace I)
      (E₃ := fun _ : M => ℝ) (b := fun p : TangentBundle I M => p.proj)
      (ψ := fun p => g.inner p.proj) (v := fun p => p.2) (w := fun p => p.2)
      hg contMDiff_id contMDiff_id
  intro p
  exact (contMDiffAt_totalSpace.mp (ht p)).2

private theorem metricNormSq_regular (g : SmoothRiemannianMetric I M)
    (p : TangentBundle I M) (hp : g.inner p.proj p.2 p.2 = 1) :
    Function.Surjective (mfderiv I.tangent 𝓘(ℝ)
      (fun q : TangentBundle I M => g.inner q.proj q.2 q.2) p) := by
  let c : ℝ → TangentBundle I M := fun t => ⟨p.proj, t • p.2⟩
  have hc : ContMDiff 𝓘(ℝ) I.tangent ∞ c :=
    (contMDiff_tangentFiber (I := I) p.proj).comp
      (contDiff_id.smul contDiff_const).contMDiff
  have hc1 : c 1 = p := by simp [c]
  have hq : (fun t => g.inner (c t).proj (c t).2 (c t).2) =
      (fun t : ℝ => t ^ 2) := by
    funext t
    simp [c, map_smul, hp, pow_two]
  have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ)
      (fun t : ℝ => t ^ 2) 1 (1 : ℝ) = (2 : ℝ) := by
    rw [mfderiv_eq_fderiv]
    change fderiv ℝ (fun t : ℝ => t ^ 2) 1 1 = 2
    have hh : HasDerivAt (fun t : ℝ => t ^ 2) 2 1 := by
      change HasDerivAt ((id : ℝ → ℝ) ^ 2) (2 : ℝ) 1
      convert (hasDerivAt_id (1 : ℝ)).pow 2 using 1
      norm_num
    rw [hh.hasFDerivAt.fderiv]
    norm_num
  have hchain := mfderiv_comp_apply (1 : ℝ)
    ((contMDiff_metricNormSq g).mdifferentiable (by simp) (c 1))
    (hc.mdifferentiable (by simp) 1) (1 : ℝ)
  change mfderiv 𝓘(ℝ) 𝓘(ℝ)
    (fun t => g.inner (c t).proj (c t).2 (c t).2) 1 (1 : ℝ) = _ at hchain
  erw [hq, hd, hc1] at hchain
  intro r
  change ℝ at r
  refine ⟨(r / 2) • (mfderiv 𝓘(ℝ) I.tangent c 1 (1 : ℝ)), ?_⟩
  erw [map_smul, ← hchain]
  change r / 2 * 2 = r
  ring

end IndexTheory

namespace DifferentialGeometry.MetricUnitTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Topology.Manifold

/-- The regular-level smooth structure on the existing metric-unit carrier. -/
instance chartedSpace (g : SmoothRiemannianMetric I M) :
    ChartedSpace (Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
      (MetricUnitTangent g) :=
  regularFiberChartedSpace
    (fun p : TangentBundle I M => g.inner p.proj p.2 p.2) 1
    (IndexTheory.contMDiff_metricNormSq g) (IndexTheory.metricNormSq_regular g)

instance isManifold (g : SmoothRiemannianMetric I M) :
    IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ) ∞
      (MetricUnitTangent g) :=
  regularFiberIsManifold
    (fun p : TangentBundle I M => g.inner p.proj p.2 p.2) 1
    (IndexTheory.contMDiff_metricNormSq g) (IndexTheory.metricNormSq_regular g)

/-- The actual unit tangent inclusion, bundled with the smoothness produced
by the regular-level construction. -/
def inclusion (g : SmoothRiemannianMetric I M) :
    ContMDiffMap
      𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
      I.tangent (MetricUnitTangent g) (TangentBundle I M) ∞ :=
  ⟨Subtype.val, contMDiff_regularFiberInclusion
    (fun p : TangentBundle I M => g.inner p.proj p.2 p.2) 1
    (IndexTheory.contMDiff_metricNormSq g) (IndexTheory.metricNormSq_regular g)⟩

@[simp]
theorem inclusion_apply (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) :
    inclusion g p = p.1 := rfl

/-- Projection to the base of the actual smooth metric-unit tangent bundle. -/
def projection (g : SmoothRiemannianMetric I M) :
    ContMDiffMap
      𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
      I (MetricUnitTangent g) M ∞ :=
  ⟨base, (contMDiff_proj (F := E) (TangentSpace I)).comp (inclusion g).contMDiff⟩

@[simp]
theorem projection_apply (g : SmoothRiemannianMetric I M) (p : MetricUnitTangent g) :
    projection g p = base p := rfl

theorem contMDiff_iff
    {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
    [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [TopologicalSpace P] [ChartedSpace HP P]
    (g : SmoothRiemannianMetric I M) (f : P → MetricUnitTangent g) :
    ContMDiff IP
      𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ) ∞ f ↔
      ContMDiff IP I.tangent ∞ (Subtype.val ∘ f) :=
  contMDiff_regularFiber_iff
    (fun p : TangentBundle I M => g.inner p.proj p.2 p.2) 1
    (IndexTheory.contMDiff_metricNormSq g) (IndexTheory.metricNormSq_regular g) f

theorem mfderiv_inclusion_injective (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) :
    Function.Injective (mfderiv
      𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
      I.tangent (inclusion g) p) :=
  mfderiv_regularFiberInclusion_injective
    (fun p : TangentBundle I M => g.inner p.proj p.2 p.2) 1
    (IndexTheory.contMDiff_metricNormSq g) (IndexTheory.metricNormSq_regular g) p

/-- The tautological unit section lives in the pulled-back tangent bundle,
not in the tangent bundle of the sphere total space. -/
def tautologicalSection (g : SmoothRiemannianMetric I M) :
    ContMDiffSection
      𝓘(ℝ, Fin (Module.finrank ℝ (E × E) - Module.finrank ℝ ℝ) → ℝ)
      E ∞ ((projection g) *ᵖ (TangentSpace I : M → Type _)) :=
  ⟨vec, by
    intro p
    apply (contMDiffAt_section (F := E)
      (E := (projection g) *ᵖ (TangentSpace I : M → Type _)) p).mpr
    exact (contMDiffAt_totalSpace.mp ((inclusion g).contMDiff p)).2⟩

@[simp]
theorem tautologicalSection_apply (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) : tautologicalSection g p = vec p := rfl

theorem tautologicalSection_unit (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) :
    g.inner (projection g p) (tautologicalSection g p) (tautologicalSection g p) = 1 :=
  p.2

theorem tautologicalSection_lift (g : SmoothRiemannianMetric I M)
    (p : MetricUnitTangent g) :
    Pullback.lift (projection g)
      (TotalSpace.mk' E p (tautologicalSection g p)) = inclusion g p := rfl

end DifferentialGeometry.MetricUnitTangent
