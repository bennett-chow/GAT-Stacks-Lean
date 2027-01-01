import Continuation.DiracNormalGeometry.FramedCoordinates

/-! The actual metric coframe as a smooth chart of the original tangent bundle. -/
noncomputable section
open Bundle Set IndexTheory.Index
open scoped Manifold ContDiff Topology
namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : TangentSpinLift I M} (c : s.SmoothFrameLiftCover)

/-- The actual original coframe chart, retaining its genuine chart domain and fiber coordinates. -/
def metricCoframeChart (a : M) : OpenPartialHomeomorph (TangentBundle I M) (M × E4) where
  toFun p := (p.proj, metricCoframe c a p.proj p.2)
  invFun p := ⟨p.1, ((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2⟩
  source := {p | p.proj ∈ c.cover a}
  target := (c.cover a : Set M) ×ˢ Set.univ
  map_source' p hp := ⟨hp, mem_univ _⟩
  map_target' p hp := hp.1
  left_inv' p _ := by
    cases p with
    | mk x v =>
      change (⟨x, ((metricCoframe c a x).toContinuousLinearEquiv s.metric).symm
        (((metricCoframe c a x).toContinuousLinearEquiv s.metric) v)⟩ :
        TangentBundle I M) = ⟨x, v⟩
      rw [ContinuousLinearEquiv.symm_apply_apply]
  right_inv' p _ := by
    apply Prod.ext
    · rfl
    exact ((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).apply_symm_apply p.2
  open_source := (c.cover a).isOpen.preimage (FiberBundle.continuous_proj E4 (TangentSpace I))
  open_target := (c.cover a).isOpen.prod isOpen_univ
  continuousOn_toFun := (FiberBundle.continuous_proj E4 (TangentSpace I)).continuousOn.prodMk
    (contMDiffOn_metricCoframe_joint c a).continuousOn
  continuousOn_invFun := (contMDiffOn_metricCoframe_symm_joint c a).continuousOn

@[simp] theorem metricCoframeChart_source (a : M) :
    (metricCoframeChart c a).source = {p | p.proj ∈ c.cover a} := rfl

@[simp] theorem metricCoframeChart_target (a : M) :
    (metricCoframeChart c a).target = (c.cover a : Set M) ×ˢ Set.univ := rfl

@[simp] theorem metricCoframeChart_apply (a : M) (p : TangentBundle I M) :
    metricCoframeChart c a p = (p.proj, metricCoframe c a p.proj p.2) := rfl

@[simp] theorem metricCoframeChart_symm_apply (a : M) (p : M × E4) :
    (metricCoframeChart c a).symm p =
      (⟨p.1, ((metricCoframe c a p.1).toContinuousLinearEquiv s.metric).symm p.2⟩ :
        TangentBundle I M) := rfl

/-- The coframe chart is smooth in the original tangent bundle atlas. -/
theorem contMDiffOn_metricCoframeChart (a : M) :
    ContMDiffOn I.tangent (I.prod 𝓘(ℝ, E4)) ∞
      (metricCoframeChart c a) (metricCoframeChart c a).source :=
  (contMDiff_proj (F := E4) (TangentSpace I)).contMDiffOn.prodMk
    (contMDiffOn_metricCoframe_joint c a)

/-- The inverse chart is jointly smooth on its actual base-domain product. -/
theorem contMDiffOn_metricCoframeChart_symm (a : M) :
    ContMDiffOn (I.prod 𝓘(ℝ, E4)) I.tangent ∞
      (metricCoframeChart c a).symm (metricCoframeChart c a).target :=
  contMDiffOn_metricCoframe_symm_joint c a

end Smoothability.SpinSpinCCompatibility
