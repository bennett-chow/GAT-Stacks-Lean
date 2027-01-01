/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CechRepresentationVectorBundle
public import Smoothability.Topology.CechCocycleBundleAction

/-! # Actual evaluation from a principal cocycle bundle and its representation

Evaluation applies the representation to the principal fibre coordinate. Its
continuity uses the actual glued total-space topologies and the common original
cover. The chart and right-action equations express the association directly;
no quotient-space identification or smoothness is asserted.
-/

public section
noncomputable section

open Bundle TopologicalSpace

namespace Smoothability

variable {𝕜 X ι G F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  (U : ι → Opens X)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)
  (hU : (⋃ i, (U i : Set X)) = Set.univ)
  (ρ : G →ₜ* (F →L[𝕜] F))

local notation "Z" => cechCocycleBundleCore U g hg hU
local notation "W" => cechRepresentationVectorBundleCore U g hg hU ρ

/-- Principal evaluation is jointly continuous in the principal point and model
vector, for the original principal and represented bundle topologies. -/
theorem continuous_cechRepresentationEvaluation :
    Continuous (fun p : (Z).TotalSpace × F =>
      (⟨p.1.proj, ρ p.1.2 p.2⟩ : (W).TotalSpace)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  rw [FiberBundle.continuousAt_totalSpace F]
  have hb : Continuous (fun q : (Z).TotalSpace × F => q.1.proj) :=
    (FiberBundle.continuous_proj G (Z).Fiber).comp continuous_fst
  refine ⟨hb.continuousAt, ?_⟩
  have hchart := (((Z).localTrivAt p.1.proj).continuousAt
    (by exact FiberBundleCore.mk_mem_localTrivAt_source Z p.1.proj p.1.2)).comp
      continuous_fst.continuousAt
  have hm := (ρ.continuous.continuousAt.comp hchart.snd).clm_apply
    (continuous_snd.continuousAt :
      ContinuousAt (fun q : (Z).TotalSpace × F => q.2) p)
  convert hm using 1
  ext q
  change
    ρ (cechExtendedTransition U g (cechCoverIndex U hU q.1.proj)
        (cechCoverIndex U hU p.1.proj) q.1.proj) (ρ q.1.2 q.2) =
      ρ (cechExtendedTransition U g (cechCoverIndex U hU q.1.proj)
        (cechCoverIndex U hU p.1.proj) q.1.proj * (id (α := G) q.1.2)) q.2
  rw [map_mul, mul_apply_eq_comp]
  rfl

/-- Actual continuous evaluation into the represented vector bundle. -/
@[expose] def cechRepresentationEvaluation : C((Z).TotalSpace × F, (W).TotalSpace) :=
  ⟨fun p => ⟨p.1.proj, ρ p.1.2 p.2⟩,
    continuous_cechRepresentationEvaluation U g hg hU ρ⟩

/-- The original fibre-coordinate formula is retained by the bundled map. -/
theorem cechRepresentationEvaluation_apply (p : (Z).TotalSpace) (v : F) :
    cechRepresentationEvaluation U g hg hU ρ (p, v) =
      (⟨p.proj, ρ p.2 v⟩ : (W).TotalSpace) := rfl

/-- Evaluation preserves the actual original base point. -/
theorem cechRepresentationEvaluation_proj (p : (Z).TotalSpace) (v : F) :
    (cechRepresentationEvaluation U g hg hU ρ (p, v)).proj = p.proj := rfl

/-- In any original chart containing the principal point, evaluation uses that
chart's actual principal coordinate and the same representation. -/
theorem cechRepresentationEvaluation_localTriv
    (i : ι) (p : (Z).TotalSpace) (hi : p.proj ∈ U i) (v : F) :
    (W).localTriv i (cechRepresentationEvaluation U g hg hU ρ (p, v)) =
      (p.proj, ρ ((Z).localTriv i p).2 v) := by
  change
    (p.proj, ρ (cechExtendedTransition U g (cechCoverIndex U hU p.proj) i p.proj)
      (ρ p.2 v)) =
    (p.proj, ρ (cechExtendedTransition U g (cechCoverIndex U hU p.proj) i p.proj *
      (id (α := G) p.2)) v)
  rw [cechExtendedTransition_eq U g (cechCoverIndex U hU p.proj) i p.proj
    (cechCoverIndex_mem U hU p.proj) hi]
  rw [map_mul, mul_apply_eq_comp]
  rfl

/-- The original principal right action is balanced against the original
representation on the model vector, with the genuine group multiplication order. -/
theorem cechRepresentationEvaluation_rightTranslation
    (a : G) (p : (Z).TotalSpace) (v : F) :
    cechRepresentationEvaluation U g hg hU ρ
        (cechCocycleBundleRightTranslation U hU g hg a p, v) =
      cechRepresentationEvaluation U g hg hU ρ (p, ρ a v) := by
  change (⟨p.proj, ρ ((id (α := G) p.2) * a) v⟩ : (W).TotalSpace) =
    ⟨p.proj, ρ p.2 (ρ a v)⟩
  rw [map_mul, mul_apply_eq_comp]
  rfl

end Smoothability
