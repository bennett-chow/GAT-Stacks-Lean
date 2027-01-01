/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RoundWindowInfinitesimal
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.InteriorEuclideanEntropy

/-! # Every point at the future boundary of a round slab has positive original radius -/
noncomputable section
open Set Filter MeasureTheory Bamler
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal
universe u
namespace BryantBlueprint.PhysicalSourceSlabs
open SphericalEnd
variable {S : ClosedFlowSource.{u}} {F : MetricFlow.{u} (Iic (0 : ℝ))} {μ : F.ConjugateHeatFlow}
local notation "P" => ofConjugateHeatFlowSupport μ
variable {R : PhysicalTangentSequence S (ofConjugateHeatFlowSupport μ)} {B : PhysicalSourceSlabs R}
    {p : (ofConjugateHeatFlowSupport μ).flow.Slice ⟨0, mem_Iic.mpr le_rfl⟩}

/-- Positivity holds at every point of the right endpoint, including when the
radius and metric there were unknown. It follows from the negative-entropy
original zoom and the sharp Euclidean inequality for that very zoom. -/
theorem RadiusAtlas.radius_pos_at_end_of_round_window (D : B.RadiusAtlas p)
    (b : Iic (0 : ℝ)) {a : ℝ} (hab : a < b) (hb : (b : ℝ) < 0)
    (hround : ∀ᵐ t : ℝ, ∀ (ht : t ∈ Ioo a (b : ℝ)),
      ∃ θ : (P).flow.Slice ⟨t, (ht.2.trans hb).le⟩ ≃ RoundCylinder,
        ∀ y z, edist y z = cylinderSliceEDist ⟨t, ht.2.trans hb⟩ (θ y) (θ z))
    (x : (P).flow.Slice b) : 0 < D.radius ⟨b,x⟩ := by
  by_contra! hf
  obtain ⟨G,ν,hV,hz,hH,hfut,E,hE⟩ := D.exists_supported_negative_entropy_tangent b x hb
    (le_antisymm hf bot_le)
  let V := ofConjugateHeatFlowSupport ν
  obtain ⟨v⟩ := V.nonempty_slice ⟨0,mem_Iic.mpr le_rfl⟩
  obtain ⟨A⟩ := E.nonempty_zoomAtlas hfut hH hz v
  have he := ae_euclidean_embedding_of_past_round_window b hab hb hround x hV
  have hpos : volume (Ioo (-2:ℝ) (-1)) ≠ 0 := by simp [Real.volume_Ioo]
  obtain ⟨s,hs,hs₁,hs₂⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hpos
    (ae_restrict_of_ae (he.and (A.ae_entropy_nonneg_of_euclidean_embedding hH)))
  have ht : s < 0 := hs.2.trans (by norm_num)
  obtain ⟨j,hj,_⟩ := hs₁ ht.le ht
  exact hE.not_ge (hs₂ ht ⟨j,hj⟩)

end BryantBlueprint.PhysicalSourceSlabs
