/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentGoodTime

/-! The true based rescalings of a full ancient metric flow, on the literal
standard ambient domain `(-∞,0]`. Only the equal ambient domains are relabelled;
actual times, flow, probabilities and kernels are definitionally unchanged. -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair
open scoped Topology ENNReal NNReal
universe u v
namespace RicciFlow.VolumeDichotomy

/-- Relabel an equal ambient time set without changing any actual geometry
or distinguished measure. In particular this is not restriction to support. -/
def equalAmbientPair {I J : Set ℝ} (P : MetricFlowPair.{u} I) (hIJ : I = J) :
    MetricFlowPair.{u} J where
  times := P.times
  subset := hIJ ▸ P.subset
  null_compl := by rw [← hIJ]; exact P.null_compl
  flow := P.flow
  conjugate := P.conjugate
  fullSupport := P.fullSupport

/-- Native compact-time convergence is unchanged by equal ambient relabelling.
The actual correspondence is retained, with exactly the same slice spaces. -/
theorem convergesWithinOnCompacts_equalAmbient
    {I K : Option ℕ → Set ℝ} {A J : Set ℝ}
    (P : ∀ o, MetricFlowPair.{u} (I o))
    (C : Correspondence.{u, v} (fun o => (P o).flow) A) (hIK : ∀ o, I o = K o)
    (h : ConvergesWithinOnCompacts P C J) :
    ConvergesWithinOnCompacts (fun o => equalAmbientPair (P o) (hIK o)) C J := by
  intro a b hab
  have hsub : Icc a b ⊆ I none := by rw [hIK none]; exact hab
  have hh := h a b hsub
  refine ⟨hh.1, ?_, hh.2.2⟩
  filter_upwards [hh.2.1] with n hn
  exact ⟨by rw [← hIK (some n)]; exact hn.1, hn.2⟩

/-- Exact ambient domain of each actual rescaled past at time zero. -/
theorem tangentDomains_zero_eq (c : ℝ≥0) [NeZero c] :
    parabolicTimes (Iic (0 : ℝ) ∩ Iic 0) c (-((c : ℝ)^2 * 0)) = Iic 0 := by
  rw [inter_self, parabolicTimes_Iic]
  simp

/-- The genuine native tangent family, with its propositionally equal source
ambient domains represented literally as `(-∞,0]`. -/
def standardTangentFamily (G : MetricFlow.{u} (Iic (0 : ℝ)))
    (z : G.Slice ⟨0, by simp⟩) (Q : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)] :
    Option ℕ → MetricFlowPair.{u} (Iic (0 : ℝ)) :=
  fun o => equalAmbientPair (G.tangentFamily ⟨0, by simp⟩ z Q scale o)
    (by cases o with | none => rfl | some n => exact tangentDomains_zero_eq (scale n))

/-- A true tangent supplies actual native compact-time convergence of these
standard based rescalings in one complete separable correspondence. -/
theorem exists_standardTangentFamily_convergence
    (G : MetricFlow.{u} (Iic (0 : ℝ))) (z : G.Slice ⟨0, by simp⟩)
    (Q : MetricFlowPair.{u} (Iic (0 : ℝ))) (scale : ℕ → ℝ≥0) [∀ n, NeZero (scale n)]
    (hQ : G.IsTangentFlowAlong ⟨0, by simp⟩ z Q scale) :
    ∃ C : Correspondence.{u, u} (fun o => (standardTangentFamily G z Q scale o).flow) (Iic 0),
      (∀ s, CompleteSpace (C.Space s)) ∧ (∀ s, TopologicalSpace.SeparableSpace (C.Space s)) ∧
      C.times none = Q.times ∧
      ConvergesWithinOnCompacts (standardTangentFamily G z Q scale) C ∅ := by
  obtain ⟨C,hc,hs,ht,hn⟩ := hQ.exists_convergesWithinOnCompacts_of_Iic_subset (by exact Subset.rfl)
  refine ⟨C,hc,hs,ht,?_⟩
  exact convergesWithinOnCompacts_equalAmbient _ C
    (fun o => by cases o with | none => rfl | some n => exact tangentDomains_zero_eq (scale n)) hn

end RicciFlow.VolumeDichotomy
