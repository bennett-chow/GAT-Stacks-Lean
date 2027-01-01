import RicciFlow.CheegerNaber2015.FourManifold.BodyTypes.AngularGauge.Correction
import DifferentialGeometry.Topology.Diffeomorph.Extension

/-! Transport a compactly supported correction from an embedded quotient shell to the fourfold. -/
noncomputable section
open Set Filter Metric Manifold Function
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [T2Space M]
  {Q : RoundSphereQuotient V 3}

theorem exists_ambient_shell_conjugate
    (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞)
    (G : (positiveRadius × Q.Q) ≃ₘ⟮J, J⟯ (positiveRadius × Q.Q))
    {a b : ℝ} (ha : 0 < a) (hs : roundShell Q a b ⊆ e.source)
    (hf : ∀ q ∉ roundShell Q a b, G q = q) :
    ∃ F : M ≃ₘ⟮𝓡 4,𝓡 4⟯ M, (∀ q ∈ e.source, F (e q) = e (G q)) ∧
      ∀ x ∉ e '' roundShell Q a b, F x = x := by
  let U : TopologicalSpace.Opens (positiveRadius × Q.Q) := ⟨e.source,e.open_source⟩
  let V' : TopologicalSpace.Opens M := ⟨e.target,e.open_target⟩
  let D : U ≃ₘ⟮J,𝓡 4⟯ V' := {
    toEquiv := e.toPartialEquiv.toEquiv
    contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V' _).mp
      (fun x => contMDiffAt_subtype_iff.mpr
        (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds x.property)))
    contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).mp
      (fun x => contMDiffAt_subtype_iff.mpr
        (e.contMDiffOn_invFun.contMDiffAt (e.open_target.mem_nhds x.property))) }
  have hG (q : positiveRadius × Q.Q) : q ∈ U ↔ G q ∈ U := by
    by_cases hq : q ∈ roundShell Q a b
    · have hGq : G q ∈ roundShell Q a b := by
        by_contra h
        have hfix : G q = q := G.injective (hf _ h)
        exact h (hfix.symm ▸ hq)
      exact iff_of_true (hs hq) (hs hGq)
    · rw [hf _ hq]
  let A := (D.symm.trans (G.restrict hG)).trans D
  let C := e '' roundShell Q a b
  have hC : IsClosed C := ((isCompact_roundShell Q ha).image_of_continuousOn
    (e.contMDiffOn_toFun.continuousOn.mono hs)).isClosed
  have hsC : C ⊆ V' := fun _ h => by
    obtain ⟨q,hq,rfl⟩ := h
    exact e.map_source (hs hq)
  have hA (x : V') (hx : x.val ∉ C) : A x = x := by
    have he : e (e.symm x.val) = x.val := e.right_inv x.property
    have hq : e.symm x.val ∉ roundShell Q a b := fun h => hx ⟨_,h,he⟩
    apply Subtype.ext
    change e (G (e.symm x.val)) = x.val
    rw [hf _ hq,he]
  refine ⟨Diffeomorph.extend A hC hsC hA,fun q hq => ?_,fun x hx =>
    Diffeomorph.extend_apply_of_notMem A hC hsC hA hx⟩
  have h := Diffeomorph.extend_apply A hC hsC hA (⟨e q,e.map_source hq⟩ : V')
  change Diffeomorph.extend A hC hsC hA (e q) = e (G (e.symm (e q))) at h
  exact h.trans (congrArg (fun z => e (G z)) (e.left_inv hq))

end DifferentialGeometry.FourManifold
