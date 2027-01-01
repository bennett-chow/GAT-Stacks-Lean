import Mathlib.Analysis.Normed.Operator.Banach

/-! Bounded lifting through a faithful continuous inclusion of a Banach space. -/
noncomputable section
namespace Smoothability.DiracH2Resolvent
open Filter
open scoped Topology

/-- A bounded map whose values belong to a faithfully included Banach space
has a unique bounded lift. Continuity follows from the closed graph theorem. -/
theorem existsUnique_continuous_lift_of_range
    {𝕜 X Z H : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Z] [nsZ : NormedSpace 𝕜 Z] [cZ : CompleteSpace Z]
    [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    (J : Z →L[𝕜] H) (hJ : Function.Injective J) (B : X →L[𝕜] H)
    (hrange : ∀ x, ∃ z, J z = B x) :
    ∃! Q : X →L[𝕜] Z, J.comp Q = B := by
  let q : X → Z := fun x => (hrange x).choose
  have hq (x : X) : J (q x) = B x := (hrange x).choose_spec
  let qₗ : X →ₗ[𝕜] Z :=
    { toFun := q
      map_add' := fun x y => hJ (by simp only [map_add, hq])
      map_smul' := fun c x => hJ (by simp only [map_smul, hq, RingHom.id_apply]) }
  have hcont : Continuous qₗ := by
    apply qₗ.continuous_of_seq_closed_graph
    intro u x z hu hz
    apply hJ
    have hleft : Tendsto (fun n => J (qₗ (u n))) atTop (𝓝 (J z)) :=
      (J.continuous.tendsto z).comp hz
    have hright : Tendsto (fun n => J (qₗ (u n))) atTop (𝓝 (B x)) := by
      simpa only [qₗ, LinearMap.coe_mk, AddHom.coe_mk, hq, Function.comp_def] using
        (B.continuous.tendsto x).comp hu
    exact (tendsto_nhds_unique hleft hright).trans (hq x).symm
  let Q : X →L[𝕜] Z := ⟨qₗ, hcont⟩
  refine ⟨Q, ?_, ?_⟩
  · ext x
    exact hq x
  · intro T hT
    ext x
    exact hJ ((DFunLike.congr_fun hT x).trans (hq x).symm)

end Smoothability.DiracH2Resolvent
