/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.SmoothManifoldMapCoordinates
import RicciFlow.Analysis.Calculus.ParametricInverseRegularity

/-! Actual smooth maps of open Euclidean domains and their all-order parameter topology. -/
noncomputable section
open Set Filter Topology ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace SmoothManifoldMapTopology

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace P]

/-- Restrict an actual smooth function to open source and target domains. -/
def ofContDiffOn (V Ω : TopologicalSpace.Opens E) (G : E → E)
    (hG : ContDiffOn ℝ ∞ G V) (hmap : MapsTo G V Ω) :
    C^∞⟮𝓘(ℝ, E), V; 𝓘(ℝ, E), Ω⟯ :=
  ⟨fun y => ⟨G y, hmap y.property⟩, by
    apply (ContMDiff.subtypeVal_comp_iff Ω _).mp
    intro y
    apply contMDiffAt_subtype_iff.mpr
    exact (hG.contDiffAt (V.isOpen.mem_nhds y.property)).contMDiffAt⟩

/-- The open-domain bundled map evaluates to the original function. -/
@[simp]
theorem ofContDiffOn_apply (V Ω : TopologicalSpace.Opens E) (G : E → E)
    (hG : ContDiffOn ℝ ∞ G V) (hmap : MapsTo G V Ω) (y : V) :
    (ofContDiffOn V Ω G hG hmap y : E) = G y := rfl

/-- Continuous ordinary spatial jets give the actual bundled smooth-map topology on open domains. -/
theorem continuous_ofContDiffOn [FiniteDimensional ℝ E]
    (V Ω : TopologicalSpace.Opens E) (G : P → E → E)
    (hGs : ∀ p, ContDiffOn ℝ ∞ (G p) V) (hmap : ∀ p, MapsTo (G p) V Ω)
    (hjet : ∀ j, Continuous (fun q : P × V => iteratedFDeriv ℝ j (G q.1) q.2)) :
    Continuous[_, topology] (fun p => ofContDiffOn V Ω (G p) (hGs p) (hmap p)) := by
  let A : Set (SmoothMapTopology.Chart E V) :=
    Set.range (fun x : V => ⟨chartAt E x, chart_mem_maximalAtlas x⟩)
  let B : Set (SmoothMapTopology.Chart E Ω) :=
    Set.range (fun x : Ω => ⟨chartAt E x, chart_mem_maximalAtlas x⟩)
  let f := fun p => ofContDiffOn V Ω (G p) (hGs p) (hmap p)
  have hvalue : Continuous (fun q : P × V => G q.1 q.2) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply] using
      (continuous_eval_const (0 : Fin 0 → E)).comp (hjet 0)
  apply (continuous_iff_coordinateJet_of_cover f A
    (fun x => ⟨_, ⟨x, rfl⟩, mem_chart_source E x⟩) B
    (fun x => ⟨_, ⟨x, rfl⟩, mem_chart_source E x⟩)).mpr
  refine ⟨hvalue.subtype_mk _, ?_⟩
  rintro a ⟨xa, rfl⟩ b ⟨xb, rfl⟩ j
  let a : SmoothMapTopology.Chart E V := ⟨chartAt E xa, chart_mem_maximalAtlas xa⟩
  let b : SmoothMapTopology.Chart E Ω := ⟨chartAt E xb, chart_mem_maximalAtlas xb⟩
  let D := coordinateDomain a b f
  have hd (q : D) : q.val.2 ∈ V := by
    have he := a.val.right_inv q.property.1
    change ((a.val.symm q.val.2 : V) : E) = q.val.2 at he
    exact he ▸ (a.val.symm q.val.2).property
  let r : D → P × V := fun q => (q.val.1, ⟨q.val.2, hd q⟩)
  have hr : Continuous r :=
    continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
  rw [continuousOn_iff_continuous_domRestrict]
  apply ((hjet j).comp hr).congr
  intro q
  change iteratedFDeriv ℝ j (G q.val.1) q.val.2 =
    iteratedFDeriv ℝ j (b.val ∘ f q.val.1 ∘ a.val.symm) q.val.2
  have he : G q.val.1 =ᶠ[𝓝 q.val.2] b.val ∘ f q.val.1 ∘ a.val.symm := by
    filter_upwards [a.val.open_target.mem_nhds q.property.1] with z hz
    have hz' := a.val.right_inv hz
    change ((a.val.symm z : V) : E) = z at hz'
    change G q.val.1 z = G q.val.1 (a.val.symm z)
    rw [hz']
  exact (he.iteratedFDeriv ℝ j).eq_of_nhds

end SmoothManifoldMapTopology

namespace ParametricInverse

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace P]

/-- A genuine inverse family is continuous in the smooth topology on its fixed open domains. -/
theorem continuous_inverse_branch (Ω V : TopologicalSpace.Opens E) {F G : P → E → E}
    (hF : ∀ p, ContDiffOn ℝ ∞ (F p) Ω)
    (hG : Continuous (fun q : P × V => G q.1 q.2))
    (hmap : ∀ p, MapsTo (G p) V Ω)
    (hright : ∀ p, ∀ y ∈ V, F p (G p y) = y)
    (hinv : ∀ p, ∀ x ∈ Ω, (fderiv ℝ (F p) x).IsInvertible)
    (hjet : ∀ j, Continuous (fun q : P × Ω => iteratedFDeriv ℝ j (F q.1) q.2)) :
    Continuous[_, SmoothManifoldMapTopology.topology]
      (fun p => SmoothManifoldMapTopology.ofContDiffOn V Ω (G p)
        (contDiffOn_of_rightInverse Ω.isOpen V.isOpen hF hG hmap hright hinv p) (hmap p)) :=
  SmoothManifoldMapTopology.continuous_ofContDiffOn V Ω G _ hmap
    (continuous_iteratedFDeriv_of_rightInverse Ω.isOpen V.isOpen hF hG hmap hright hinv hjet)

/-- Actual local inverses converge in every smooth order along any parameter filter. -/
theorem tendsto_inverse_branch (Ω V : TopologicalSpace.Opens E) {F G : P → E → E}
    (hF : ∀ p, ContDiffOn ℝ ∞ (F p) Ω)
    (hG : Continuous (fun q : P × V => G q.1 q.2))
    (hmap : ∀ p, MapsTo (G p) V Ω)
    (hright : ∀ p, ∀ y ∈ V, F p (G p y) = y)
    (hinv : ∀ p, ∀ x ∈ Ω, (fderiv ℝ (F p) x).IsInvertible)
    (hjet : ∀ j, Continuous (fun q : P × Ω => iteratedFDeriv ℝ j (F q.1) q.2))
    {ι : Type*} {l : Filter ι} {p : ι → P} {p₀ : P} (hp : Tendsto p l (𝓝 p₀)) :
    Tendsto (fun i => SmoothManifoldMapTopology.ofContDiffOn V Ω (G (p i))
      (contDiffOn_of_rightInverse Ω.isOpen V.isOpen hF hG hmap hright hinv (p i)) (hmap (p i))) l
      (@nhds _ SmoothManifoldMapTopology.topology
        (SmoothManifoldMapTopology.ofContDiffOn V Ω (G p₀)
          (contDiffOn_of_rightInverse Ω.isOpen V.isOpen hF hG hmap hright hinv p₀) (hmap p₀))) := by
  let := SmoothManifoldMapTopology.topology (E := E) (M := V) (F := E) (N := Ω)
  exact ((continuous_inverse_branch Ω V hF hG hmap hright hinv hjet).tendsto p₀).comp hp

end ParametricInverse
